use crate::axioms::{extract_counterexamples, parse_printed_axioms, TheoremReport};
use crate::cache::{
    lookup_model_cache, store_model_cache, CacheIntegrityError, CacheLayerReport,
    CacheStoreOutcome, ModelCacheKeyInput, ModelCacheLookup, MODEL_CACHE_SCHEMA,
};
use crate::cli::VerificationMode;
use crate::contract::ResolvedContract;
use crate::diagnostics::{
    detect_forbidden_lean_constructs, detect_user_compat_alias_injection, DiagnosticStage,
    StructuredDiagnostic,
};
use crate::extract::assemble_model_lean_with_adapter;
use crate::process::{run_with_timeout, CommandOutput};
use crate::runtime::{
    lean_sysroot_from_bin, run_in_readonly_runtime_sandbox, sha256_bytes, RuntimeBundleInspection,
    RuntimeProfile, SandboxSpec,
};
use crate::toolchain::ResolvedToolchain;
use anyhow::{bail, Context, Result};
use serde::Serialize;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const PRIMITIVE_EXPORT_TARGETS: &[&str] = &[
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.pow",
    "Nat.gcd",
    "Nat.div",
    "Nat.mod",
    "Nat.beq",
    "Nat.ble",
    "Nat.land",
    "Nat.lor",
    "Nat.xor",
    "Nat.shiftLeft",
    "Nat.shiftRight",
    "String.ofList",
    "Char.ofNat",
    "List",
    "eagerReduce",
    "Nat",
    "String",
    "String.mk",
    "Char",
    "optParam",
    "autoParam",
    "semiOutParam",
    "outParam",
];

#[derive(Debug, Clone, Serialize)]
pub struct ComparatorReport {
    pub enabled: bool,
    pub mode: VerificationMode,
    pub runtime_profile: RuntimeProfile,
    pub sandbox: String,
    pub external_kernels: Vec<String>,
    pub exit_code: Option<i32>,
    pub lean_build_passed: bool,
    pub lean_kernel_ran: bool,
    pub lean_kernel_accepted: bool,
    pub nanoda_kernel_ran: bool,
    pub nanoda_kernel_accepted: Option<bool>,
    pub solution_okay: bool,
    pub model_lean_sha256: String,
    pub errors: Vec<String>,
}

#[derive(Debug)]
pub struct ComparatorOutcome {
    pub command_output: CommandOutput,
    pub report: ComparatorReport,
    pub theorems: Vec<TheoremReport>,
    pub proved_theorems: BTreeSet<String>,
    pub elaborated_type_constants: BTreeMap<String, BTreeSet<String>>,
    pub counterexamples: Vec<String>,
    pub static_diagnostics: Vec<StructuredDiagnostic>,
    pub model_cache_report: CacheLayerReport,
    pub cache_integrity_error: Option<CacheIntegrityError>,
}

#[derive(Debug, Clone)]
pub struct ModelCacheContext<'a> {
    pub cache_root: &'a Path,
    pub extract_cache_key: &'a str,
    pub prelude_source: &'a str,
    pub prelude_sha256: Option<&'a str>,
    pub helpers_sha256: &'a BTreeMap<String, String>,
    pub tool_lock_sha256: Option<&'a str>,
    pub toolchain_digest_sha256: &'a str,
    pub runtime_manifest_sha256: Option<&'a str>,
    pub runtime_bundle_sha256: Option<&'a str>,
    pub native_clamp_adapter_enabled: bool,
    pub native_clamp_adapter_sha256: Option<&'a str>,
}

pub struct ComparatorInput<'a> {
    pub workspace_dir: &'a Path,
    pub crate_ns: &'a str,
    pub prelude_text: &'a str,
    pub extracted_body: &'a str,
    pub external_imports: &'a [String],
    pub spec_texts: &'a [String],
    pub contract: &'a ResolvedContract,
    pub mode: VerificationMode,
    pub runtime_profile: RuntimeProfile,
    pub runtime_inspection: Option<&'a RuntimeBundleInspection>,
    pub compat_adapter_lean: Option<&'a str>,
    pub toolchain: &'a ResolvedToolchain,
    pub model_cache: Option<ModelCacheContext<'a>>,
}

/// Compile and export `Model.lean`, ephemeral `Challenge.lean`, and `Solution.lean` inside a
/// network-isolated (`--unshare-all`) `bwrap` sandbox with any frozen `aeneas_core` runtime
/// mounted strictly read-only (`--ro-bind`), then judge the exports with `lake comparator`
/// (Lean default kernel + `nanoda_bin` in `critical` mode).
pub fn run_lake_comparator(input: &ComparatorInput<'_>) -> Result<ComparatorOutcome> {
    let lake = input
        .toolchain
        .lake
        .as_deref()
        .context("`lake` executable not found (required for strict/critical mode)")?;
    let lean = input
        .toolchain
        .lean
        .as_deref()
        .context("`lean` executable not found (required for strict/critical mode)")?;
    let bwrap = input
        .toolchain
        .bwrap
        .as_deref()
        .context("`bwrap` executable not found (required for strict/critical mode)")?;
    let lean_sysroot = lean_sysroot_from_bin(lean)?;
    let leanexport = lean_sysroot.join("bin/leanexport");
    if !leanexport.is_file() {
        bail!(
            "`leanexport` executable not found at {}",
            leanexport.display()
        );
    }

    let helper_texts: Vec<&str> = input
        .contract
        .helpers
        .iter()
        .map(|h| h.content.as_str())
        .collect();
    let solution_lean = render_solution_module_for_profile(input.spec_texts, input.runtime_profile);
    let mut static_diags = collect_user_compat_injection_diags(input, &solution_lean);
    let model_lean = assemble_model_lean_with_adapter(
        input.prelude_text,
        input.crate_ns,
        input.extracted_body,
        input.external_imports,
        input.runtime_profile,
        &helper_texts,
        input.compat_adapter_lean,
    );
    let model_lean_sha256 = sha256_bytes(model_lean.as_bytes());
    let challenge_lean = render_ephemeral_challenge_for_profile(
        input.contract,
        input.crate_ns,
        input.runtime_profile,
    );

    static_diags.extend(detect_forbidden_lean_constructs(
        "Model.lean",
        &model_lean,
        DiagnosticStage::Assemble,
    ));
    static_diags.extend(detect_forbidden_lean_constructs(
        "Solution.lean",
        &solution_lean,
        DiagnosticStage::Lean,
    ));
    if !static_diags.is_empty() {
        return Ok(static_rejection_outcome(
            input,
            model_lean_sha256,
            static_diags,
        ));
    }

    let (runtime_root, runtime_lib_rel) = resolve_readonly_runtime_mount(input)?;
    let judge_temp = tempfile::Builder::new()
        .prefix("hg-rust-lean-judge-")
        .tempdir_in(input.workspace_dir)
        .or_else(|_| {
            tempfile::Builder::new()
                .prefix("hg-rust-lean-judge-")
                .tempdir()
        })
        .context("failed to create ephemeral judge build directory")?;
    let judge_dir = judge_temp.path();
    fs::create_dir_all(judge_dir.join("out"))?;
    write_judge_files(
        judge_dir,
        &model_lean,
        &challenge_lean,
        &solution_lean,
        input.contract,
        input.mode,
    )?;

    let extra_paths = vec!["/tmp/gp-work/out".to_string()];
    let sandbox = SandboxSpec {
        bwrap,
        lean_sysroot: &lean_sysroot,
        runtime_root,
        runtime_lib_rel,
        work_dir: judge_dir,
        extra_lean_paths: &extra_paths,
        timeout_secs: input.contract.lean_timeout_secs,
    };

    let build = compile_and_export_in_sandbox(SandboxCompileRequest {
        sandbox: &sandbox,
        lean,
        leanexport: &leanexport,
        judge_dir,
        contract: input.contract,
        runtime_profile: input.runtime_profile,
        model_lean_sha256: &model_lean_sha256,
        model_cache: input.model_cache.as_ref(),
    })?;
    if let Some(cache_err) = build.cache_integrity_error {
        return Ok(cache_corruption_outcome(
            input,
            model_lean_sha256,
            cache_err,
            build.model_cache_report,
        ));
    }
    if !build.build_ok {
        let mut outcome = evaluate_comparator_output_with_build(ComparatorEvalInput {
            diagnostic_output: build.output,
            cmp_out: None,
            fresh_lean_output: &build.fresh_lean_output,
            challenge_output: &build.challenge_output,
            lean_build_passed: false,
            contract: input.contract,
            mode: input.mode,
            runtime_profile: input.runtime_profile,
            model_lean_sha256,
        });
        outcome.model_cache_report = build.model_cache_report;
        return Ok(outcome);
    }

    let cmp_args = vec![
        "comparator".to_string(),
        "--config".to_string(),
        "comparator.json".to_string(),
        "--challenge-from-export".to_string(),
        "challenge.export".to_string(),
        "--solution-from-export".to_string(),
        "solution.export".to_string(),
    ];
    let cmp_out = run_with_timeout(
        lake,
        &cmp_args,
        Some(judge_dir),
        &input.toolchain.env,
        input.contract.lean_timeout_secs,
    )?;
    let diagnostic_output = merge_command_outputs(build.output, cmp_out.clone());

    let mut outcome = evaluate_comparator_output_with_build(ComparatorEvalInput {
        diagnostic_output,
        cmp_out: Some(&cmp_out),
        fresh_lean_output: &build.fresh_lean_output,
        challenge_output: &build.challenge_output,
        lean_build_passed: true,
        contract: input.contract,
        mode: input.mode,
        runtime_profile: input.runtime_profile,
        model_lean_sha256,
    });
    outcome.model_cache_report = build.model_cache_report;
    Ok(outcome)
}

struct SandboxBuildOutput {
    build_ok: bool,
    output: CommandOutput,
    fresh_lean_output: String,
    challenge_output: String,
    model_cache_report: CacheLayerReport,
    cache_integrity_error: Option<CacheIntegrityError>,
}

fn collect_user_compat_injection_diags(
    input: &ComparatorInput<'_>,
    assembled_solution_lean: &str,
) -> Vec<StructuredDiagnostic> {
    let mut diags = Vec::new();
    let mut combined_model_user = String::from(input.prelude_text);
    for h in &input.contract.helpers {
        if !combined_model_user.is_empty() {
            combined_model_user.push_str("\n\n");
        }
        combined_model_user.push_str(&h.content);
    }
    diags.extend(detect_user_compat_alias_injection(
        "Model.lean(prelude+helpers)",
        &combined_model_user,
        DiagnosticStage::Assemble,
    ));
    diags.extend(detect_user_compat_alias_injection(
        "Solution.lean",
        assembled_solution_lean,
        DiagnosticStage::Lean,
    ));
    diags
}

fn resolve_readonly_runtime_mount<'a>(
    input: &'a ComparatorInput<'a>,
) -> Result<(Option<&'a Path>, Option<&'a str>)> {
    if input.runtime_profile != RuntimeProfile::AeneasCore {
        return Ok((None, None));
    }
    let inspection = input
        .runtime_inspection
        .context("`aeneas_core` runtime inspection missing before comparator execution")?;
    if !inspection.report.healthy {
        bail!(
            "refusing to run comparator with unhealthy `aeneas_core` runtime: {}",
            inspection.report.errors.join("; ")
        );
    }
    let rt_root = inspection
        .bundle_root
        .as_deref()
        .context("verified `aeneas_core` bundle root missing")?;
    Ok((Some(rt_root), inspection.runtime_lib_rel.as_deref()))
}

struct SandboxCompileRequest<'a> {
    sandbox: &'a SandboxSpec<'a>,
    lean: &'a Path,
    leanexport: &'a Path,
    judge_dir: &'a Path,
    contract: &'a ResolvedContract,
    runtime_profile: RuntimeProfile,
    model_lean_sha256: &'a str,
    model_cache: Option<&'a ModelCacheContext<'a>>,
}

fn compile_and_export_in_sandbox(req: SandboxCompileRequest<'_>) -> Result<SandboxBuildOutput> {
    let SandboxCompileRequest {
        sandbox,
        lean,
        leanexport,
        judge_dir,
        contract,
        runtime_profile,
        model_lean_sha256,
        model_cache,
    } = req;
    let mut combined_stdout = String::new();
    let mut combined_stderr = String::new();
    let mut fresh_lean_output = String::new();
    let mut challenge_output = String::new();

    let model_step = compile_or_restore_model(
        sandbox,
        lean,
        judge_dir,
        runtime_profile,
        model_lean_sha256,
        model_cache,
    )?;
    if let Some(cache_err) = model_step.cache_integrity_error {
        return Ok(SandboxBuildOutput {
            build_ok: false,
            output: CommandOutput {
                exit_code: 1,
                stdout: String::new(),
                stderr: cache_err.to_string(),
                timed_out: false,
            },
            fresh_lean_output,
            challenge_output,
            model_cache_report: model_step.cache_report,
            cache_integrity_error: Some(cache_err),
        });
    }
    let model_cache_report = model_step.cache_report;
    append_output(
        &mut combined_stdout,
        &mut combined_stderr,
        &model_step.output,
    );
    if !model_step.ok {
        return Ok(SandboxBuildOutput {
            build_ok: false,
            output: CommandOutput {
                exit_code: model_step.output.exit_code,
                stdout: combined_stdout,
                stderr: combined_stderr,
                timed_out: model_step.output.timed_out,
            },
            fresh_lean_output,
            challenge_output,
            model_cache_report,
            cache_integrity_error: None,
        });
    }

    for (src, olean) in [
        ("Challenge.lean", "/tmp/gp-work/out/Challenge.olean"),
        ("Solution.lean", "/tmp/gp-work/out/Solution.olean"),
    ] {
        let args = vec![
            "-R".to_string(),
            ".".to_string(),
            "-o".to_string(),
            olean.to_string(),
            src.to_string(),
        ];
        let out = run_in_readonly_runtime_sandbox(sandbox, lean, &args, None)?;
        let fresh_chunk = out.combined();
        // Strictly isolate `GATE_TYPE_CONSTS` extraction to the controlled `Challenge.lean`
        // elaboration step so `Solution.lean` or comparator logs can NEVER forge/overwrite it.
        if src == "Challenge.lean" {
            challenge_output = fresh_chunk.clone();
        }
        if !fresh_chunk.trim().is_empty() {
            append_line(&mut fresh_lean_output, &fresh_chunk);
        }
        append_output(&mut combined_stdout, &mut combined_stderr, &out);
        if out.timed_out || out.exit_code != 0 {
            return Ok(SandboxBuildOutput {
                build_ok: false,
                output: CommandOutput {
                    exit_code: out.exit_code,
                    stdout: combined_stdout,
                    stderr: combined_stderr,
                    timed_out: out.timed_out,
                },
                fresh_lean_output,
                challenge_output,
                model_cache_report,
                cache_integrity_error: None,
            });
        }
    }

    let targets = build_export_targets(contract);
    for (module, dest_file) in [
        ("Challenge", "challenge.export"),
        ("Solution", "solution.export"),
    ] {
        let mut args = vec![module.to_string(), "--".to_string()];
        args.extend(targets.iter().cloned());
        let out = run_in_readonly_runtime_sandbox(sandbox, leanexport, &args, None)?;
        if out.timed_out || out.exit_code != 0 {
            append_output(&mut combined_stdout, &mut combined_stderr, &out);
            return Ok(SandboxBuildOutput {
                build_ok: false,
                output: CommandOutput {
                    exit_code: out.exit_code,
                    stdout: combined_stdout,
                    stderr: combined_stderr,
                    timed_out: out.timed_out,
                },
                fresh_lean_output,
                challenge_output,
                model_cache_report,
                cache_integrity_error: None,
            });
        }
        fs::write(judge_dir.join(dest_file), out.stdout.as_bytes())?;
        if !out.stderr.trim().is_empty() {
            append_line(&mut combined_stderr, &out.stderr);
        }
    }

    Ok(SandboxBuildOutput {
        build_ok: true,
        output: CommandOutput {
            exit_code: 0,
            stdout: combined_stdout,
            stderr: combined_stderr,
            timed_out: false,
        },
        fresh_lean_output,
        challenge_output,
        model_cache_report,
        cache_integrity_error: None,
    })
}

mod compile;
use compile::*;
mod render;
pub use render::*;

#[cfg(test)]
mod tests;
