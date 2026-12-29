use crate::axioms::{extract_counterexamples, parse_printed_axioms, TheoremReport};
use crate::cache::{
    lookup_model_cache, store_model_cache, CacheIntegrityError, CacheLayerReport,
    CacheStoreOutcome, ModelCacheKeyInput, ModelCacheLookup, MODEL_CACHE_SCHEMA,
};
use crate::callsite::{
    plan_lean_submodule_layout, render_submodule_files, LeanSubmoduleLayout, RenderedSubmoduleSet,
};
use crate::cli::VerificationMode;
use crate::contract::ResolvedContract;
use crate::diagnostics::{
    detect_forbidden_lean_constructs, detect_user_compat_alias_injection, DiagnosticStage,
    StructuredDiagnostic,
};
use crate::extract::assemble_model_lean_with_adapter;
use crate::incremental::{IncrementalPlan, ModuleCompileTiming, SixStageTimings};
use crate::process::{run_with_timeout_and_marker, CommandOutput};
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
    pub submodule_layout: Option<LeanSubmoduleLayout>,
    pub solution_compile_output: String,
    pub solution_sources: Vec<(String, String)>,
    pub stage_timings: SixStageTimings,
    pub incremental_plan: Option<IncrementalPlan>,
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

struct ComparatorTools<'a> {
    lake: &'a Path,
    lean: &'a Path,
    bwrap: &'a Path,
    lean_sysroot: std::path::PathBuf,
    leanexport: std::path::PathBuf,
}

struct PreparedJudgeSources {
    model_lean: String,
    model_lean_sha256: String,
    challenge_lean: String,
    solution_lean: String,
    submodules: Option<RenderedSubmoduleSet>,
    solution_sources: Vec<(String, String)>,
}

fn resolve_comparator_tools(toolchain: &ResolvedToolchain) -> Result<ComparatorTools<'_>> {
    let lake = toolchain
        .lake
        .as_deref()
        .context("`lake` executable not found (required for strict/critical mode)")?;
    let lean = toolchain
        .lean
        .as_deref()
        .context("`lean` executable not found (required for strict/critical mode)")?;
    let bwrap = toolchain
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
    Ok(ComparatorTools {
        lake,
        lean,
        bwrap,
        lean_sysroot,
        leanexport,
    })
}

fn prepare_judge_sources(
    input: &ComparatorInput<'_>,
) -> Result<std::result::Result<PreparedJudgeSources, Box<ComparatorOutcome>>> {
    let helper_texts: Vec<&str> = input
        .contract
        .helpers
        .iter()
        .map(|h| h.content.as_str())
        .collect();
    let (solution_lean, submodules, solution_sources) = build_solution_sources(input)?;
    let mut static_diags = collect_user_compat_injection_diags(input, &solution_sources);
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
    for (file_label, content) in &solution_sources {
        static_diags.extend(detect_forbidden_lean_constructs(
            file_label,
            content,
            DiagnosticStage::Lean,
        ));
    }
    if !static_diags.is_empty() {
        return Ok(Err(Box::new(static_rejection_outcome(
            input,
            model_lean_sha256,
            static_diags,
        ))));
    }
    Ok(Ok(PreparedJudgeSources {
        model_lean,
        model_lean_sha256,
        challenge_lean,
        solution_lean,
        submodules,
        solution_sources,
    }))
}

type BuiltSolutionSources = (String, Option<RenderedSubmoduleSet>, Vec<(String, String)>);

fn build_solution_sources(input: &ComparatorInput<'_>) -> Result<BuiltSolutionSources> {
    let use_submodules =
        !input.contract.spec_modules.is_empty() || input.contract.callsite_policy.submodule_layout;
    if use_submodules {
        let rendered = build_rendered_submodules(input)?;
        let mut sources = rendered.submodule_files.clone();
        sources.push((
            "Solution.lean".to_string(),
            rendered.root_solution_lean.clone(),
        ));
        return Ok((rendered.root_solution_lean.clone(), Some(rendered), sources));
    }
    let flat = render_solution_module_for_profile(input.spec_texts, input.runtime_profile);
    let sources = vec![("Solution.lean".to_string(), flat.clone())];
    Ok((flat, None, sources))
}

fn build_rendered_submodules(input: &ComparatorInput<'_>) -> Result<RenderedSubmoduleSet> {
    let stems: Vec<String> = input
        .contract
        .specs
        .iter()
        .enumerate()
        .map(|(idx, p)| {
            p.file_stem()
                .and_then(|s| s.to_str())
                .map(str::to_string)
                .unwrap_or_else(|| format!("Spec{idx}"))
        })
        .collect();
    let layout = plan_lean_submodule_layout(
        &input.contract.spec_modules,
        &stems,
        &input.contract.callsites,
        None,
    )?;
    let unit_bodies = collect_submodule_bodies(input, &layout)?;
    render_submodule_files(layout, &unit_bodies, input.runtime_profile)
}

fn collect_submodule_bodies(
    input: &ComparatorInput<'_>,
    layout: &LeanSubmoduleLayout,
) -> Result<Vec<String>> {
    if input.contract.spec_modules.is_empty() {
        if input.spec_texts.len() != layout.modules.len() {
            bail!(
                "loaded spec_texts count ({}) does not match planned submodule count ({})",
                input.spec_texts.len(),
                layout.modules.len()
            );
        }
        return Ok(input.spec_texts.to_vec());
    }
    if input.spec_texts.len() != input.contract.spec_modules.len() {
        bail!(
            "loaded spec_texts count ({}) does not match declared `[[spec_modules]]` count ({})",
            input.spec_texts.len(),
            input.contract.spec_modules.len()
        );
    }
    let by_mod_name: BTreeMap<String, &str> = input
        .contract
        .spec_modules
        .iter()
        .zip(input.spec_texts.iter())
        .map(|(m, text)| (format!("Solution.{}", m.name), text.as_str()))
        .collect();
    let mut bodies = Vec::with_capacity(layout.modules.len());
    for unit in &layout.modules {
        let Some(body) = by_mod_name.get(&unit.module_name) else {
            bail!(
                "planned submodule `{}` missing from loaded `[[spec_modules]]` texts",
                unit.module_name
            );
        };
        bodies.push((*body).to_string());
    }
    Ok(bodies)
}

fn create_judge_tempdir(workspace_dir: &Path) -> Result<tempfile::TempDir> {
    tempfile::Builder::new()
        .prefix("hg-rust-lean-judge-")
        .tempdir_in(workspace_dir)
        .or_else(|_| {
            tempfile::Builder::new()
                .prefix("hg-rust-lean-judge-")
                .tempdir()
        })
        .context("failed to create ephemeral judge build directory")
}

fn execute_lake_comparator_step(
    input: &ComparatorInput<'_>,
    lake: &Path,
    judge_dir: &Path,
    build: SandboxBuildOutput,
    prepared: &PreparedJudgeSources,
) -> Result<ComparatorOutcome> {
    let cmp_args = vec![
        "comparator".to_string(),
        "--config".to_string(),
        "comparator.json".to_string(),
        "--challenge-from-export".to_string(),
        "challenge.export".to_string(),
        "--solution-from-export".to_string(),
        "solution.export".to_string(),
    ];
    let cmp_started = std::time::Instant::now();
    let (cmp_out, nanoda_marker_ms) = run_with_timeout_and_marker(
        lake,
        &cmp_args,
        Some(judge_dir),
        &input.toolchain.env,
        input.contract.lean_timeout_secs,
        "Running nanoda kernel",
    )?;
    let cmp_total_ms = cmp_started.elapsed().as_millis() as u64;
    let model_olean_ms = build.model_olean_ms;
    let solution_modules_ms = build.solution_modules_ms;
    let module_timings = build.module_timings;
    let incremental_plan = build.incremental_plan;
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
        model_lean_sha256: prepared.model_lean_sha256.clone(),
    });
    outcome.model_cache_report = build.model_cache_report;
    outcome.submodule_layout = prepared.submodules.as_ref().map(|s| s.layout.clone());
    outcome.solution_compile_output = build.solution_compile_output;
    outcome.solution_sources = prepared.solution_sources.clone();
    outcome.incremental_plan = incremental_plan;
    outcome.stage_timings = build_comparator_stage_timings(
        model_olean_ms,
        solution_modules_ms,
        module_timings,
        Some(cmp_total_ms),
        nanoda_marker_ms,
        outcome.report.nanoda_kernel_ran,
    );
    Ok(outcome)
}

fn setup_judge_directory(
    input: &ComparatorInput<'_>,
    prepared: &PreparedJudgeSources,
) -> Result<tempfile::TempDir> {
    let judge_temp = create_judge_tempdir(input.workspace_dir)?;
    let judge_dir = judge_temp.path();
    fs::create_dir_all(judge_dir.join("out"))?;
    write_judge_files(
        judge_dir,
        &prepared.model_lean,
        &prepared.challenge_lean,
        &prepared.solution_lean,
        input.contract,
        input.mode,
    )?;
    if let Some(ref subs) = prepared.submodules {
        write_submodule_files(judge_dir, subs)?;
    }
    Ok(judge_temp)
}

fn write_submodule_files(judge_dir: &Path, subs: &RenderedSubmoduleSet) -> Result<()> {
    fs::create_dir_all(judge_dir.join("out/Solution"))?;
    for (rel_path, content) in &subs.submodule_files {
        let full = judge_dir.join(rel_path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&full, content)?;
    }
    Ok(())
}

fn evaluate_failed_sandbox_build(
    input: &ComparatorInput<'_>,
    build: SandboxBuildOutput,
    prepared: &PreparedJudgeSources,
) -> ComparatorOutcome {
    let model_olean_ms = build.model_olean_ms;
    let solution_modules_ms = build.solution_modules_ms;
    let module_timings = build.module_timings;
    let incremental_plan = build.incremental_plan;
    let mut outcome = evaluate_comparator_output_with_build(ComparatorEvalInput {
        diagnostic_output: build.output,
        cmp_out: None,
        fresh_lean_output: &build.fresh_lean_output,
        challenge_output: &build.challenge_output,
        lean_build_passed: false,
        contract: input.contract,
        mode: input.mode,
        runtime_profile: input.runtime_profile,
        model_lean_sha256: prepared.model_lean_sha256.clone(),
    });
    outcome.model_cache_report = build.model_cache_report;
    outcome.submodule_layout = prepared.submodules.as_ref().map(|s| s.layout.clone());
    outcome.solution_compile_output = build.solution_compile_output;
    outcome.solution_sources = prepared.solution_sources.clone();
    outcome.incremental_plan = incremental_plan;
    outcome.stage_timings = build_comparator_stage_timings(
        model_olean_ms,
        solution_modules_ms,
        module_timings,
        None,
        None,
        false,
    );
    outcome
}

/// Compile and export `Model.lean`, ephemeral `Challenge.lean`, and `Solution.lean` inside a
/// network-isolated (`--unshare-all`) `bwrap` sandbox with any frozen `aeneas_core` runtime
/// mounted strictly read-only (`--ro-bind`), then judge the exports with `lake comparator`
/// (Lean default kernel + `nanoda_bin` in `critical` mode).
pub fn run_lake_comparator(input: &ComparatorInput<'_>) -> Result<ComparatorOutcome> {
    run_lake_comparator_incremental(input, None)
}

/// Like `run_lake_comparator`, with optional dependency-driven incremental `Solution.*`
/// sub-module `.olean` reuse and fail-closed fallback to clean full-group compilation.
pub fn run_lake_comparator_incremental(
    input: &ComparatorInput<'_>,
    incremental: Option<&IncrementalComparatorContext<'_>>,
) -> Result<ComparatorOutcome> {
    let tools = resolve_comparator_tools(input.toolchain)?;
    let prepared = match prepare_judge_sources(input)? {
        Ok(sources) => sources,
        Err(rejected) => return Ok(*rejected),
    };

    let (runtime_root, runtime_lib_rel) = resolve_readonly_runtime_mount(input)?;
    let judge_temp = setup_judge_directory(input, &prepared)?;
    let judge_dir = judge_temp.path();

    let extra_paths = vec!["/tmp/gp-work/out".to_string()];
    let sandbox = SandboxSpec {
        bwrap: tools.bwrap,
        lean_sysroot: &tools.lean_sysroot,
        runtime_root,
        runtime_lib_rel,
        work_dir: judge_dir,
        extra_lean_paths: &extra_paths,
        timeout_secs: input.contract.lean_timeout_secs,
    };

    let build = compile_and_export_in_sandbox(SandboxCompileRequest {
        sandbox: &sandbox,
        lean: tools.lean,
        leanexport: &tools.leanexport,
        judge_dir,
        contract: input.contract,
        runtime_profile: input.runtime_profile,
        model_lean_sha256: &prepared.model_lean_sha256,
        model_cache: input.model_cache.as_ref(),
        submodule_layout: prepared.submodules.as_ref().map(|s| &s.layout),
        solution_sources: &prepared.solution_sources,
        incremental,
    })?;
    if let Some(cache_err) = build.cache_integrity_error {
        return Ok(cache_corruption_outcome(
            input,
            prepared.model_lean_sha256,
            cache_err,
            build.model_cache_report,
        ));
    }
    if !build.build_ok {
        return Ok(evaluate_failed_sandbox_build(input, build, &prepared));
    }

    execute_lake_comparator_step(input, tools.lake, judge_dir, build, &prepared)
}

struct SandboxBuildOutput {
    build_ok: bool,
    output: CommandOutput,
    fresh_lean_output: String,
    challenge_output: String,
    solution_compile_output: String,
    model_cache_report: CacheLayerReport,
    cache_integrity_error: Option<CacheIntegrityError>,
    model_olean_ms: Option<u64>,
    solution_modules_ms: Option<u64>,
    module_timings: Vec<ModuleCompileTiming>,
    incremental_plan: Option<IncrementalPlan>,
}

fn collect_user_compat_injection_diags(
    input: &ComparatorInput<'_>,
    solution_sources: &[(String, String)],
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
    for (file_label, content) in solution_sources {
        diags.extend(detect_user_compat_alias_injection(
            file_label,
            content,
            DiagnosticStage::Lean,
        ));
    }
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
    submodule_layout: Option<&'a LeanSubmoduleLayout>,
    solution_sources: &'a [(String, String)],
    incremental: Option<&'a IncrementalComparatorContext<'a>>,
}

#[derive(Default)]
struct SandboxLogAccumulator {
    stdout: String,
    stderr: String,
    fresh_lean_output: String,
    challenge_output: String,
    solution_compile_output: String,
    model_olean_ms: Option<u64>,
    solution_modules_ms: Option<u64>,
    module_timings: Vec<ModuleCompileTiming>,
    incremental_plan: Option<IncrementalPlan>,
}

impl SandboxLogAccumulator {
    fn into_build_output(
        self,
        build_ok: bool,
        exit_code: i32,
        timed_out: bool,
        model_cache_report: CacheLayerReport,
        cache_integrity_error: Option<CacheIntegrityError>,
    ) -> SandboxBuildOutput {
        SandboxBuildOutput {
            build_ok,
            output: CommandOutput {
                exit_code,
                stdout: self.stdout,
                stderr: self.stderr,
                timed_out,
            },
            fresh_lean_output: self.fresh_lean_output,
            challenge_output: self.challenge_output,
            solution_compile_output: self.solution_compile_output,
            model_cache_report,
            cache_integrity_error,
            model_olean_ms: self.model_olean_ms,
            solution_modules_ms: self.solution_modules_ms,
            module_timings: self.module_timings,
            incremental_plan: self.incremental_plan,
        }
    }
}

fn compile_and_export_in_sandbox(req: SandboxCompileRequest<'_>) -> Result<SandboxBuildOutput> {
    let mut logs = SandboxLogAccumulator::default();
    let model_started = std::time::Instant::now();
    let model_step = compile_or_restore_model(
        req.sandbox,
        req.lean,
        req.judge_dir,
        req.runtime_profile,
        req.model_lean_sha256,
        req.model_cache,
    )?;
    logs.model_olean_ms = Some(model_started.elapsed().as_millis() as u64);
    if let Some(cache_err) = model_step.cache_integrity_error {
        logs.stderr = cache_err.to_string();
        return Ok(logs.into_build_output(
            false,
            1,
            false,
            model_step.cache_report,
            Some(cache_err),
        ));
    }
    let model_cache_report = model_step.cache_report;
    append_output(&mut logs.stdout, &mut logs.stderr, &model_step.output);
    if !model_step.ok {
        return Ok(logs.into_build_output(
            false,
            model_step.output.exit_code,
            model_step.output.timed_out,
            model_cache_report,
            None,
        ));
    }

    let sol_res = compile_challenge_and_solution_incremental(&req, &mut logs)?;
    logs.solution_modules_ms = Some(sol_res.solution_modules_ms);
    logs.module_timings = sol_res.module_timings;
    logs.incremental_plan = sol_res.plan;
    if let Some(failed) = sol_res.failed {
        return Ok(logs.into_build_output(
            false,
            failed.exit_code,
            failed.timed_out,
            model_cache_report,
            None,
        ));
    }

    let targets = build_export_targets(req.contract);
    if let Some(failed) = export_judge_modules(
        req.sandbox,
        req.leanexport,
        req.judge_dir,
        &targets,
        &mut logs,
    )? {
        return Ok(logs.into_build_output(
            false,
            failed.exit_code,
            failed.timed_out,
            model_cache_report,
            None,
        ));
    }

    Ok(logs.into_build_output(true, 0, false, model_cache_report, None))
}

fn build_comparator_stage_timings(
    model_olean_ms: Option<u64>,
    solution_modules_ms: Option<u64>,
    module_timings: Vec<ModuleCompileTiming>,
    comparator_total_ms: Option<u64>,
    nanoda_marker_ms: Option<u64>,
    nanoda_ran: bool,
) -> SixStageTimings {
    let (comparator_ms, nanoda_ms) = match (comparator_total_ms, nanoda_ran, nanoda_marker_ms) {
        (Some(total), true, Some(mark)) => {
            let cmp = mark.min(total);
            (Some(cmp), Some(total.saturating_sub(cmp)))
        }
        (Some(total), true, None) => (Some(total), Some(0)),
        (total, false, _) => (total, None),
        (None, true, _) => (None, Some(0)),
    };
    SixStageTimings {
        charon_ms: None,
        aeneas_ms: None,
        extract_combined_ms: None,
        model_olean_ms,
        solution_modules_ms,
        comparator_ms,
        nanoda_ms,
        total_ms: model_olean_ms
            .unwrap_or(0)
            .saturating_add(solution_modules_ms.unwrap_or(0))
            .saturating_add(comparator_total_ms.unwrap_or(0)),
        module_timings,
    }
}

fn record_compile_chunk(is_challenge: bool, out: &CommandOutput, logs: &mut SandboxLogAccumulator) {
    let fresh_chunk = out.combined();
    // Strictly isolate `GATE_TYPE_CONSTS` extraction to the controlled `Challenge.lean`
    // elaboration step so `Solution.lean` or comparator logs can NEVER forge/overwrite it.
    if is_challenge {
        logs.challenge_output = fresh_chunk.clone();
    } else if !fresh_chunk.trim().is_empty() {
        append_line(&mut logs.solution_compile_output, &fresh_chunk);
    }
    if !fresh_chunk.trim().is_empty() {
        append_line(&mut logs.fresh_lean_output, &fresh_chunk);
    }
    append_output(&mut logs.stdout, &mut logs.stderr, out);
}

fn export_judge_modules(
    sandbox: &SandboxSpec<'_>,
    leanexport: &Path,
    judge_dir: &Path,
    targets: &[String],
    logs: &mut SandboxLogAccumulator,
) -> Result<Option<CommandOutput>> {
    for (module, dest_file) in [
        ("Challenge", "challenge.export"),
        ("Solution", "solution.export"),
    ] {
        let mut args = vec![module.to_string(), "--".to_string()];
        args.extend(targets.iter().cloned());
        let out = run_in_readonly_runtime_sandbox(sandbox, leanexport, &args, None)?;
        if out.timed_out || out.exit_code != 0 {
            append_output(&mut logs.stdout, &mut logs.stderr, &out);
            return Ok(Some(out));
        }
        fs::write(judge_dir.join(dest_file), out.stdout.as_bytes())?;
        if !out.stderr.trim().is_empty() {
            append_line(&mut logs.stderr, &out.stderr);
        }
    }
    Ok(None)
}

mod compile;
use compile::*;
mod incremental_compile;
pub use incremental_compile::IncrementalComparatorContext;
use incremental_compile::*;
mod render;
pub use render::*;

#[cfg(test)]
mod tests;
