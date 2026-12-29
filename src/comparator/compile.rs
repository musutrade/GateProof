use super::*;

pub(super) struct ModelCompileStep {
    pub(super) ok: bool,
    pub(super) output: CommandOutput,
    pub(super) cache_report: CacheLayerReport,
    pub(super) cache_integrity_error: Option<CacheIntegrityError>,
}

pub(super) fn compile_or_restore_model(
    sandbox: &SandboxSpec<'_>,
    lean: &Path,
    judge_dir: &Path,
    runtime_profile: RuntimeProfile,
    model_lean_sha256: &str,
    model_cache: Option<&ModelCacheContext<'_>>,
) -> Result<ModelCompileStep> {
    let out_dir = judge_dir.join("out");
    let computed_key =
        match compute_optional_model_key(model_cache, runtime_profile, model_lean_sha256) {
            Ok(k) => k,
            Err(step) => return Ok(*step),
        };

    if let (Some(mc), Some(ref key)) = (model_cache, &computed_key) {
        if let Some(step) = try_restore_cached_model(mc, key, &out_dir) {
            return Ok(step);
        }
    }

    let started = std::time::Instant::now();
    let args = vec![
        "-R".to_string(),
        ".".to_string(),
        "-o".to_string(),
        "/tmp/gp-work/out/Model.olean".to_string(),
        "Model.lean".to_string(),
    ];
    let out = run_in_readonly_runtime_sandbox(sandbox, lean, &args, None)?;
    let elapsed_ms = started.elapsed().as_millis() as u64;
    Ok(finalize_compiled_model_step(
        model_cache,
        computed_key,
        &out_dir,
        out,
        elapsed_ms,
    ))
}

fn compute_optional_model_key(
    model_cache: Option<&ModelCacheContext<'_>>,
    runtime_profile: RuntimeProfile,
    model_lean_sha256: &str,
) -> std::result::Result<Option<String>, Box<ModelCompileStep>> {
    let Some(mc) = model_cache else {
        return Ok(None);
    };
    compute_model_key_from_ctx(mc, runtime_profile, model_lean_sha256)
        .map(Some)
        .map_err(|err| {
            Box::new(ModelCompileStep {
                ok: false,
                output: empty_cmd_out(),
                cache_report: CacheLayerReport::corrupted(None, err.to_string()),
                cache_integrity_error: Some(err),
            })
        })
}

fn try_restore_cached_model(
    mc: &ModelCacheContext<'_>,
    key: &str,
    out_dir: &Path,
) -> Option<ModelCompileStep> {
    match lookup_model_cache(mc.cache_root, key, out_dir) {
        Ok(ModelCacheLookup::Hit(restored)) => Some(ModelCompileStep {
            ok: true,
            output: restored.output,
            cache_report: CacheLayerReport {
                status: "hit".to_string(),
                key_sha256: Some(key.to_string()),
                stored: Some(false),
                verified_files: Some(restored.verified_files),
                elapsed_ms: Some(restored.elapsed_ms),
                detail: Some(
                    "restored verified Model.olean into isolated TempDir; Challenge/Solution/kernels still run fresh"
                        .to_string(),
                ),
            },
            cache_integrity_error: None,
        }),
        Ok(ModelCacheLookup::Miss) => None,
        Err(err) => Some(ModelCompileStep {
            ok: false,
            output: empty_cmd_out(),
            cache_report: CacheLayerReport::corrupted(Some(key.to_string()), err.to_string()),
            cache_integrity_error: Some(err),
        }),
    }
}

fn finalize_compiled_model_step(
    model_cache: Option<&ModelCacheContext<'_>>,
    computed_key: Option<String>,
    out_dir: &Path,
    out: CommandOutput,
    elapsed_ms: u64,
) -> ModelCompileStep {
    let ok = !out.timed_out && out.exit_code == 0;
    let (Some(mc), Some(key)) = (model_cache, computed_key) else {
        return ModelCompileStep {
            ok,
            output: out,
            cache_report: CacheLayerReport::disabled(),
            cache_integrity_error: None,
        };
    };
    if !ok {
        return ModelCompileStep {
            ok: false,
            output: out,
            cache_report: CacheLayerReport {
                status: "miss".to_string(),
                key_sha256: Some(key),
                stored: Some(false),
                verified_files: None,
                elapsed_ms: Some(elapsed_ms),
                detail: Some("Model.lean compilation failed; output not cached".to_string()),
            },
            cache_integrity_error: None,
        };
    }
    match store_model_cache(mc.cache_root, &key, out_dir, &out) {
        Ok(outcome) => ModelCompileStep {
            ok: true,
            output: out,
            cache_report: make_model_store_report(key, outcome, elapsed_ms),
            cache_integrity_error: None,
        },
        Err(err) => ModelCompileStep {
            ok: false,
            output: out,
            cache_report: CacheLayerReport::corrupted(Some(key), err.to_string()),
            cache_integrity_error: Some(err),
        },
    }
}

pub(super) fn make_model_store_report(
    key: String,
    outcome: CacheStoreOutcome,
    elapsed_ms: u64,
) -> CacheLayerReport {
    let (stored, verified_files, detail) = match outcome {
        CacheStoreOutcome::Published { verified_files } => (
            true,
            Some(verified_files),
            "cold Model.lean compilation succeeded and atomically published to controlled cache",
        ),
        CacheStoreOutcome::VerifiedConcurrentWinner { verified_files } => (
            false,
            Some(verified_files),
            "cold Model.lean compilation succeeded; concurrent winner already published and passed full integrity verification",
        ),
        CacheStoreOutcome::Skipped => (false, None, "Model.lean output not cached"),
    };
    CacheLayerReport {
        status: "miss".to_string(),
        key_sha256: Some(key),
        stored: Some(stored),
        verified_files,
        elapsed_ms: Some(elapsed_ms),
        detail: Some(detail.to_string()),
    }
}

pub(super) fn compute_model_key_from_ctx(
    mc: &ModelCacheContext<'_>,
    runtime_profile: RuntimeProfile,
    model_lean_sha256: &str,
) -> Result<String, CacheIntegrityError> {
    ModelCacheKeyInput {
        schema: MODEL_CACHE_SCHEMA,
        plugin_version: env!("CARGO_PKG_VERSION"),
        extract_cache_key: mc.extract_cache_key,
        model_lean_sha256,
        prelude_source: mc.prelude_source,
        prelude_sha256: mc.prelude_sha256,
        helpers_sha256: mc.helpers_sha256,
        tool_lock_sha256: mc.tool_lock_sha256,
        toolchain_digest_sha256: mc.toolchain_digest_sha256,
        runtime_profile,
        runtime_manifest_sha256: mc.runtime_manifest_sha256,
        runtime_bundle_sha256: mc.runtime_bundle_sha256,
        native_clamp_adapter_enabled: mc.native_clamp_adapter_enabled,
        native_clamp_adapter_sha256: mc.native_clamp_adapter_sha256,
    }
    .compute_key()
}

pub(super) fn empty_cmd_out() -> CommandOutput {
    CommandOutput {
        exit_code: 1,
        stdout: String::new(),
        stderr: String::new(),
        timed_out: false,
    }
}

pub(super) fn cache_corruption_outcome(
    input: &ComparatorInput<'_>,
    model_lean_sha256: String,
    cache_err: CacheIntegrityError,
    model_cache_report: CacheLayerReport,
) -> ComparatorOutcome {
    let err_msg = cache_err.to_string();
    let theorems = input
        .contract
        .theorems
        .iter()
        .map(|t| TheoremReport {
            theorem: t.name.clone(),
            printed_name: None,
            axioms: Vec::new(),
            forbidden_axioms: Vec::new(),
            verified: false,
        })
        .collect();
    let external_kernels = if input.mode == VerificationMode::Critical {
        vec!["nanoda_bin".to_string()]
    } else {
        Vec::new()
    };
    ComparatorOutcome {
        command_output: CommandOutput {
            exit_code: 1,
            stdout: String::new(),
            stderr: err_msg.clone(),
            timed_out: false,
        },
        report: ComparatorReport {
            enabled: true,
            mode: input.mode,
            runtime_profile: input.runtime_profile,
            sandbox: "bwrap".to_string(),
            external_kernels,
            exit_code: Some(1),
            lean_build_passed: false,
            lean_kernel_ran: false,
            lean_kernel_accepted: false,
            nanoda_kernel_ran: false,
            nanoda_kernel_accepted: (input.mode == VerificationMode::Critical).then_some(false),
            solution_okay: false,
            model_lean_sha256,
            errors: vec![err_msg],
        },
        theorems,
        proved_theorems: BTreeSet::new(),
        elaborated_type_constants: BTreeMap::new(),
        counterexamples: Vec::new(),
        static_diagnostics: Vec::new(),
        model_cache_report,
        cache_integrity_error: Some(cache_err),
        submodule_layout: None,
        solution_compile_output: String::new(),
        solution_sources: Vec::new(),
        stage_timings: SixStageTimings::default(),
        incremental_plan: None,
    }
}

pub(super) fn build_export_targets(contract: &ResolvedContract) -> Vec<String> {
    let mut targets = Vec::new();
    if contract.allowed_axioms.contains("Quot.sound") {
        targets.extend(["Quot", "Quot.mk", "Quot.lift", "Quot.ind"].map(str::to_string));
    }
    for thm in &contract.theorems {
        targets.push(thm.name.clone());
    }
    for ax in &contract.allowed_axioms {
        targets.push(ax.clone());
    }
    targets.extend(PRIMITIVE_EXPORT_TARGETS.iter().map(|s| (*s).to_string()));
    targets
}

pub(super) fn append_output(stdout_acc: &mut String, stderr_acc: &mut String, out: &CommandOutput) {
    if !out.stdout.trim().is_empty() {
        append_line(stdout_acc, &out.stdout);
    }
    if !out.stderr.trim().is_empty() {
        append_line(stderr_acc, &out.stderr);
    }
}

pub(super) fn append_line(acc: &mut String, chunk: &str) {
    if !acc.is_empty() && !acc.ends_with('\n') {
        acc.push('\n');
    }
    acc.push_str(chunk);
}

pub(super) fn merge_command_outputs(first: CommandOutput, second: CommandOutput) -> CommandOutput {
    let mut stdout = first.stdout;
    let mut stderr = first.stderr;
    append_output(&mut stdout, &mut stderr, &second);
    CommandOutput {
        exit_code: second.exit_code,
        stdout,
        stderr,
        timed_out: first.timed_out || second.timed_out,
    }
}

pub(super) fn static_rejection_outcome(
    input: &ComparatorInput<'_>,
    model_lean_sha256: String,
    static_diags: Vec<StructuredDiagnostic>,
) -> ComparatorOutcome {
    let errors: Vec<String> = static_diags.iter().map(|d| d.message.clone()).collect();
    let theorems = input
        .contract
        .theorems
        .iter()
        .map(|t| TheoremReport {
            theorem: t.name.clone(),
            printed_name: None,
            axioms: Vec::new(),
            forbidden_axioms: Vec::new(),
            verified: false,
        })
        .collect();
    let external_kernels = if input.mode == VerificationMode::Critical {
        vec!["nanoda_bin".to_string()]
    } else {
        Vec::new()
    };
    ComparatorOutcome {
        command_output: CommandOutput {
            exit_code: 1,
            stdout: String::new(),
            stderr: errors.join("\n"),
            timed_out: false,
        },
        report: ComparatorReport {
            enabled: true,
            mode: input.mode,
            runtime_profile: input.runtime_profile,
            sandbox: "bwrap".to_string(),
            external_kernels,
            exit_code: None,
            lean_build_passed: false,
            lean_kernel_ran: false,
            lean_kernel_accepted: false,
            nanoda_kernel_ran: false,
            nanoda_kernel_accepted: (input.mode == VerificationMode::Critical).then_some(false),
            solution_okay: false,
            model_lean_sha256,
            errors,
        },
        theorems,
        proved_theorems: BTreeSet::new(),
        elaborated_type_constants: BTreeMap::new(),
        counterexamples: Vec::new(),
        static_diagnostics: static_diags,
        model_cache_report: if input.model_cache.is_some() {
            CacheLayerReport::not_run()
        } else {
            CacheLayerReport::disabled()
        },
        cache_integrity_error: None,
        submodule_layout: None,
        solution_compile_output: String::new(),
        solution_sources: Vec::new(),
        stage_timings: SixStageTimings::default(),
        incremental_plan: None,
    }
}

pub(super) fn write_judge_files(
    judge_dir: &Path,
    model_lean: &str,
    challenge_lean: &str,
    solution_lean: &str,
    contract: &ResolvedContract,
    mode: VerificationMode,
) -> Result<()> {
    let theorem_names: Vec<&str> = contract.theorems.iter().map(|t| t.name.as_str()).collect();
    let permitted_axioms: Vec<&str> = contract.allowed_axioms.iter().map(String::as_str).collect();
    let mut cmp_cfg = json!({
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": theorem_names,
        "permitted_axioms": permitted_axioms,
    });
    if mode == VerificationMode::Critical {
        cmp_cfg["external_kernels"] = json!({ "nanoda": ["nanoda_bin"] });
    }

    fs::write(judge_dir.join("Model.lean"), model_lean)?;
    fs::write(judge_dir.join("Challenge.lean"), challenge_lean)?;
    fs::write(judge_dir.join("Solution.lean"), solution_lean)?;
    fs::write(
        judge_dir.join("comparator.json"),
        serde_json::to_string_pretty(&cmp_cfg)?,
    )?;
    Ok(())
}
