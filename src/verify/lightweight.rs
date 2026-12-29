use super::*;

pub(super) fn run_lightweight(
    ctx: VerifyContext<'_>,
    prelude_text: &str,
    helper_texts: &[String],
    spec_texts: &[String],
) -> Result<VerifyReport> {
    let required_theorems = resolve_theorems(ctx.cfg, spec_texts);
    let ctx = match reject_lightweight_compat_injection(
        ctx,
        required_theorems.len(),
        prelude_text,
        helper_texts,
        spec_texts,
    ) {
        Ok(ctx) => ctx,
        Err(report) => return Ok(*report),
    };
    let (mut ctx, isolated) =
        match prepare_lightweight_workspace_and_cache(ctx, required_theorems.len()) {
            Ok(ready) => ready,
            Err(report) => return Ok(*report),
        };
    let crate_name = isolated.crate_name.clone();
    let extract_key = compute_extract_key_if_cached(&ctx, &isolated)?;
    let extract_cache_ctx = build_extract_cache_context(&ctx.cache_root, &extract_key);
    let sources = crate::extract::LeanSourceBundle {
        prelude_text,
        helper_texts,
        spec_texts,
    };
    let result = run_extraction_and_lean_with_cache(
        &isolated,
        ctx.cfg,
        ctx.toolchain,
        &ctx.runtime_inspection,
        &sources,
        extract_cache_ctx,
    )?;
    ctx.cache_report.extract = result.cache_report.clone();
    finalize_verification_scope_key(&mut ctx);

    if let Some(cache_err) = result.cache_integrity_error {
        return Ok(build_extract_cache_failure_report(
            ctx,
            &crate_name,
            cache_err,
            required_theorems.len(),
            false,
        ));
    }

    attach_extracted_lean_digests(&mut ctx.inputs, &result);
    Ok(build_lightweight_report(
        ctx,
        &crate_name,
        &isolated.crate_dir,
        &required_theorems,
        result,
    ))
}

fn reject_lightweight_compat_injection<'a>(
    ctx: VerifyContext<'a>,
    required_count: usize,
    prelude_text: &str,
    helper_texts: &[String],
    spec_texts: &[String],
) -> std::result::Result<VerifyContext<'a>, Box<VerifyReport>> {
    let injection_diags =
        collect_lightweight_compat_injection_diags(prelude_text, helper_texts, spec_texts);
    if injection_diags.is_empty() {
        return Ok(ctx);
    }
    let errors: Vec<String> = injection_diags.iter().map(|d| d.message.clone()).collect();
    let diag_text = errors.join("\n");
    Err(Box::new(build_early_failure(EarlyFailureInput {
        cfg: ctx.cfg,
        crate_name: ctx.cfg.package.as_deref().unwrap_or("unknown"),
        inputs: ctx.inputs,
        cache: ctx.cache_report,
        doctor: ctx.doctor,
        runtime: ctx.runtime_inspection.report,
        baseline_audit: ctx.baseline_audit,
        required_count,
        errors,
        structured: injection_diags,
        diagnostics: diag_text,
        started: ctx.started,
    })))
}

fn prepare_lightweight_workspace_and_cache<'a>(
    mut ctx: VerifyContext<'a>,
    required_count: usize,
) -> std::result::Result<(VerifyContext<'a>, IsolatedWorkspace), Box<VerifyReport>> {
    let isolated = match prepare_isolated_crate_for_config(ctx.cfg, ctx.toolchain) {
        Ok(iso) => iso,
        Err(ws_err) => {
            return Err(Box::new(build_workspace_prep_failure_report(
                ctx,
                ws_err,
                required_count,
                false,
            )));
        }
    };
    attach_workspace_inputs(&mut ctx.inputs, &isolated);
    let crate_name = isolated.crate_name.clone();
    if let Err(cache_err) = finalize_cache_root_after_workspace(&mut ctx, &isolated) {
        return Err(Box::new(build_extract_cache_failure_report(
            ctx,
            &crate_name,
            cache_err,
            required_count,
            false,
        )));
    }
    Ok((ctx, isolated))
}

fn attach_extracted_lean_digests(inputs: &mut InputDigests, result: &ExtractionResult) {
    attach_rust_sources_digest(inputs, result.rust_sources_sha256.clone());
    if let Some(ref ext) = result.extracted_lean {
        inputs.extracted_lean_sha256 = Some(sha256_bytes(ext.as_bytes()));
    }
    if let Some(ref model) = result.model_lean {
        inputs.model_lean_sha256 = Some(sha256_bytes(model.as_bytes()));
    }
}

pub(super) fn collect_lightweight_compat_injection_diags(
    prelude_text: &str,
    helper_texts: &[String],
    spec_texts: &[String],
) -> Vec<StructuredDiagnostic> {
    let mut combined = String::from(prelude_text);
    for helper in helper_texts {
        if !combined.is_empty() {
            combined.push_str("\n\n");
        }
        combined.push_str(helper);
    }
    let mut diags = detect_user_compat_alias_injection(
        "Model.lean(prelude+helpers)",
        &combined,
        DiagnosticStage::Assemble,
    );
    if !diags.is_empty() {
        return diags;
    }
    for spec in spec_texts {
        if !combined.is_empty() {
            combined.push_str("\n\n");
        }
        combined.push_str(spec);
    }
    diags.extend(detect_user_compat_alias_injection(
        "Verify.lean(prelude+helpers+specs)",
        &combined,
        DiagnosticStage::Lean,
    ));
    diags
}

pub(super) fn build_lightweight_report(
    ctx: VerifyContext<'_>,
    crate_name: &str,
    crate_dir: &Path,
    required_theorems: &[String],
    result: ExtractionResult,
) -> VerifyReport {
    let extract_code = Some(result.extract_output.exit_code);
    let mut stages = StageBreakdown::not_run_all(false, false, false);

    if result.extract_output.timed_out || result.extract_output.exit_code != 0 {
        let msg = format_extract_failure(&result.extract_output);
        stages.extract = StageOutcome::failed(extract_code, 1, 0, 1, Some(msg.clone()));
        let diags = classify_extract_diagnostics(&result.extract_output, Some(crate_dir));
        return build_report_from_parts(ReportParts {
            cfg: ctx.cfg,
            crate_name: crate_name.to_string(),
            passed: false,
            inputs: ctx.inputs,
            cache: ctx.cache_report,
            stages,
            theorems: Vec::new(),
            counterexamples: Vec::new(),
            errors: vec![msg],
            structured_diagnostics: diags,
            extract_exit_code: extract_code,
            lean_exit_code: None,
            diagnostics: tail_chars(&result.extract_output.combined(), DIAGNOSTICS_TAIL_BYTES),
            doctor: ctx.doctor,
            runtime: ctx.runtime_inspection.report,
            baseline_audit: ctx.baseline_audit,
            comparator: None,
            coverage: None,
            native_clamp_audit: result.native_clamp_audit,
            pending_obligations: Vec::new(),
            required_theorems: required_theorems.len(),
            started: ctx.started,
        });
    }

    stages.extract = StageOutcome::passed(extract_code, 1, None);
    if let Some(err) = result.assembly_error {
        stages.assemble = StageOutcome::failed(None, 1, 0, 1, Some(err.clone()));
        let diags = if result.external_def_diagnostics.is_empty() {
            vec![simple_diag(
                DiagnosticStage::Assemble,
                RootCauseCategory::AssemblyError,
                err.clone(),
            )]
        } else {
            result.external_def_diagnostics
        };
        return build_report_from_parts(ReportParts {
            cfg: ctx.cfg,
            crate_name: crate_name.to_string(),
            passed: false,
            inputs: ctx.inputs,
            cache: ctx.cache_report,
            stages,
            theorems: Vec::new(),
            counterexamples: Vec::new(),
            errors: vec![err],
            structured_diagnostics: diags,
            extract_exit_code: extract_code,
            lean_exit_code: None,
            diagnostics: tail_chars(&result.extract_output.combined(), DIAGNOSTICS_TAIL_BYTES),
            doctor: ctx.doctor,
            runtime: ctx.runtime_inspection.report,
            baseline_audit: ctx.baseline_audit,
            comparator: None,
            coverage: None,
            native_clamp_audit: result.native_clamp_audit,
            pending_obligations: Vec::new(),
            required_theorems: required_theorems.len(),
            started: ctx.started,
        });
    }

    stages.assemble = StageOutcome::passed(None, 1, None);
    finalize_lightweight_lean(
        ctx,
        crate_name,
        required_theorems,
        extract_code,
        stages,
        result,
    )
}

pub(super) fn finalize_lightweight_lean(
    ctx: VerifyContext<'_>,
    crate_name: &str,
    required_theorems: &[String],
    extract_code: Option<i32>,
    mut stages: StageBreakdown,
    result: ExtractionResult,
) -> VerifyReport {
    let Some(lean_out) = result.lean_output else {
        return missing_lean_output_report(
            ctx,
            crate_name,
            required_theorems.len(),
            extract_code,
            stages,
            result.native_clamp_audit,
        );
    };

    let combined = lean_out.combined();
    let lean_code = if lean_out.timed_out {
        -1
    } else {
        lean_out.exit_code
    };
    let mut audit = verify_axioms(
        &combined,
        lean_code,
        required_theorems,
        &ctx.cfg.allowed_axioms,
    );
    if lean_out.timed_out {
        audit.errors.push("lean verification timed out".to_string());
    }
    let counterexamples = extract_counterexamples(&combined);
    let mut structured = Vec::new();
    collect_model_forbidden_diags(
        result.model_lean.as_deref(),
        &mut audit.errors,
        &mut structured,
    );

    let passed = audit.errors.is_empty()
        && !audit.theorems.is_empty()
        && audit.theorems.iter().all(|t| t.verified);
    stages.lean = build_lightweight_lean_stage(
        lean_code,
        lean_out.timed_out,
        passed,
        &audit.theorems,
        required_theorems.len(),
    );
    stages.lean_kernel = StageOutcome::not_applicable(
        "lightweight mode is diagnostic-only and does not run comparator/kernel verification",
    );

    if !passed {
        structured.extend(classify_lean_diagnostics(
            &combined,
            Some(lean_code),
            DiagnosticStage::Lean,
        ));
    }

    build_report_from_parts(ReportParts {
        cfg: ctx.cfg,
        crate_name: crate_name.to_string(),
        passed,
        inputs: ctx.inputs,
        cache: ctx.cache_report,
        stages,
        theorems: audit.theorems,
        counterexamples,
        errors: audit.errors,
        structured_diagnostics: structured,
        extract_exit_code: extract_code,
        lean_exit_code: Some(lean_out.exit_code),
        diagnostics: tail_chars(&combined, DIAGNOSTICS_TAIL_BYTES),
        doctor: ctx.doctor,
        runtime: ctx.runtime_inspection.report,
        baseline_audit: ctx.baseline_audit,
        comparator: None,
        coverage: None,
        native_clamp_audit: result.native_clamp_audit,
        pending_obligations: Vec::new(),
        required_theorems: required_theorems.len(),
        started: ctx.started,
    })
}

fn missing_lean_output_report(
    ctx: VerifyContext<'_>,
    crate_name: &str,
    required_theorems: usize,
    extract_code: Option<i32>,
    mut stages: StageBreakdown,
    native_clamp_audit: Option<NativeClampAuditReport>,
) -> VerifyReport {
    stages.lean = StageOutcome::not_run();
    build_report_from_parts(ReportParts {
        cfg: ctx.cfg,
        crate_name: crate_name.to_string(),
        passed: false,
        inputs: ctx.inputs,
        cache: ctx.cache_report,
        stages,
        theorems: Vec::new(),
        counterexamples: Vec::new(),
        errors: vec!["lean process did not run".to_string()],
        structured_diagnostics: Vec::new(),
        extract_exit_code: extract_code,
        lean_exit_code: None,
        diagnostics: String::new(),
        doctor: ctx.doctor,
        runtime: ctx.runtime_inspection.report,
        baseline_audit: ctx.baseline_audit,
        comparator: None,
        coverage: None,
        native_clamp_audit,
        pending_obligations: Vec::new(),
        required_theorems,
        started: ctx.started,
    })
}

fn collect_model_forbidden_diags(
    model_lean: Option<&str>,
    errors: &mut Vec<String>,
    structured: &mut Vec<StructuredDiagnostic>,
) {
    let Some(model) = model_lean else {
        return;
    };
    for d in detect_forbidden_lean_constructs("Model.lean", model, DiagnosticStage::Assemble) {
        errors.push(d.message.clone());
        structured.push(d);
    }
}

fn build_lightweight_lean_stage(
    lean_code: i32,
    timed_out: bool,
    passed: bool,
    theorems: &[TheoremReport],
    required_len: usize,
) -> StageOutcome {
    if lean_code == 0 && !timed_out && passed {
        return StageOutcome::passed(
            Some(0),
            theorems.len().max(1),
            Some("lightweight diagnostic check passed (not formally kernel-verified)".to_string()),
        );
    }
    let diag_ok = theorems.iter().filter(|t| t.verified).count();
    let total = theorems.len().max(required_len.max(1));
    StageOutcome::failed(
        Some(lean_code),
        total,
        diag_ok,
        total.saturating_sub(diag_ok).max(1),
        None,
    )
}

pub(super) fn load_prelude(cfg: &ResolvedVerifyConfig) -> Result<(String, String, String)> {
    let Some(path) = &cfg.prelude else {
        let builtin = cfg.runtime.profile.builtin_prelude().to_string();
        let source = match cfg.runtime.profile {
            RuntimeProfile::MinimalPrelude => "builtin_minimal_prelude",
            RuntimeProfile::AeneasCore => "aeneas_core_runtime",
        };
        let sha = sha256_bytes(builtin.as_bytes());
        return Ok((builtin, source.to_string(), sha));
    };
    let raw = fs::read_to_string(path)
        .with_context(|| format!("failed to read Lean prelude {}", path.display()))?;
    let text =
        if cfg.runtime.profile == RuntimeProfile::AeneasCore && !raw.contains("import Aeneas") {
            format!("{}\n{raw}", cfg.runtime.profile.builtin_prelude())
        } else {
            raw
        };
    let sha = sha256_bytes(text.as_bytes());
    Ok((text, "custom_file".to_string(), sha))
}

pub(super) fn load_text_files(
    paths: &[std::path::PathBuf],
    base_dir: &Path,
    label: &str,
) -> Result<(Vec<String>, BTreeMap<String, String>)> {
    let mut texts = Vec::new();
    let mut digests = BTreeMap::new();
    for path in paths {
        let text = fs::read_to_string(path)
            .with_context(|| format!("failed to read Lean {label} {}", path.display()))?;
        let key = path
            .strip_prefix(base_dir)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        digests.insert(key, sha256_bytes(text.as_bytes()));
        texts.push(text);
    }
    Ok((texts, digests))
}

pub(super) fn attach_workspace_inputs(inputs: &mut InputDigests, isolated: &IsolatedWorkspace) {
    inputs.manifest_sha256 = isolated.manifest_sha256.clone();
    inputs.cargo_lock_sha256 = isolated.cargo_lock_sha256.clone();
    attach_rust_sources_digest(inputs, isolated.rust_sources_sha256.clone());
    if isolated.is_workspace || isolated.packages.len() > 1 {
        let mut members: Vec<String> = isolated
            .packages
            .iter()
            .map(|p| {
                if p.rel_dir.is_empty() {
                    p.package_name.clone()
                } else {
                    format!("{} ({})", p.package_name, p.rel_dir)
                }
            })
            .collect();
        members.sort();
        inputs.workspace_members_closure = members;
    }
    let has_any_feat = isolated
        .resolved_features_by_pkg
        .values()
        .any(|v| !v.is_empty());
    if has_any_feat || isolated.is_workspace || isolated.packages.len() > 1 {
        inputs.resolved_features = isolated.resolved_features_by_pkg.clone();
    }
    inputs.active_cfg = isolated.validated_cfgs.clone();
}

pub(super) fn build_workspace_prep_failure_report(
    ctx: VerifyContext<'_>,
    ws_err: WorkspacePrepError,
    required_count: usize,
    needs_coverage: bool,
) -> VerifyReport {
    let needs_lean_kernel = ctx.cfg.mode.is_strict_or_higher();
    let needs_nanoda = ctx.cfg.mode == VerificationMode::Critical;
    let mut stages = StageBreakdown::not_run_all(needs_lean_kernel, needs_nanoda, needs_coverage);
    stages.extract = StageOutcome::failed(ws_err.exit_code, 1, 0, 1, Some(ws_err.message.clone()));
    let span = ws_err.path.as_ref().map(|p| SourceSpan {
        file: p.clone(),
        line: None,
        col: None,
        end_line: None,
        end_col: None,
    });
    let diag = StructuredDiagnostic {
        stage: DiagnosticStage::Extract,
        category: ws_err.category,
        message: ws_err.message.clone(),
        span,
        exit_code: ws_err.exit_code,
        symbol: None,
    };
    build_report_from_parts(ReportParts {
        cfg: ctx.cfg,
        crate_name: ctx.cfg.package.as_deref().unwrap_or("unknown").to_string(),
        passed: false,
        inputs: ctx.inputs,
        cache: ctx.cache_report,
        stages,
        theorems: Vec::new(),
        counterexamples: Vec::new(),
        errors: vec![ws_err.message],
        structured_diagnostics: vec![diag],
        extract_exit_code: ws_err.exit_code,
        lean_exit_code: None,
        diagnostics: tail_chars(&ws_err.raw_diagnostics, DIAGNOSTICS_TAIL_BYTES),
        doctor: ctx.doctor,
        runtime: ctx.runtime_inspection.report,
        baseline_audit: ctx.baseline_audit,
        comparator: None,
        coverage: None,
        native_clamp_audit: None,
        pending_obligations: Vec::new(),
        required_theorems: required_count,
        started: ctx.started,
    })
}

pub(super) fn collect_protected_runtime_roots(
    cfg: &ResolvedVerifyConfig,
    toolchain: &ResolvedToolchain,
    inspection: &RuntimeBundleInspection,
) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    for cand in [
        inspection.bundle_root.as_ref(),
        cfg.runtime.bundle_dir.as_ref(),
        toolchain.runtime_bundle.as_ref(),
    ]
    .into_iter()
    .flatten()
    {
        if !roots.contains(cand) {
            roots.push(cand.clone());
        }
    }
    roots
}
