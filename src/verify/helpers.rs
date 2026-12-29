use super::*;

pub(super) fn finalize_cache_root_after_workspace(
    ctx: &mut VerifyContext<'_>,
    isolated: &IsolatedWorkspace,
) -> std::result::Result<(), CacheIntegrityError> {
    let Some(ref raw_dir) = ctx.raw_cache_dir else {
        return Ok(());
    };
    let protected_rt =
        collect_protected_runtime_roots(ctx.cfg, ctx.toolchain, &ctx.runtime_inspection);
    let mut forbidden: Vec<(&str, &Path)> = protected_rt
        .iter()
        .map(|p| ("configured runtime bundle", p.as_path()))
        .collect();
    forbidden.push(("workspace root", isolated.source_workspace_root.as_path()));
    forbidden.push((
        "target package directory",
        isolated.source_crate_dir.as_path(),
    ));
    for pkg in &isolated.packages {
        forbidden.push(("workspace member directory", pkg.source_dir.as_path()));
    }
    match validate_cache_root_with_forbidden(
        raw_dir,
        ctx.runtime_inspection.bundle_root.as_deref(),
        &forbidden,
    ) {
        Ok(canon) => {
            ctx.cache_report.cache_dir = Some(canon.display().to_string());
            ctx.cache_root = Some(canon);
            Ok(())
        }
        Err(err) => {
            ctx.cache_report.extract = CacheLayerReport::corrupted(None, err.to_string());
            Err(err)
        }
    }
}

pub(super) fn compute_extract_key_if_cached(
    ctx: &VerifyContext<'_>,
    isolated: &IsolatedWorkspace,
) -> Result<Option<String>> {
    if ctx.cache_root.is_none() {
        return Ok(None);
    }
    let deps: Vec<ExtractDepKeyEntry<'_>> = isolated
        .extract_deps
        .iter()
        .map(|d| ExtractDepKeyEntry {
            package_name: &d.package_name,
            crate_ident: &d.crate_ident,
            rel_dir: &d.rel_dir,
            has_default_feature: d.has_default_feature,
            resolved_features: &d.resolved_features,
        })
        .collect();
    let retained_cargo_env = canonical_retained_cargo_env(&ctx.toolchain.cargo_env);
    let isolated_temp_parent = isolated.temp_parent_dir.to_string_lossy();
    let input = ExtractCacheKeyInput {
        schema: EXTRACT_CACHE_SCHEMA,
        plugin_version: env!("CARGO_PKG_VERSION"),
        tool_lock_sha256: ctx.inputs.tool_lock_sha256.as_deref(),
        toolchain_digest_sha256: &ctx.inputs.toolchain_digest_sha256,
        manifest_sha256: &ctx.inputs.manifest_sha256,
        rust_sources_closure_sha256: ctx.inputs.rust_sources_closure_sha256.as_deref(),
        cargo_lock_sha256: ctx.inputs.cargo_lock_sha256.as_deref(),
        is_workspace: isolated.is_workspace,
        target_package: &isolated.crate_name,
        target_crate_ident: &isolated.crate_ident,
        target_rel_dir: &isolated.crate_rel_dir,
        target_has_default_feature: isolated.target_has_default_feature,
        target_resolved_features: &isolated.target_resolved_features,
        extract_deps: deps,
        requested_features: &ctx.cfg.features,
        no_default_features: ctx.cfg.no_default_features,
        resolved_features_by_pkg: &isolated.resolved_features_by_pkg,
        active_cfg: &isolated.validated_cfgs,
        include_namespaces: ctx.cfg.include_namespaces.as_deref(),
        charon_args: ctx.cfg.charon_args.as_deref(),
        aeneas_args: ctx.cfg.aeneas_args.as_deref(),
        keep_trait_impls: ctx.cfg.keep_trait_impls,
        extract_defs: &ctx.cfg.extract_defs,
        runtime_profile: ctx.cfg.runtime.profile,
        runtime_manifest_sha256: ctx.inputs.runtime_manifest_sha256.as_deref(),
        runtime_bundle_sha256: ctx.inputs.runtime_bundle_sha256.as_deref(),
        native_clamp_adapter_enabled: ctx.inputs.native_clamp_adapter_enabled,
        native_clamp_adapter_sha256: ctx.inputs.native_clamp_adapter_sha256.as_deref(),
        retained_cargo_env,
        isolated_temp_parent: &isolated_temp_parent,
        emit_translation_json: true,
        translation_json_schema_version: TRANSLATION_JSON_SCHEMA_VERSION,
        locked_aeneas_version: ctx.cfg.runtime.pinned_aeneas_version.as_deref(),
    };
    Ok(Some(input.compute_key()?))
}

pub(super) fn finalize_verification_scope_key(ctx: &mut VerifyContext<'_>) {
    if !ctx.cache_report.enabled {
        return;
    }
    let scope = VerificationScopeKeyInput {
        extract_cache_key: ctx.cache_report.extract.key_sha256.as_deref(),
        model_cache_key: ctx.cache_report.model.key_sha256.as_deref(),
        mode: ctx.cfg.mode,
        contract_sha256: ctx.inputs.contract_sha256.as_deref(),
        baseline_contract_sha256: ctx.inputs.baseline_contract_sha256.as_deref(),
        specs_sha256: &ctx.inputs.specs_sha256,
        allowed_axioms: ctx.cfg.allowed_axioms.iter().map(String::as_str).collect(),
    };
    ctx.cache_report.verification_scope_sha256 = scope.compute_key();
}

pub(super) fn build_extract_cache_failure_report(
    mut ctx: VerifyContext<'_>,
    crate_name: &str,
    cache_err: CacheIntegrityError,
    required_count: usize,
    needs_coverage: bool,
) -> VerifyReport {
    finalize_verification_scope_key(&mut ctx);
    let needs_lean_kernel = ctx.cfg.mode.is_strict_or_higher();
    let needs_nanoda = ctx.cfg.mode == VerificationMode::Critical;
    let mut stages = StageBreakdown::not_run_all(needs_lean_kernel, needs_nanoda, needs_coverage);
    let msg = cache_err.to_string();
    stages.extract = StageOutcome::failed(Some(1), 1, 0, 1, Some(msg.clone()));
    let diag = simple_diag(
        DiagnosticStage::Extract,
        RootCauseCategory::CacheIntegrityError,
        msg.clone(),
    );
    build_report_from_parts(ReportParts {
        cfg: ctx.cfg,
        crate_name: crate_name.to_string(),
        passed: false,
        inputs: ctx.inputs,
        cache: ctx.cache_report,
        stages,
        theorems: Vec::new(),
        counterexamples: Vec::new(),
        errors: vec![msg.clone()],
        structured_diagnostics: vec![diag],
        extract_exit_code: Some(1),
        lean_exit_code: None,
        diagnostics: msg,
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

pub(super) fn attach_rust_sources_digest(inputs: &mut InputDigests, map: BTreeMap<String, String>) {
    if !map.is_empty() {
        let mut hasher = Sha256::new();
        for (rel, sha) in &map {
            hasher.update(rel.as_bytes());
            hasher.update(b"=");
            hasher.update(sha.as_bytes());
            hasher.update(b"\n");
        }
        inputs.rust_sources_closure_sha256 = Some(format!("{:x}", hasher.finalize()));
    }
    inputs.rust_sources_sha256 = map;
}

pub(super) fn safe_input_digests(
    cfg: &ResolvedVerifyConfig,
    doctor: &DoctorReport,
    runtime: &RuntimeProbeReport,
) -> InputDigests {
    let (prelude_source, prelude_sha) = match &cfg.prelude {
        Some(p) => ("custom_file".to_string(), sha256_file(p).ok()),
        None => {
            let src = match cfg.runtime.profile {
                RuntimeProfile::MinimalPrelude => "builtin_minimal_prelude",
                RuntimeProfile::AeneasCore => "aeneas_core_runtime",
            };
            let sha = sha256_bytes(cfg.runtime.profile.builtin_prelude().as_bytes());
            (src.to_string(), Some(sha))
        }
    };
    InputDigests {
        manifest_sha256: safe_manifest_sha256(&cfg.manifest).unwrap_or_default(),
        prelude_source,
        prelude_sha256: prelude_sha,
        helpers_sha256: BTreeMap::new(),
        specs_sha256: BTreeMap::new(),
        rust_sources_sha256: BTreeMap::new(),
        rust_sources_closure_sha256: None,
        cargo_lock_sha256: None,
        workspace_members_closure: Vec::new(),
        resolved_features: BTreeMap::new(),
        active_cfg: Vec::new(),
        extracted_lean_sha256: None,
        model_lean_sha256: None,
        contract_sha256: cfg.contract.as_ref().map(|c| c.contract_sha256.clone()),
        baseline_contract_sha256: cfg
            .baseline_contract
            .as_ref()
            .map(|b| b.contract_sha256.clone()),
        runtime_profile: cfg.runtime.profile,
        runtime_manifest_sha256: runtime.manifest_sha256.clone(),
        runtime_bundle_sha256: runtime.bundle_sha256.clone(),
        tool_lock_sha256: cfg
            .runtime
            .tool_lock_sha256
            .clone()
            .or_else(|| doctor.tool_lock_sha256.clone()),
        toolchain_digest_sha256: doctor.toolchain_digest_sha256.clone(),
        native_clamp_adapter_enabled: runtime.native_clamp_adapter_enabled,
        native_clamp_adapter_id: runtime.native_clamp_adapter_id.clone(),
        native_clamp_adapter_sha256: runtime.native_clamp_adapter_sha256.clone(),
        translation_json_sha256: None,
        translation_json_schema_version: None,
        aeneas_version: None,
        branch_path_signature_version: None,
        callsite_inventory_sha256: None,
    }
}

pub(super) fn resolve_theorems(cfg: &ResolvedVerifyConfig, spec_texts: &[String]) -> Vec<String> {
    if !cfg.required_theorems.is_empty() {
        return cfg.required_theorems.clone();
    }
    let refs: Vec<&str> = spec_texts.iter().map(String::as_str).collect();
    discover_printed_theorems(&refs)
}

pub(super) fn format_extract_failure(out: &crate::process::CommandOutput) -> String {
    if out.timed_out {
        "cargo-hax extraction timed out".to_string()
    } else {
        format!("cargo-hax extraction failed (exit {})", out.exit_code)
    }
}

pub(super) fn build_baseline_failure_report(
    cfg: &ResolvedVerifyConfig,
    inputs: InputDigests,
    cache: CacheReport,
    doctor: DoctorReport,
    runtime: RuntimeProbeReport,
    audit: BaselineAudit,
    started: Instant,
) -> VerifyReport {
    let errors = audit.violations.clone();
    let structured: Vec<StructuredDiagnostic> = errors
        .iter()
        .map(|e| {
            simple_diag(
                DiagnosticStage::Baseline,
                RootCauseCategory::BaselineViolation,
                e.clone(),
            )
        })
        .collect();
    let diag = errors.join("\n");
    build_early_failure(EarlyFailureInput {
        cfg,
        crate_name: cfg.package.as_deref().unwrap_or("unknown"),
        inputs,
        cache,
        doctor,
        runtime,
        baseline_audit: Some(audit),
        required_count: cfg.required_theorems.len(),
        errors,
        structured,
        diagnostics: diag,
        started,
    })
}

pub(super) fn failed_preflight_report(
    cfg: &ResolvedVerifyConfig,
    inputs: InputDigests,
    cache: CacheReport,
    doctor: DoctorReport,
    runtime: RuntimeProbeReport,
    baseline_audit: Option<BaselineAudit>,
    started: Instant,
) -> VerifyReport {
    let mut errors: Vec<String> = doctor
        .tools
        .iter()
        .filter_map(|t| t.error.clone())
        .collect();
    let mut structured: Vec<StructuredDiagnostic> = doctor
        .tools
        .iter()
        .filter_map(|t| {
            t.error.as_ref().map(|err| StructuredDiagnostic {
                stage: DiagnosticStage::Preflight,
                category: RootCauseCategory::MissingTool,
                message: err.clone(),
                span: None,
                exit_code: None,
                symbol: Some(t.name.clone()),
            })
        })
        .collect();
    for err in &runtime.errors {
        if !errors.contains(err) {
            errors.push(err.clone());
        }
    }
    structured.extend(runtime.diagnostics.clone());
    let diag = runtime.import_probe_diagnostic.clone().unwrap_or_else(|| {
        "preflight tool/runtime check failed; run `gateprobes-rust-lean doctor`".to_string()
    });
    build_early_failure(EarlyFailureInput {
        cfg,
        crate_name: cfg.package.as_deref().unwrap_or("unknown"),
        inputs,
        cache,
        doctor,
        runtime,
        baseline_audit,
        required_count: cfg.required_theorems.len(),
        errors,
        structured,
        diagnostics: diag,
        started,
    })
}

pub(super) struct EarlyFailureInput<'a> {
    pub(super) cfg: &'a ResolvedVerifyConfig,
    pub(super) crate_name: &'a str,
    pub(super) inputs: InputDigests,
    pub(super) cache: CacheReport,
    pub(super) doctor: DoctorReport,
    pub(super) runtime: RuntimeProbeReport,
    pub(super) baseline_audit: Option<BaselineAudit>,
    pub(super) required_count: usize,
    pub(super) errors: Vec<String>,
    pub(super) structured: Vec<StructuredDiagnostic>,
    pub(super) diagnostics: String,
    pub(super) started: Instant,
}

pub(super) fn build_early_failure(input: EarlyFailureInput<'_>) -> VerifyReport {
    let EarlyFailureInput {
        cfg,
        crate_name,
        inputs,
        cache,
        doctor,
        runtime,
        baseline_audit,
        required_count,
        errors,
        structured,
        diagnostics,
        started,
    } = input;
    let needs_lean_kernel = cfg.mode.is_strict_or_higher();
    let needs_nanoda = cfg.mode == VerificationMode::Critical;
    let needs_cov = cfg
        .contract
        .as_ref()
        .map(|c| c.coverage.enabled)
        .unwrap_or(false);
    let stages = StageBreakdown::not_run_all(needs_lean_kernel, needs_nanoda, needs_cov);
    build_report_from_parts(ReportParts {
        cfg,
        crate_name: crate_name.to_string(),
        passed: false,
        inputs,
        cache,
        stages,
        theorems: Vec::new(),
        counterexamples: Vec::new(),
        errors,
        structured_diagnostics: structured,
        extract_exit_code: None,
        lean_exit_code: None,
        diagnostics,
        doctor,
        runtime,
        baseline_audit,
        comparator: None,
        coverage: None,
        native_clamp_audit: None,
        pending_obligations: Vec::new(),
        required_theorems: required_count,
        started,
    })
}

pub(super) struct ReportParts<'a> {
    pub(super) cfg: &'a ResolvedVerifyConfig,
    pub(super) crate_name: String,
    pub(super) passed: bool,
    pub(super) inputs: InputDigests,
    pub(super) cache: CacheReport,
    pub(super) stages: StageBreakdown,
    pub(super) theorems: Vec<TheoremReport>,
    pub(super) counterexamples: Vec<String>,
    pub(super) errors: Vec<String>,
    pub(super) structured_diagnostics: Vec<StructuredDiagnostic>,
    pub(super) extract_exit_code: Option<i32>,
    pub(super) lean_exit_code: Option<i32>,
    pub(super) diagnostics: String,
    pub(super) doctor: DoctorReport,
    pub(super) runtime: RuntimeProbeReport,
    pub(super) baseline_audit: Option<BaselineAudit>,
    pub(super) comparator: Option<ComparatorReport>,
    pub(super) coverage: Option<CoverageReport>,
    pub(super) native_clamp_audit: Option<NativeClampAuditReport>,
    pub(super) pending_obligations: Vec<PendingObligation>,
    pub(super) required_theorems: usize,
    pub(super) started: Instant,
}

pub(super) fn build_report_from_parts(parts: ReportParts<'_>) -> VerifyReport {
    let ReportParts {
        cfg,
        crate_name,
        passed,
        inputs,
        cache,
        stages,
        theorems,
        counterexamples,
        errors,
        structured_diagnostics,
        extract_exit_code,
        lean_exit_code,
        diagnostics,
        doctor,
        runtime,
        baseline_audit,
        comparator,
        coverage,
        native_clamp_audit,
        pending_obligations,
        required_theorems,
        started,
    } = parts;
    let diagnostic_only = cfg.mode == VerificationMode::Lightweight;
    let passed_count = if passed {
        theorems.iter().filter(|t| t.verified).count()
    } else {
        0
    };
    let (verified_theorems, diagnostic_passed_theorems) = if diagnostic_only {
        (0, passed_count)
    } else {
        (passed_count, 0)
    };
    let (mapped_unproved_functions, unmapped_functions, ungrounded_mappings, unextracted_functions) =
        coverage
            .as_ref()
            .map(|c| {
                (
                    c.summary.mapped_theorem_failed_functions,
                    c.summary.unmapped_functions,
                    c.summary.ungrounded_mappings,
                    c.summary.syn_only_unextracted_functions,
                )
            })
            .unwrap_or((0, 0, 0, 0));

    VerifyReport {
        schema: "gateprobes-rust-lean/v1".to_string(),
        mode: cfg.mode,
        runtime_profile: cfg.runtime.profile,
        diagnostic_only,
        passed,
        elapsed_ms: started.elapsed().as_millis() as u64,
        crate_name,
        allowed_kernel_axioms: cfg.allowed_axioms.iter().cloned().collect(),
        inputs,
        cache,
        summary: VerifySummary {
            required_theorems,
            verified_theorems,
            diagnostic_passed_theorems,
            counterexample_count: counterexamples.len(),
            error_count: errors.len(),
            pending_obligation_count: pending_obligations.len(),
            mapped_unproved_functions,
            unmapped_functions,
            ungrounded_mappings,
            unextracted_functions,
        },
        stages,
        theorems,
        counterexamples,
        errors,
        structured_diagnostics,
        extract_exit_code,
        lean_exit_code,
        diagnostics,
        doctor,
        runtime,
        baseline_audit,
        comparator,
        coverage,
        native_clamp_audit,
        callsite_inventory: None,
        callsite_evaluation: None,
        group_diagnostics: None,
        submodule_layout: None,
        receipt: None,
        incremental: None,
        pending_obligations,
    }
}

pub(super) fn simple_diag(
    stage: DiagnosticStage,
    category: RootCauseCategory,
    message: String,
) -> StructuredDiagnostic {
    StructuredDiagnostic {
        stage,
        category,
        message,
        span: None,
        exit_code: None,
        symbol: None,
    }
}

pub(super) fn sha256_file(path: &Path) -> Result<String> {
    let bytes =
        fs::read(path).with_context(|| format!("failed to read {} for hashing", path.display()))?;
    Ok(sha256_bytes(&bytes))
}
