use super::*;

pub(super) struct StrictExtractFailure<'a> {
    pub(super) contract: &'a ResolvedContract,
    pub(super) crate_name: &'a str,
    pub(super) crate_dir: &'a Path,
    pub(super) extract_code: Option<i32>,
    pub(super) extract_output: crate::process::CommandOutput,
    pub(super) assembly_error: Option<String>,
    pub(super) external_diags: Vec<StructuredDiagnostic>,
    pub(super) native_clamp_audit: Option<NativeClampAuditReport>,
}

pub(super) fn build_strict_extract_or_assemble_failure(
    ctx: VerifyContext<'_>,
    failure: StrictExtractFailure<'_>,
) -> VerifyReport {
    let StrictExtractFailure {
        contract,
        crate_name,
        crate_dir,
        extract_code,
        extract_output,
        assembly_error,
        external_diags,
        native_clamp_audit,
    } = failure;
    let needs_lean_kernel = ctx.cfg.mode.is_strict_or_higher();
    let needs_nanoda = ctx.cfg.mode == VerificationMode::Critical;
    let mut stages =
        StageBreakdown::not_run_all(needs_lean_kernel, needs_nanoda, contract.coverage.enabled);
    let (errors, structured_diagnostics) = if let Some(asm_err) = assembly_error {
        stages.extract = StageOutcome::passed(extract_code, 1, None);
        stages.assemble = StageOutcome::failed(None, 1, 0, 1, Some(asm_err.clone()));
        let diags = if external_diags.is_empty() {
            vec![simple_diag(
                DiagnosticStage::Assemble,
                RootCauseCategory::AssemblyError,
                asm_err.clone(),
            )]
        } else {
            external_diags
        };
        (vec![asm_err], diags)
    } else {
        let msg = format_extract_failure(&extract_output);
        stages.extract = StageOutcome::failed(extract_code, 1, 0, 1, Some(msg.clone()));
        let diags = classify_extract_diagnostics(&extract_output, Some(crate_dir));
        (vec![msg], diags)
    };

    build_report_from_parts(ReportParts {
        cfg: ctx.cfg,
        crate_name: crate_name.to_string(),
        passed: false,
        inputs: ctx.inputs,
        cache: ctx.cache_report,
        stages,
        theorems: Vec::new(),
        counterexamples: Vec::new(),
        errors,
        structured_diagnostics,
        extract_exit_code: extract_code,
        lean_exit_code: None,
        diagnostics: tail_chars(&extract_output.combined(), DIAGNOSTICS_TAIL_BYTES),
        doctor: ctx.doctor,
        runtime: ctx.runtime_inspection.report,
        baseline_audit: ctx.baseline_audit,
        comparator: None,
        coverage: None,
        native_clamp_audit,
        pending_obligations: Vec::new(),
        required_theorems: contract.theorems.len(),
        started: ctx.started,
    })
}

pub(super) struct StrictReportInputs {
    pub(super) crate_name: String,
    pub(super) extract_code: Option<i32>,
    pub(super) cmp: ComparatorOutcome,
    pub(super) coverage: Option<CoverageReport>,
    pub(super) callsite_out: Option<CallsitePhaseOutput>,
    pub(super) native_clamp_audit: Option<NativeClampAuditReport>,
    pub(super) prepared_inc: Option<PreparedIncrementalRun>,
    pub(super) extract_started_sys: std::time::SystemTime,
    pub(super) extract_elapsed_ms: u64,
}

pub(super) fn assemble_strict_report(
    ctx: VerifyContext<'_>,
    contract: &ResolvedContract,
    inputs: StrictReportInputs,
) -> VerifyReport {
    let StrictReportInputs {
        crate_name,
        extract_code,
        cmp,
        coverage,
        callsite_out,
        native_clamp_audit,
        prepared_inc,
        extract_started_sys,
        extract_elapsed_ms,
    } = inputs;
    let mut errors = cmp.report.errors.clone();
    let mut pending = Vec::new();
    let mut structured = cmp.static_diagnostics.clone();
    collect_strict_comparator_and_coverage_diags(
        &cmp,
        coverage.as_ref(),
        &mut errors,
        &mut pending,
        &mut structured,
    );
    let (callsite_inventory, callsite_evaluation, callsite_ok) =
        merge_callsite_phase_outcome(callsite_out, &mut errors, &mut structured);

    let stages = build_strict_stages(
        ctx.cfg.mode,
        contract,
        extract_code,
        &cmp.report,
        &cmp.static_diagnostics,
        coverage.as_ref(),
    );
    let coverage_ok = coverage.as_ref().map(|c| c.passed).unwrap_or(true);
    let passed = cmp.cache_integrity_error.is_none()
        && errors.is_empty()
        && coverage_ok
        && callsite_ok
        && !cmp.theorems.is_empty();
    let group_diagnostics = build_strict_group_diagnostics(
        ctx.cfg.mode,
        contract,
        &cmp,
        callsite_inventory.as_ref(),
        callsite_evaluation.as_ref(),
        passed,
    );
    let receipt =
        build_verification_receipt(ctx.cfg.mode, ctx.cfg.runtime.profile, passed, &ctx.inputs);
    let total_elapsed_ms = ctx.started.elapsed().as_millis() as u64;
    let incremental = prepared_inc.as_ref().map(|prepared| {
        finalize_incremental_report(&FinalizeIncrementalInput {
            prepared,
            crate_name: &crate_name,
            cfg: ctx.cfg,
            contract,
            inputs: &ctx.inputs,
            cache_report: &ctx.cache_report,
            cmp: &cmp,
            passed,
            extract_started_sys,
            extract_elapsed_ms,
            total_elapsed_ms,
        })
    });
    let submodule_layout = cmp.submodule_layout;
    let diag_text = tail_chars(&cmp.command_output.combined(), DIAGNOSTICS_TAIL_BYTES);
    let lean_code = cmp.report.exit_code;

    let mut report = build_report_from_parts(ReportParts {
        cfg: ctx.cfg,
        crate_name,
        passed,
        inputs: ctx.inputs,
        cache: ctx.cache_report,
        stages,
        theorems: cmp.theorems,
        counterexamples: cmp.counterexamples,
        errors,
        structured_diagnostics: structured,
        extract_exit_code: extract_code,
        lean_exit_code: lean_code,
        diagnostics: diag_text,
        doctor: ctx.doctor,
        runtime: ctx.runtime_inspection.report,
        baseline_audit: ctx.baseline_audit,
        comparator: Some(cmp.report),
        coverage,
        native_clamp_audit,
        pending_obligations: pending,
        required_theorems: contract.theorems.len(),
        started: ctx.started,
    });
    report.callsite_inventory = callsite_inventory;
    report.callsite_evaluation = callsite_evaluation;
    report.group_diagnostics = Some(group_diagnostics);
    report.submodule_layout = submodule_layout;
    report.receipt = Some(receipt);
    report.incremental = incremental;
    report
}

fn collect_strict_comparator_and_coverage_diags(
    cmp: &ComparatorOutcome,
    coverage: Option<&CoverageReport>,
    errors: &mut Vec<String>,
    pending: &mut Vec<PendingObligation>,
    structured: &mut Vec<StructuredDiagnostic>,
) {
    if let Some(ref cache_err) = cmp.cache_integrity_error {
        structured.push(simple_diag(
            DiagnosticStage::Lean,
            RootCauseCategory::CacheIntegrityError,
            cache_err.to_string(),
        ));
    } else if structured.is_empty() && !cmp.report.solution_okay {
        structured.extend(classify_lean_diagnostics(
            &cmp.command_output.combined(),
            cmp.report.exit_code,
            DiagnosticStage::Lean,
        ));
    }
    if let Some(cov) = coverage {
        errors.extend(cov.errors.clone());
        pending.extend(cov.pending_obligations.clone());
        structured.extend(collect_coverage_diagnostics(cov));
    }
}

fn merge_callsite_phase_outcome(
    callsite_out: Option<CallsitePhaseOutput>,
    errors: &mut Vec<String>,
    structured: &mut Vec<StructuredDiagnostic>,
) -> (
    Option<crate::callsite::CallsiteInventory>,
    Option<crate::callsite::CallsiteEvaluationReport>,
    bool,
) {
    let Some(cs) = callsite_out else {
        return (None, None, true);
    };
    let ok = cs.errors.is_empty() && cs.evaluation.as_ref().is_none_or(|e| e.passed);
    errors.extend(cs.errors);
    structured.extend(cs.diagnostics);
    (cs.inventory, cs.evaluation, ok)
}

pub(super) fn build_strict_stages(
    mode: VerificationMode,
    contract: &ResolvedContract,
    extract_code: Option<i32>,
    cmp: &ComparatorReport,
    static_diags: &[StructuredDiagnostic],
    coverage: Option<&CoverageReport>,
) -> StageBreakdown {
    let thm_count = contract.theorems.len();
    let static_rejected = !static_diags.is_empty();
    let assemble = if static_rejected {
        StageOutcome::failed(None, 1, 0, 1, Some(static_rejection_detail(static_diags)))
    } else {
        StageOutcome::passed(None, 1, None)
    };
    let lean = build_strict_lean_stage(static_rejected, cmp, thm_count);
    let lean_kernel = build_lean_kernel_stage(cmp, thm_count);
    let nanoda_kernel = build_nanoda_kernel_stage(mode, cmp, thm_count);
    let unmapped = build_coverage_stage(contract.coverage.enabled, coverage);

    StageBreakdown {
        extract: StageOutcome::passed(extract_code, 1, None),
        assemble,
        lean,
        lean_kernel,
        nanoda_kernel,
        unmapped,
    }
}

pub(super) fn static_rejection_detail(static_diags: &[StructuredDiagnostic]) -> String {
    let has_model = static_diags
        .iter()
        .any(|d| d.stage == DiagnosticStage::Assemble);
    let has_solution = static_diags
        .iter()
        .any(|d| d.stage == DiagnosticStage::Lean);
    match (has_model, has_solution) {
        (true, true) => {
            "static policy rejected forbidden construct(s) in Model.lean and Solution.lean before Lean compilation".to_string()
        }
        (true, false) => {
            "static policy rejected forbidden construct(s) in Model.lean before Lean compilation".to_string()
        }
        (false, true) => {
            "static policy rejected forbidden construct(s) in Solution.lean before Lean compilation".to_string()
        }
        (false, false) => "static policy rejected candidate before Lean compilation".to_string(),
    }
}

pub(super) fn build_strict_lean_stage(
    static_rejected: bool,
    cmp: &ComparatorReport,
    thm_count: usize,
) -> StageOutcome {
    if static_rejected {
        return StageOutcome::not_run_with_detail(
            "Lean compiler not run: static policy rejected forbidden construct before compilation",
        );
    }
    if !cmp.lean_build_passed {
        return StageOutcome::failed(
            cmp.exit_code,
            thm_count.max(1),
            0,
            thm_count.max(1),
            Some("Lean compilation/export failed".to_string()),
        );
    }
    if !cmp.lean_kernel_ran && !cmp.nanoda_kernel_ran && !cmp.solution_okay {
        return StageOutcome::failed(
            cmp.exit_code,
            thm_count.max(1),
            0,
            thm_count.max(1),
            Some("comparator pre-kernel check rejected candidate before kernels ran".to_string()),
        );
    }
    StageOutcome::passed(Some(0), thm_count, None)
}

pub(super) fn build_lean_kernel_stage(cmp: &ComparatorReport, thm_count: usize) -> StageOutcome {
    if cmp.lean_kernel_accepted {
        StageOutcome::passed(Some(0), thm_count, None)
    } else if cmp.lean_kernel_ran {
        StageOutcome::failed(
            cmp.exit_code,
            thm_count.max(1),
            0,
            thm_count.max(1),
            Some("Lean default kernel did not accept candidate solution".to_string()),
        )
    } else {
        StageOutcome::not_run()
    }
}

pub(super) fn build_nanoda_kernel_stage(
    mode: VerificationMode,
    cmp: &ComparatorReport,
    thm_count: usize,
) -> StageOutcome {
    if mode != VerificationMode::Critical {
        return StageOutcome::not_applicable(
            "nanoda external kernel applies only to critical mode",
        );
    }
    if cmp.nanoda_kernel_accepted == Some(true) {
        StageOutcome::passed(Some(0), thm_count, None)
    } else if cmp.nanoda_kernel_ran {
        StageOutcome::failed(
            cmp.exit_code,
            thm_count.max(1),
            0,
            thm_count.max(1),
            Some("external kernel nanoda_bin did not accept candidate solution".to_string()),
        )
    } else {
        StageOutcome::not_run()
    }
}

pub(super) fn build_coverage_stage(
    enabled: bool,
    coverage: Option<&CoverageReport>,
) -> StageOutcome {
    if !enabled {
        return StageOutcome::not_applicable("obligation coverage disabled in contract");
    }
    let Some(cov) = coverage else {
        return StageOutcome::not_run();
    };
    let s = &cov.summary;
    let mapping_gaps = s.unmapped_functions
        + s.ungrounded_mappings
        + s.syn_only_unextracted_functions
        + s.stale_obligations
        + s.invalid_waivers;
    let detail = Some(format!(
        "unmapped={}, ungrounded={}, unextracted={}, stale={}, invalid_waivers={}, mapped_unproved={}",
        s.unmapped_functions,
        s.ungrounded_mappings,
        s.syn_only_unextracted_functions,
        s.stale_obligations,
        s.invalid_waivers,
        s.mapped_theorem_failed_functions
    ));
    if mapping_gaps == 0 && cov.errors.is_empty() {
        StageOutcome::passed(None, cov.functions.len(), detail)
    } else {
        let failed = mapping_gaps.max(cov.errors.len());
        let ok_cnt = s.contract_covered_theorems_verified_functions
            + s.waived_functions
            + s.mapped_theorem_failed_functions;
        StageOutcome::failed(None, ok_cnt + failed, ok_cnt, failed, detail)
    }
}

pub(super) fn collect_coverage_diagnostics(cov: &CoverageReport) -> Vec<StructuredDiagnostic> {
    let mut diags: Vec<StructuredDiagnostic> = cov
        .functions
        .iter()
        .filter_map(coverage_record_diagnostic)
        .collect();
    for p in &cov.pending_obligations {
        if p.source == "contract_only" {
            diags.push(StructuredDiagnostic {
                stage: DiagnosticStage::Coverage,
                category: RootCauseCategory::StaleObligation,
                message: p.reason.clone(),
                span: None,
                exit_code: None,
                symbol: Some(p.function.clone()),
            });
        }
    }
    diags
}

fn coverage_record_diagnostic(
    rec: &crate::coverage::FunctionCoverageRecord,
) -> Option<StructuredDiagnostic> {
    let category = match rec.registration_status.as_str() {
        "unmapped" => RootCauseCategory::UnmappedFunction,
        "mapped_ungrounded" => RootCauseCategory::UngroundedMapping,
        "syn_only_unextracted" => RootCauseCategory::UnextractedFunction,
        "waiver_rejected" => RootCauseCategory::InvalidWaiver,
        _ => return None,
    };
    let span = rec.file.as_ref().map(|f| SourceSpan {
        file: f.clone(),
        line: rec.line,
        col: rec.col,
        end_line: None,
        end_col: None,
    });
    Some(StructuredDiagnostic {
        stage: DiagnosticStage::Coverage,
        category,
        message: format!(
            "function `{}` coverage status `{}` (grounding `{}`)",
            rec.function, rec.registration_status, rec.mapping_grounding
        ),
        span,
        exit_code: None,
        symbol: Some(rec.function.clone()),
    })
}

pub(super) fn check_starter_forbidden(spec_texts: &[String]) -> Option<String> {
    let refs: Vec<&str> = spec_texts.iter().map(String::as_str).collect();
    let discovered = discover_printed_theorems(&refs);
    if discovered.iter().any(|t| t == STARTER_THEOREM_NAME)
        || spec_texts
            .iter()
            .any(|s| s.contains(&format!("theorem {STARTER_THEOREM_NAME}")))
    {
        return Some(format!(
            "`{STARTER_THEOREM_NAME}` is forbidden in strict/critical verification mode"
        ));
    }
    None
}

pub(super) struct CoveragePhaseInput<'a> {
    pub(super) isolated_crate_dir: &'a Path,
    pub(super) crate_ns: &'a str,
    pub(super) crate_rel_dir: &'a str,
    pub(super) cfg_filter: &'a ActiveCfgFilter,
    pub(super) contract: &'a ResolvedContract,
    pub(super) baseline_contract: Option<&'a ResolvedContract>,
    pub(super) extracted_decls: &'a [ExtractedLeanDecl],
    pub(super) proved_theorems: &'a std::collections::BTreeSet<String>,
    pub(super) elaborated_type_constants: &'a BTreeMap<String, std::collections::BTreeSet<String>>,
}

pub(super) fn run_coverage_phase(input: &CoveragePhaseInput<'_>) -> Option<CoverageReport> {
    let &CoveragePhaseInput {
        isolated_crate_dir,
        crate_ns,
        crate_rel_dir,
        cfg_filter,
        contract,
        baseline_contract,
        extracted_decls,
        proved_theorems,
        elaborated_type_constants,
    } = input;
    if !contract.coverage.enabled {
        return None;
    }
    let syn_scan = match scan_rust_crate_full_with_cfg(
        isolated_crate_dir,
        crate_ns,
        &contract.coverage,
        cfg_filter,
    ) {
        Ok(scan) => scan,
        Err(err) => {
            return Some(failed_coverage_report(format!("syn scan failed: {err}")));
        }
    };
    let llbc = match parse_charon_llbc_with_workspace_context(
        isolated_crate_dir,
        crate_ns,
        crate_rel_dir,
        &syn_scan.all_fns,
        &syn_scan.derive_sites,
    ) {
        Ok(res) => res,
        Err(err) => {
            return Some(failed_coverage_report(format!(
                "Charon LLBC verification failed: {err}"
            )));
        }
    };
    let lean_const_by_function =
        match build_lean_const_map(&llbc.functions, &syn_scan.all_fns, extracted_decls) {
            Ok(map) => map,
            Err(err) => {
                return Some(failed_coverage_report(format!(
                    "Lean constant alignment failed: {err}"
                )));
            }
        };
    Some(evaluate_obligation_coverage(&CoverageEvalInput {
        contract,
        baseline_contract,
        syn_fns: &syn_scan.filtered_fns,
        llbc_fns: &llbc.functions,
        llbc_path: Some(&llbc.llbc_path),
        skipped_derived_helper_impls: &llbc.skipped_derived_helper_impls,
        lean_const_by_function: &lean_const_by_function,
        proved_theorems,
        elaborated_type_constants,
    }))
}

pub(super) fn failed_coverage_report(error: String) -> CoverageReport {
    CoverageReport {
        enabled: true,
        passed: false,
        scope_note: "Obligation coverage tracks contract registration & theorem-dependency grounding; Lean/nanoda kernels verify declared theorem statements, not unstated business requirements.".to_string(),
        llbc_path: None,
        summary: Default::default(),
        functions: Vec::new(),
        skipped_derived_helper_impls: Vec::new(),
        pending_obligations: Vec::new(),
        errors: vec![error],
    }
}
