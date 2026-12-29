use super::*;
use crate::callsite::{
    build_callsite_inventory, build_group_diagnostics, compute_report_digest,
    evaluate_callsite_obligations, locate_llbc_file, walk_llbc_callsites, CallsiteEvalInput,
    CallsiteEvaluationReport, CallsiteInventory, CallsiteInventoryInput, CallsiteViolationKind,
    GroupDiagnosticsInput, GroupDiagnosticsReport, TranslationJson, VerificationReceipt,
    BRANCH_PATH_SIGNATURE_VERSION, TRANSLATION_JSON_SCHEMA_VERSION, VERIFICATION_RECEIPT_SCHEMA,
};

#[cfg(test)]
pub(super) struct CallsitePhaseInput<'a> {
    pub(super) isolated_crate_dir: &'a Path,
    pub(super) crate_ns: &'a str,
    pub(super) crate_rel_dir: &'a str,
    pub(super) contract: &'a ResolvedContract,
    pub(super) translation_json: Option<&'a TranslationJson>,
    pub(super) extracted_decls: &'a [ExtractedLeanDecl],
    pub(super) proved_theorems: &'a std::collections::BTreeSet<String>,
    pub(super) runtime_profile: RuntimeProfile,
}

pub(super) struct CallsiteInventoryPhaseOutput {
    pub(super) enabled: bool,
    pub(super) inventory: Option<CallsiteInventory>,
    pub(super) llbc_path: Option<PathBuf>,
    pub(super) errors: Vec<String>,
    pub(super) diagnostics: Vec<StructuredDiagnostic>,
}

pub(super) struct CallsitePhaseOutput {
    pub(super) inventory: Option<CallsiteInventory>,
    pub(super) evaluation: Option<CallsiteEvaluationReport>,
    pub(super) errors: Vec<String>,
    pub(super) diagnostics: Vec<StructuredDiagnostic>,
}

/// Regenerate the full candidate callsite inventory & dependency graph from Charon LLBC +
/// Aeneas `translation.json` + extracted Lean declarations BEFORE submodule compilation.
pub(super) fn build_callsite_inventory_phase(
    isolated_crate_dir: &Path,
    crate_ns: &str,
    crate_rel_dir: &str,
    contract: &ResolvedContract,
    translation_json: Option<&TranslationJson>,
    extracted_decls: &[ExtractedLeanDecl],
) -> CallsiteInventoryPhaseOutput {
    let enabled = contract.callsite_policy.enabled || !contract.callsites.is_empty();
    let llbc_path = locate_llbc_file(isolated_crate_dir, crate_ns).ok();
    if !enabled {
        return CallsiteInventoryPhaseOutput {
            enabled: false,
            inventory: None,
            llbc_path,
            errors: Vec::new(),
            diagnostics: Vec::new(),
        };
    }

    let Some(tj) = translation_json else {
        let msg =
            "callsite verification enabled, but validated translation.json is missing".to_string();
        return failed_inventory_phase(llbc_path, RootCauseCategory::TranslationJsonError, msg);
    };
    let Some(ref llbc_file) = llbc_path else {
        let msg = format!(
            "callsite LLBC discovery failed for `{crate_ns}` in {}",
            isolated_crate_dir.display()
        );
        return failed_inventory_phase(None, RootCauseCategory::CharonExtractError, msg);
    };
    let llbc_walk = match walk_llbc_callsites(
        llbc_file,
        crate_ns,
        crate_rel_dir,
        &contract.callsite_policy.allowlisted_primitives,
    ) {
        Ok(w) => w,
        Err(err) => {
            let msg = format!("callsite LLBC walk failed: {err}");
            return failed_inventory_phase(llbc_path, RootCauseCategory::CharonExtractError, msg);
        }
    };

    let helper_mods: Vec<String> = contract
        .helpers
        .iter()
        .map(|h| h.rel_path.clone())
        .collect();
    let model_deps = vec!["Model".to_string()];
    let inventory = build_callsite_inventory(&CallsiteInventoryInput {
        llbc_walk: &llbc_walk,
        translation: tj,
        extracted_decls,
        entries: &contract.callsite_policy.entries,
        function_theorems: &contract.obligations,
        helper_modules: &helper_mods,
        model_deps: &model_deps,
    });
    CallsiteInventoryPhaseOutput {
        enabled: true,
        inventory: Some(inventory),
        llbc_path,
        errors: Vec::new(),
        diagnostics: Vec::new(),
    }
}

pub(super) fn evaluate_callsite_phase(
    inv_out: CallsiteInventoryPhaseOutput,
    contract: &ResolvedContract,
    proved_theorems: &std::collections::BTreeSet<String>,
    runtime_profile: RuntimeProfile,
) -> CallsitePhaseOutput {
    if !inv_out.enabled {
        return CallsitePhaseOutput {
            inventory: None,
            evaluation: None,
            errors: Vec::new(),
            diagnostics: Vec::new(),
        };
    }
    let Some(inventory) = inv_out.inventory else {
        return CallsitePhaseOutput {
            inventory: None,
            evaluation: None,
            errors: inv_out.errors,
            diagnostics: inv_out.diagnostics,
        };
    };
    let evaluation = evaluate_callsite_obligations(&CallsiteEvalInput {
        inventory: &inventory,
        specs: &contract.callsites,
        proved_theorems,
        runtime_profile,
    });
    let (errors, diagnostics) = collect_callsite_eval_errors(&evaluation);
    CallsitePhaseOutput {
        inventory: Some(inventory),
        evaluation: Some(evaluation),
        errors,
        diagnostics,
    }
}

#[cfg(test)]
pub(super) fn run_callsite_phase(input: &CallsitePhaseInput<'_>) -> CallsitePhaseOutput {
    let inv_out = build_callsite_inventory_phase(
        input.isolated_crate_dir,
        input.crate_ns,
        input.crate_rel_dir,
        input.contract,
        input.translation_json,
        input.extracted_decls,
    );
    evaluate_callsite_phase(
        inv_out,
        input.contract,
        input.proved_theorems,
        input.runtime_profile,
    )
}

fn failed_inventory_phase(
    llbc_path: Option<PathBuf>,
    category: RootCauseCategory,
    msg: String,
) -> CallsiteInventoryPhaseOutput {
    let diag = simple_diag(DiagnosticStage::Callsite, category, msg.clone());
    CallsiteInventoryPhaseOutput {
        enabled: true,
        inventory: None,
        llbc_path,
        errors: vec![msg],
        diagnostics: vec![diag],
    }
}

fn collect_callsite_eval_errors(
    eval: &CallsiteEvaluationReport,
) -> (Vec<String>, Vec<StructuredDiagnostic>) {
    let mut errors = Vec::new();
    let mut diags = Vec::new();
    for v in &eval.violations {
        errors.push(v.message.clone());
        let category = match v.kind {
            CallsiteViolationKind::UnregisteredCallsite => RootCauseCategory::UnregisteredCallsite,
            CallsiteViolationKind::DeletedOrMissingCallsite
            | CallsiteViolationKind::DuplicateOrAliasedObligation
            | CallsiteViolationKind::MappingLoss => RootCauseCategory::MissingCallsite,
            CallsiteViolationKind::ArgRoleViolation => RootCauseCategory::ArgRoleMismatch,
            CallsiteViolationKind::UnsupportedCall => RootCauseCategory::UnsupportedCallConstruct,
            CallsiteViolationKind::PanicInsteadOfNormalReject => {
                RootCauseCategory::PanicInsteadOfReject
            }
            CallsiteViolationKind::TheoremNotVerified => RootCauseCategory::KernelRejected,
        };
        diags.push(StructuredDiagnostic {
            stage: DiagnosticStage::Callsite,
            category,
            message: v.message.clone(),
            span: v.span.clone(),
            exit_code: None,
            symbol: v.obligation_id.clone().or_else(|| Some(v.caller.clone())),
        });
    }
    (errors, diags)
}

pub(super) fn attach_translation_digests(
    inputs: &mut InputDigests,
    tj: Option<&TranslationJson>,
    callsite_inv: Option<&CallsiteInventory>,
) {
    if let Some(t) = tj {
        inputs.translation_json_sha256 = Some(t.sha256.clone());
        inputs.translation_json_schema_version = Some(TRANSLATION_JSON_SCHEMA_VERSION.to_string());
        inputs.aeneas_version = Some(t.aeneas_version.clone());
    }
    if let Some(inv) = callsite_inv {
        inputs.branch_path_signature_version = Some(BRANCH_PATH_SIGNATURE_VERSION.to_string());
        inputs.callsite_inventory_sha256 = Some(inv.inventory_sha256.clone());
    }
}

pub(super) fn build_strict_group_diagnostics(
    mode: VerificationMode,
    contract: &ResolvedContract,
    cmp: &ComparatorOutcome,
    callsite_inv: Option<&CallsiteInventory>,
    callsite_eval: Option<&CallsiteEvaluationReport>,
    whole_group_passed: bool,
) -> GroupDiagnosticsReport {
    let req_theorems: Vec<String> = contract.theorems.iter().map(|t| t.name.clone()).collect();
    build_group_diagnostics(&GroupDiagnosticsInput {
        mode,
        required_theorems: &req_theorems,
        proved_theorems: &cmp.proved_theorems,
        comparator: Some(&cmp.report),
        solution_compile_output: &cmp.solution_compile_output,
        solution_sources: &cmp.solution_sources,
        dep_graph: callsite_inv.map(|i| &i.dependency_graph),
        callsite_specs: &contract.callsites,
        callsite_eval,
        whole_group_passed,
    })
}

pub(super) fn build_verification_receipt(
    mode: VerificationMode,
    runtime_profile: RuntimeProfile,
    passed: bool,
    inputs: &InputDigests,
) -> VerificationReceipt {
    let mut receipt = VerificationReceipt {
        schema: VERIFICATION_RECEIPT_SCHEMA.to_string(),
        mode,
        runtime_profile,
        passed,
        candidate_sources_sha256: inputs.rust_sources_closure_sha256.clone(),
        candidate_contract_sha256: inputs.contract_sha256.clone(),
        baseline_contract_sha256: inputs.baseline_contract_sha256.clone(),
        model_lean_sha256: inputs.model_lean_sha256.clone(),
        translation_json_sha256: inputs.translation_json_sha256.clone(),
        translation_json_schema_version: inputs.translation_json_schema_version.clone(),
        aeneas_version: inputs.aeneas_version.clone(),
        branch_path_signature_version: inputs.branch_path_signature_version.clone(),
        callsite_inventory_sha256: inputs.callsite_inventory_sha256.clone(),
        toolchain_digest_sha256: inputs.toolchain_digest_sha256.clone(),
        runtime_bundle_sha256: inputs.runtime_bundle_sha256.clone(),
        report_digest_sha256: String::new(),
    };
    receipt.report_digest_sha256 = compute_report_digest(&receipt);
    receipt
}

use crate::callsite::{plan_lean_submodule_layout, render_submodule_files, LeanSubmoduleLayout};
use crate::comparator::IncrementalComparatorContext;
use crate::extract::assemble_model_lean_with_adapter;
use crate::incremental::{
    build_dependency_graph_from_callsite, build_reuse_key_input, compute_group_snapshot_key,
    mint_candidate_receipt, resolve_version_bindings, split_charon_aeneas_timings,
    CacheTemperature, CandidateReceiptInput, DependencyGraph, FallbackEvent, FallbackReason,
    GraphBuildInput, GroupSnapshotKeyInput, IncrementalArtifactStore, IncrementalExecutionMode,
    IncrementalMetrics, IncrementalMetricsInput, IncrementalReport, IncrementalReuseKeyInput,
    ResourceSnapshot, ReuseKeyBuildInput, VersionBindings, INCREMENTAL_REPORT_SCHEMA,
};
use std::collections::BTreeSet;
use std::time::SystemTime;

pub(super) struct PreparedIncrementalRun {
    pub(super) requested_mode: IncrementalExecutionMode,
    pub(super) group_snapshot_key: String,
    pub(super) store: Option<IncrementalArtifactStore>,
    pub(super) baseline_graph: Option<DependencyGraph>,
    pub(super) candidate_graph: DependencyGraph,
    pub(super) reuse_key_input: IncrementalReuseKeyInput,
    pub(super) versions: VersionBindings,
    pub(super) pre_fallbacks: Vec<FallbackEvent>,
    pub(super) llbc_path: Option<PathBuf>,
}

impl PreparedIncrementalRun {
    pub(super) fn as_comparator_context(&self) -> IncrementalComparatorContext<'_> {
        IncrementalComparatorContext {
            requested_mode: self.requested_mode,
            reuse_key_input: &self.reuse_key_input,
            baseline_graph: self.baseline_graph.as_ref(),
            candidate_graph: &self.candidate_graph,
            store: self.store.as_ref(),
        }
    }
}

pub(super) struct PrepareIncrementalInput<'a> {
    pub(super) cfg: &'a ResolvedVerifyConfig,
    pub(super) contract: &'a ResolvedContract,
    pub(super) crate_name: &'a str,
    pub(super) crate_ns: &'a str,
    pub(super) inputs: &'a InputDigests,
    pub(super) cache_root: Option<&'a Path>,
    pub(super) extract_cache_key: Option<&'a str>,
    pub(super) prelude_text: &'a str,
    pub(super) extracted_body: &'a str,
    pub(super) external_imports: &'a [String],
    pub(super) compat_adapter_lean: Option<&'a str>,
    pub(super) spec_texts: &'a [String],
    pub(super) inventory: Option<&'a crate::callsite::CallsiteInventory>,
    pub(super) llbc_path: Option<PathBuf>,
}

pub(super) fn prepare_incremental_run(
    input: &PrepareIncrementalInput<'_>,
) -> PreparedIncrementalRun {
    let requested_mode = if input.cfg.incremental {
        IncrementalExecutionMode::Incremental
    } else {
        IncrementalExecutionMode::FullGroup
    };
    let versions = resolve_version_bindings(input.contract, input.inputs);
    let group_snapshot_key = compute_group_snapshot_key(&GroupSnapshotKeyInput {
        crate_name: input.crate_name,
        mode: input.cfg.mode,
        runtime_profile: input.cfg.runtime.profile,
        entries: &input.contract.callsite_policy.entries,
        baseline_contract_sha256: input.inputs.baseline_contract_sha256.as_deref(),
        contract_sha256: &input.contract.contract_sha256,
        versions: &versions,
    });
    let store = input.cache_root.map(IncrementalArtifactStore::new);
    let (baseline_graph, pre_fallbacks) =
        load_baseline_graph_opt(store.as_ref(), &group_snapshot_key);

    let (layout_opt, sol_sources) =
        preview_submodule_layout(input.contract, input.spec_texts, input.cfg.runtime.profile);
    let helper_texts: Vec<&str> = input
        .contract
        .helpers
        .iter()
        .map(|h| h.content.as_str())
        .collect();
    let model_lean = assemble_model_lean_with_adapter(
        input.prelude_text,
        input.crate_ns,
        input.extracted_body,
        input.external_imports,
        input.cfg.runtime.profile,
        &helper_texts,
        input.compat_adapter_lean,
    );
    let model_lean_sha256 = sha256_bytes(model_lean.as_bytes());
    let mut inputs_with_model = input.inputs.clone();
    inputs_with_model.model_lean_sha256 = Some(model_lean_sha256.clone());

    let candidate_graph = build_dependency_graph_from_callsite(&GraphBuildInput {
        crate_name: input.crate_name,
        contract: input.contract,
        inputs: &inputs_with_model,
        inventory: input.inventory,
        layout: layout_opt.as_ref(),
        solution_sources: &sol_sources,
        versions: versions.clone(),
    });
    let reuse_key_input = build_reuse_key_input(&ReuseKeyBuildInput {
        mode: input.cfg.mode,
        runtime_profile: input.cfg.runtime.profile,
        contract: input.contract,
        inputs: &inputs_with_model,
        extract_cache_key: input.extract_cache_key,
        model_cache_key: None,
        model_lean_sha256: &model_lean_sha256,
        allowed_axioms: &input.cfg.allowed_axioms,
    });

    PreparedIncrementalRun {
        requested_mode,
        group_snapshot_key,
        store,
        baseline_graph,
        candidate_graph,
        reuse_key_input,
        versions,
        pre_fallbacks,
        llbc_path: input.llbc_path.clone(),
    }
}

fn load_baseline_graph_opt(
    store: Option<&IncrementalArtifactStore>,
    group_key: &str,
) -> (Option<DependencyGraph>, Vec<FallbackEvent>) {
    let Some(store) = store else {
        return (None, Vec::new());
    };
    match store.load_baseline_graph(group_key) {
        Ok(graph) => (graph, Vec::new()),
        Err(ev) => (None, vec![ev]),
    }
}

fn preview_submodule_layout(
    contract: &ResolvedContract,
    spec_texts: &[String],
    profile: RuntimeProfile,
) -> (Option<LeanSubmoduleLayout>, Vec<(String, String)>) {
    let use_submodules =
        !contract.spec_modules.is_empty() || contract.callsite_policy.submodule_layout;
    if !use_submodules {
        return (None, Vec::new());
    }
    let stems: Vec<String> = contract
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
    let Ok(layout) =
        plan_lean_submodule_layout(&contract.spec_modules, &stems, &contract.callsites, None)
    else {
        return (None, Vec::new());
    };
    let Ok(bodies) = collect_preview_bodies(contract, spec_texts, &layout) else {
        return (Some(layout), Vec::new());
    };
    match render_submodule_files(layout.clone(), &bodies, profile) {
        Ok(rendered) => (Some(rendered.layout), rendered.submodule_files),
        Err(_) => (Some(layout), Vec::new()),
    }
}

fn collect_preview_bodies(
    contract: &ResolvedContract,
    spec_texts: &[String],
    layout: &LeanSubmoduleLayout,
) -> Result<Vec<String>> {
    if contract.spec_modules.is_empty() {
        return Ok(spec_texts.to_vec());
    }
    let by_name: BTreeMap<String, &str> = contract
        .spec_modules
        .iter()
        .zip(spec_texts.iter())
        .map(|(m, t)| (format!("Solution.{}", m.name), t.as_str()))
        .collect();
    let mut out = Vec::with_capacity(layout.modules.len());
    for unit in &layout.modules {
        let Some(&body) = by_name.get(&unit.module_name) else {
            anyhow::bail!("missing preview body for {}", unit.module_name);
        };
        out.push(body.to_string());
    }
    Ok(out)
}

pub(super) struct FinalizeIncrementalInput<'a> {
    pub(super) prepared: &'a PreparedIncrementalRun,
    pub(super) crate_name: &'a str,
    pub(super) cfg: &'a ResolvedVerifyConfig,
    pub(super) contract: &'a ResolvedContract,
    pub(super) inputs: &'a InputDigests,
    pub(super) cache_report: &'a CacheReport,
    pub(super) cmp: &'a ComparatorOutcome,
    pub(super) passed: bool,
    pub(super) extract_started_sys: SystemTime,
    pub(super) extract_elapsed_ms: u64,
    pub(super) total_elapsed_ms: u64,
}

pub(super) fn finalize_incremental_report(
    input: &FinalizeIncrementalInput<'_>,
) -> IncrementalReport {
    let extract_hit = input.cache_report.extract.status == "hit";
    let model_hit = input.cache_report.model.status == "hit";
    let (charon_ms, aeneas_ms) = split_charon_aeneas_timings(
        input.extract_started_sys,
        input.extract_elapsed_ms,
        input.prepared.llbc_path.as_deref(),
        extract_hit,
    );
    let mut timings = input.cmp.stage_timings.clone();
    timings.charon_ms = charon_ms;
    timings.aeneas_ms = aeneas_ms;
    timings.extract_combined_ms = Some(input.extract_elapsed_ms);
    timings.total_ms = input.total_elapsed_ms;

    let (
        effective_mode,
        reused_modules,
        reverified_modules,
        affected_theorems,
        mut fallback_events,
    ) = extract_plan_summary(input.prepared, input.cmp, input.contract);
    fallback_events.extend(input.prepared.pre_fallbacks.clone());

    let reuse_key_sha256 = input
        .cmp
        .incremental_plan
        .as_ref()
        .and_then(|p| p.reuse_key_sha256.clone())
        .or_else(|| input.prepared.reuse_key_input.compute_key().ok());
    let environment_key_sha256 = input
        .cmp
        .incremental_plan
        .as_ref()
        .and_then(|p| p.environment_key_sha256.clone())
        .or_else(|| {
            input
                .prepared
                .reuse_key_input
                .environment
                .compute_key()
                .ok()
        });

    let temperature = if extract_hit || model_hit || !reused_modules.is_empty() {
        CacheTemperature::Warm
    } else {
        CacheTemperature::Cold
    };
    let total_modules = reused_modules.len() + reverified_modules.len();
    let fallback_reasons: Vec<FallbackReason> =
        fallback_events.iter().map(|e| e.reason.clone()).collect();
    let metrics = IncrementalMetrics::from_input(IncrementalMetricsInput {
        temperature,
        timings,
        total_modules,
        reused_modules: reused_modules.len(),
        reverified_modules: reverified_modules.len(),
        total_theorems: input.contract.theorems.len(),
        reverified_theorems: affected_theorems.len(),
        fallback_reasons: fallback_reasons.clone(),
        resources: ResourceSnapshot::sample_current(None),
    });

    let receipt = mint_candidate_receipt(CandidateReceiptInput {
        execution_mode: effective_mode,
        mode: input.cfg.mode,
        runtime_profile: input.cfg.runtime.profile,
        passed: input.passed,
        candidate_input_closure_sha256: input
            .inputs
            .rust_sources_closure_sha256
            .clone()
            .unwrap_or_else(|| input.inputs.manifest_sha256.clone()),
        contract_sha256: input.contract.contract_sha256.clone(),
        baseline_contract_sha256: input.inputs.baseline_contract_sha256.clone(),
        model_lean_sha256: input.inputs.model_lean_sha256.clone().unwrap_or_default(),
        translation_json_sha256: input
            .inputs
            .translation_json_sha256
            .clone()
            .unwrap_or_default(),
        callsite_inventory_sha256: input
            .inputs
            .callsite_inventory_sha256
            .clone()
            .unwrap_or_default(),
        dependency_graph_sha256: input
            .prepared
            .candidate_graph
            .digest_sha256()
            .unwrap_or_default(),
        reuse_key_sha256: reuse_key_sha256.clone().unwrap_or_default(),
        versions: input.prepared.versions.clone(),
        lean_kernel_ran: input.cmp.report.lean_kernel_ran,
        lean_kernel_accepted: input.cmp.report.lean_kernel_accepted,
        nanoda_kernel_ran: input.cmp.report.nanoda_kernel_ran,
        nanoda_kernel_accepted: input.cmp.report.nanoda_kernel_accepted,
        reused_modules: reused_modules.clone(),
        reverified_modules: reverified_modules.clone(),
        fallback_reasons,
    });

    maybe_store_verified_baseline_graph(input);

    IncrementalReport {
        schema: INCREMENTAL_REPORT_SCHEMA.to_string(),
        requested_mode: input.prepared.requested_mode,
        effective_mode,
        mode: input.cfg.mode,
        runtime_profile: input.cfg.runtime.profile,
        verdicts_cached: false,
        full_callsite_inventory_regenerated: true,
        independent_receipt_issued: true,
        reuse_key_sha256,
        environment_key_sha256,
        translation_json_schema_version: input
            .prepared
            .versions
            .translation_json_schema_version
            .clone(),
        locked_aeneas_version: input.prepared.versions.locked_aeneas_version.clone(),
        branch_path_signature_version: input
            .prepared
            .versions
            .branch_path_signature_version
            .clone(),
        module_layout_version: input.prepared.versions.module_layout_version.clone(),
        reused_modules,
        reverified_modules,
        affected_theorems,
        fallback_events,
        metrics,
        receipt: Some(receipt),
    }
}

type PlanSummaryParts = (
    IncrementalExecutionMode,
    BTreeSet<String>,
    BTreeSet<String>,
    BTreeSet<String>,
    Vec<FallbackEvent>,
);

fn extract_plan_summary(
    prepared: &PreparedIncrementalRun,
    cmp: &ComparatorOutcome,
    contract: &ResolvedContract,
) -> PlanSummaryParts {
    if let Some(plan) = cmp.incremental_plan.as_ref() {
        return (
            plan.effective_mode,
            plan.reused_modules.clone(),
            plan.reverified_modules.clone(),
            plan.affected_theorems.clone(),
            plan.fallback_events.clone(),
        );
    }
    let all_mods: BTreeSet<String> = cmp
        .submodule_layout
        .as_ref()
        .map(|l| l.modules.iter().map(|m| m.module_name.clone()).collect())
        .unwrap_or_default();
    let all_thms: BTreeSet<String> = contract
        .theorems
        .iter()
        .map(|t| format!("thm:{}", t.name))
        .collect();
    let _ = prepared;
    (
        IncrementalExecutionMode::FullGroup,
        BTreeSet::new(),
        all_mods,
        all_thms,
        Vec::new(),
    )
}

fn maybe_store_verified_baseline_graph(input: &FinalizeIncrementalInput<'_>) {
    if !input.passed || input.cmp.cache_integrity_error.is_some() {
        return;
    }
    let Some(store) = input.prepared.store.as_ref() else {
        return;
    };
    let _ = store.store_baseline_graph(
        &input.prepared.group_snapshot_key,
        input.crate_name,
        &input.prepared.candidate_graph,
    );
}
