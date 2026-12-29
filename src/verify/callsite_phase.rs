use super::*;
use crate::callsite::{
    build_callsite_inventory, build_group_diagnostics, compute_report_digest,
    evaluate_callsite_obligations, locate_llbc_file, walk_llbc_callsites, CallsiteEvalInput,
    CallsiteEvaluationReport, CallsiteInventory, CallsiteInventoryInput, CallsiteViolationKind,
    GroupDiagnosticsInput, GroupDiagnosticsReport, TranslationJson, VerificationReceipt,
    BRANCH_PATH_SIGNATURE_VERSION, TRANSLATION_JSON_SCHEMA_VERSION, VERIFICATION_RECEIPT_SCHEMA,
};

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

pub(super) struct CallsitePhaseOutput {
    pub(super) inventory: Option<CallsiteInventory>,
    pub(super) evaluation: Option<CallsiteEvaluationReport>,
    pub(super) errors: Vec<String>,
    pub(super) diagnostics: Vec<StructuredDiagnostic>,
}

pub(super) fn run_callsite_phase(input: &CallsitePhaseInput<'_>) -> CallsitePhaseOutput {
    let enabled = input.contract.callsite_policy.enabled || !input.contract.callsites.is_empty();
    if !enabled {
        return CallsitePhaseOutput {
            inventory: None,
            evaluation: None,
            errors: Vec::new(),
            diagnostics: Vec::new(),
        };
    }

    let Some(tj) = input.translation_json else {
        let msg =
            "callsite verification enabled, but validated translation.json is missing".to_string();
        return failed_callsite_phase(RootCauseCategory::TranslationJsonError, msg);
    };
    let llbc_path = match locate_llbc_file(input.isolated_crate_dir, input.crate_ns) {
        Ok(p) => p,
        Err(err) => {
            let msg = format!("callsite LLBC discovery failed: {err}");
            return failed_callsite_phase(RootCauseCategory::CharonExtractError, msg);
        }
    };
    let llbc_walk = match walk_llbc_callsites(
        &llbc_path,
        input.crate_ns,
        input.crate_rel_dir,
        &input.contract.callsite_policy.allowlisted_primitives,
    ) {
        Ok(w) => w,
        Err(err) => {
            let msg = format!("callsite LLBC walk failed: {err}");
            return failed_callsite_phase(RootCauseCategory::CharonExtractError, msg);
        }
    };

    let helper_mods: Vec<String> = input
        .contract
        .helpers
        .iter()
        .map(|h| h.rel_path.clone())
        .collect();
    let model_deps = vec!["Model".to_string()];
    let inventory = build_callsite_inventory(&CallsiteInventoryInput {
        llbc_walk: &llbc_walk,
        translation: tj,
        extracted_decls: input.extracted_decls,
        entries: &input.contract.callsite_policy.entries,
        function_theorems: &input.contract.obligations,
        helper_modules: &helper_mods,
        model_deps: &model_deps,
    });
    let evaluation = evaluate_callsite_obligations(&CallsiteEvalInput {
        inventory: &inventory,
        specs: &input.contract.callsites,
        proved_theorems: input.proved_theorems,
        runtime_profile: input.runtime_profile,
    });

    let (errors, diagnostics) = collect_callsite_eval_errors(&evaluation);
    CallsitePhaseOutput {
        inventory: Some(inventory),
        evaluation: Some(evaluation),
        errors,
        diagnostics,
    }
}

fn failed_callsite_phase(category: RootCauseCategory, msg: String) -> CallsitePhaseOutput {
    let diag = simple_diag(DiagnosticStage::Callsite, category, msg.clone());
    CallsitePhaseOutput {
        inventory: None,
        evaluation: None,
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
