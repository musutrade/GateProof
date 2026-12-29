use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const TRANSLATION_JSON_SCHEMA_VERSION: &str = "aeneas-translation-json/v1";
pub const SUPPORTED_AENEAS_VERSIONS: &[&str] = &["build-cfd79c8"];
pub const BRANCH_PATH_SIGNATURE_VERSION: &str = "branch-path-sig/v1";
pub const CALLSITE_INVENTORY_SCHEMA: &str = "gateproof-callsite-inventory/v1";
pub const CALLSITE_DIAGNOSTICS_SCHEMA: &str = "gateproof-callsite-diagnostics/v1";
pub const SUBMODULE_LAYOUT_VERSION: &str = "lean-submodule-layout/v1";
pub const VERIFICATION_RECEIPT_SCHEMA: &str = "gateproof-verification-receipt/v1";

pub const DEFAULT_ALLOWLISTED_PRIMITIVES: &[&str] = &[
    "core::cmp::Ord::min",
    "core::cmp::Ord::max",
    "core::cmp::Ord::clamp",
    "core::num::",
    "core::option::Option::",
    "core::result::Result::",
];

pub mod branch_sig;
pub mod diagnostics;
pub mod group;
pub mod inventory;
pub mod llbc_classify;
pub mod llbc_walk;
pub mod modules;
pub mod roles;
pub mod translation;

#[cfg(test)]
mod tests;

pub use branch_sig::{
    format_branch_path_signature, normalize_branch_path, BranchDecision, BranchPath,
};
pub use diagnostics::{
    build_group_diagnostics, isolate_synthetic_sorry_lines,
    isolate_synthetic_sorry_lines_with_sources, CallsiteDiagnostic, DiagnosticAttribution,
    GroupDiagnosticsInput, GroupDiagnosticsReport, KernelRunState, TheoremDiagnostic,
};
pub use group::{
    check_callsite_policy_against_baseline, compute_report_digest, diff_callsite_inventories,
    plan_group_reverification, verify_receipt_binding, CallsiteInventoryDiff,
    GroupReverificationInput, ReceiptExpectation, ReverificationDecision, ReverificationScope,
    VerificationReceipt,
};
pub use inventory::{
    build_callsite_inventory, CallsiteAnchor, CallsiteDependencyGraph, CallsiteFunctionEntry,
    CallsiteInventory, CallsiteInventoryInput, CallsiteRecord, MappingLossRecord, MappingLossStep,
};
pub use llbc_classify::locate_llbc_file;
pub use llbc_walk::{
    walk_llbc_callsites, ArgOrigin, CallKind, LlbcCallsiteWalk, LlbcFunctionCallsites,
    LlbcRawCallsite, UnsupportedCallReason, UnsupportedCallRecord,
};
pub use modules::{
    plan_lean_submodule_layout, render_submodule_files, LeanSubmoduleLayout, LeanSubmoduleUnit,
    RenderedSubmoduleSet, SpecModuleDecl,
};
pub use roles::{
    evaluate_callsite_obligations, generate_callsite_obligation_skeletons,
    validate_callsite_contract_specs, ArgRoleSpec, CallsiteEvalInput, CallsiteEvaluationReport,
    CallsiteObligationResult, CallsiteObligationSkeleton, CallsiteObligationSpec,
    CallsitePolicyConfig, CallsiteViolation, CallsiteViolationKind, ExpectedArgOrigin,
};
pub use translation::{
    find_translation_json, load_and_validate_translation_json, parse_translation_json,
    validate_aeneas_version_lock, TranslationFunction, TranslationJson, TranslationSourceSpan,
};

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallsiteSummary {
    pub total_project_callsites: usize,
    pub allowlisted_primitive_calls: usize,
    pub unsupported_calls: usize,
    pub mapping_errors: usize,
    pub registered_obligations: usize,
    pub passed_obligations: usize,
    pub failed_obligations: usize,
    pub unregistered_callsites: usize,
    pub missing_callsites: usize,
    pub arg_role_violations: usize,
}

pub fn canonical_def_path_to_lean(def_path: &str) -> String {
    def_path.replace("::", ".")
}

pub fn build_function_callers_map(
    callees: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut callers: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (caller, targets) in callees {
        callers.entry(caller.clone()).or_default();
        for callee in targets {
            callers
                .entry(callee.clone())
                .or_default()
                .insert(caller.clone());
        }
    }
    callers
}
