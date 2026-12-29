use crate::callsite::{
    BRANCH_PATH_SIGNATURE_VERSION, SUBMODULE_LAYOUT_VERSION, TRANSLATION_JSON_SCHEMA_VERSION,
};
use crate::cli::VerificationMode;
use crate::runtime::{sha256_bytes, RuntimeProfile};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const INCREMENTAL_REPORT_SCHEMA: &str = "gateprobes-incremental/v1";
pub const INCREMENTAL_KEY_SCHEMA: &str = "gateprobes-incremental-key/v1";
pub const INCREMENTAL_GRAPH_SCHEMA: &str = "gateprobes-dep-graph/v1";
pub const INCREMENTAL_MODULE_CACHE_SCHEMA: &str = "gateprobes-solution-module-cache/v1";
pub const INCREMENTAL_RECEIPT_SCHEMA: &str = "gateprobes-incremental-receipt/v1";

/// `translation.json` parser schema version bound into incremental reuse keys (aligned with #2).
pub const DEFAULT_TRANSLATION_JSON_SCHEMA_VERSION: &str = TRANSLATION_JSON_SCHEMA_VERSION;

/// Normalized `branch_path_signature` algorithm version bound into incremental reuse keys (#2).
pub const DEFAULT_BRANCH_PATH_SIGNATURE_VERSION: &str = BRANCH_PATH_SIGNATURE_VERSION;

/// Lean `Solution` sub-module `.olean` layout version bound into incremental reuse keys (#2).
pub const DEFAULT_MODULE_LAYOUT_VERSION: &str = SUBMODULE_LAYOUT_VERSION;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IncrementalExecutionMode {
    #[default]
    FullGroup,
    Incremental,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FallbackReason {
    ForcedFullGroup,
    UnknownDependencies,
    BaselineMigration,
    VersionMismatch,
    MissingKeyBinding,
    CacheMissing,
    CacheCorrupted,
    ConcurrentWriteInterrupted,
    UnprovenEquivalencePath,
    NoStableBenefit,
}

impl FallbackReason {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::ForcedFullGroup => "forced_full_group",
            Self::UnknownDependencies => "unknown_dependencies",
            Self::BaselineMigration => "baseline_migration",
            Self::VersionMismatch => "version_mismatch",
            Self::MissingKeyBinding => "missing_key_binding",
            Self::CacheMissing => "cache_missing",
            Self::CacheCorrupted => "cache_corrupted",
            Self::ConcurrentWriteInterrupted => "concurrent_write_interrupted",
            Self::UnprovenEquivalencePath => "unproven_equivalence_path",
            Self::NoStableBenefit => "no_stable_benefit",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FallbackEvent {
    pub reason: FallbackReason,
    pub detail: String,
}

impl FallbackEvent {
    pub fn new(reason: FallbackReason, detail: impl Into<String>) -> Self {
        Self {
            reason,
            detail: detail.into(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IncrementalReport {
    pub schema: String,
    pub requested_mode: IncrementalExecutionMode,
    pub effective_mode: IncrementalExecutionMode,
    pub mode: VerificationMode,
    pub runtime_profile: RuntimeProfile,
    pub verdicts_cached: bool,
    pub full_callsite_inventory_regenerated: bool,
    pub independent_receipt_issued: bool,
    pub reuse_key_sha256: Option<String>,
    pub environment_key_sha256: Option<String>,
    pub translation_json_schema_version: String,
    pub locked_aeneas_version: String,
    pub branch_path_signature_version: String,
    pub module_layout_version: String,
    pub reused_modules: BTreeSet<String>,
    pub reverified_modules: BTreeSet<String>,
    pub affected_theorems: BTreeSet<String>,
    pub fallback_events: Vec<FallbackEvent>,
    pub metrics: profile::IncrementalMetrics,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub receipt: Option<CandidateReceipt>,
}

impl IncrementalReport {
    pub fn fallback_count(&self) -> usize {
        self.fallback_events.len()
    }

    pub fn fell_back_to_full(&self) -> bool {
        self.requested_mode == IncrementalExecutionMode::Incremental
            && self.effective_mode == IncrementalExecutionMode::FullGroup
    }
}

pub mod adapter;
pub mod graph;
pub mod profile;
pub mod store;

pub use adapter::*;
pub use graph::*;
pub use profile::*;
pub use store::*;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompileOptionsKey {
    pub keep_trait_impls: bool,
    pub extract_defs: Vec<String>,
    pub charon_args: Option<String>,
    pub aeneas_args: Option<String>,
    pub lean_flags: Vec<String>,
    pub module_layout_version: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VersionBindings {
    pub plugin_version: String,
    pub translation_json_schema_version: String,
    pub locked_aeneas_version: String,
    pub branch_path_signature_version: String,
    pub module_layout_version: String,
}

impl VersionBindings {
    pub fn validate(&self) -> Result<(), FallbackEvent> {
        let required = [
            ("plugin_version", self.plugin_version.as_str()),
            (
                "translation_json_schema_version",
                self.translation_json_schema_version.as_str(),
            ),
            ("locked_aeneas_version", self.locked_aeneas_version.as_str()),
            (
                "branch_path_signature_version",
                self.branch_path_signature_version.as_str(),
            ),
            ("module_layout_version", self.module_layout_version.as_str()),
        ];
        for (name, val) in required {
            if val.trim().is_empty() {
                return Err(FallbackEvent::new(
                    FallbackReason::MissingKeyBinding,
                    format!("missing required version binding `{name}`"),
                ));
            }
        }
        Ok(())
    }

    pub fn check_compatible_with(&self, baseline: &Self) -> Result<(), FallbackEvent> {
        self.validate()?;
        baseline.validate()?;
        if self != baseline {
            return Err(FallbackEvent::new(
                FallbackReason::VersionMismatch,
                format!(
                    "version binding upgrade/mismatch requires full-group re-verification (baseline={baseline:?}, candidate={self:?})"
                ),
            ));
        }
        Ok(())
    }
}

/// Environment & toolchain invariant prefix shared across module artifact keys within the same
/// contract/toolchain/version envelope. Any change here invalidates every cached sub-module `.olean`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnvironmentKeyInput {
    pub schema: String,
    pub versions: VersionBindings,
    pub tool_lock_sha256: Option<String>,
    pub toolchain_digest_sha256: String,
    pub runtime_profile: RuntimeProfile,
    pub runtime_manifest_sha256: Option<String>,
    pub runtime_bundle_sha256: Option<String>,
    pub mode: VerificationMode,
    pub kernels: Vec<String>,
    pub allowed_axioms: Vec<String>,
    pub compile_options: CompileOptionsKey,
}

impl EnvironmentKeyInput {
    pub fn compute_key(&self) -> Result<String, FallbackEvent> {
        self.versions.validate()?;
        validate_non_empty_field("toolchain_digest_sha256", &self.toolchain_digest_sha256)?;
        if self.kernels.is_empty() {
            return Err(FallbackEvent::new(
                FallbackReason::MissingKeyBinding,
                "missing kernel list in incremental environment key",
            ));
        }
        let mut normalized = self.clone();
        normalized.kernels.sort();
        normalized.kernels.dedup();
        normalized.allowed_axioms.sort();
        normalized.allowed_axioms.dedup();
        canonical_sha256(&normalized)
    }
}

/// Group-level incremental reuse key aligned with G4 extract/Model cache keys and #2's
/// `translation.json` digest + schema version + locked Aeneas version + `branch_path_signature`
/// algorithm version.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IncrementalReuseKeyInput {
    pub schema: String,
    pub environment: EnvironmentKeyInput,
    pub extract_cache_key: String,
    pub model_cache_key: String,
    pub input_closure_sha256: String,
    pub contract_sha256: String,
    pub baseline_contract_sha256: Option<String>,
    pub semantic_model_sha256: String,
    pub translation_json_sha256: String,
}

impl IncrementalReuseKeyInput {
    pub fn compute_key(&self) -> Result<String, FallbackEvent> {
        if self.schema != INCREMENTAL_KEY_SCHEMA {
            return Err(FallbackEvent::new(
                FallbackReason::VersionMismatch,
                format!(
                    "unexpected incremental key schema `{}` (expected `{INCREMENTAL_KEY_SCHEMA}`)",
                    self.schema
                ),
            ));
        }
        let _ = self.environment.compute_key()?;
        validate_group_digests(self)?;
        canonical_sha256(self)
    }
}

fn validate_group_digests(input: &IncrementalReuseKeyInput) -> Result<(), FallbackEvent> {
    let required = [
        ("extract_cache_key", input.extract_cache_key.as_str()),
        ("model_cache_key", input.model_cache_key.as_str()),
        ("input_closure_sha256", input.input_closure_sha256.as_str()),
        ("contract_sha256", input.contract_sha256.as_str()),
        (
            "semantic_model_sha256",
            input.semantic_model_sha256.as_str(),
        ),
        (
            "translation_json_sha256",
            input.translation_json_sha256.as_str(),
        ),
    ];
    for (name, value) in required {
        validate_non_empty_field(name, value)?;
    }
    Ok(())
}

/// Content-addressed reuse key for a single Lean `Solution` sub-module `.olean` artifact.
/// Explicitly binds the verified environment key, module name, module source digest, and the exact
/// SHA-256 of EVERY imported `.olean` (including `Model.olean` and any upstream `Solution.*`
/// sub-modules), preventing stale `.olean` loading whenever any transitive import changes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModuleArtifactKeyInput {
    pub schema: String,
    pub environment_key_sha256: String,
    pub contract_sha256: String,
    pub module_name: String,
    pub module_source_sha256: String,
    pub imported_artifact_sha256s: BTreeMap<String, String>,
}

impl ModuleArtifactKeyInput {
    pub fn compute_key(&self) -> Result<String, FallbackEvent> {
        if self.schema != INCREMENTAL_MODULE_CACHE_SCHEMA {
            return Err(FallbackEvent::new(
                FallbackReason::VersionMismatch,
                format!(
                    "unexpected module artifact key schema `{}` (expected `{INCREMENTAL_MODULE_CACHE_SCHEMA}`)",
                    self.schema
                ),
            ));
        }
        validate_non_empty_field("environment_key_sha256", &self.environment_key_sha256)?;
        validate_non_empty_field("contract_sha256", &self.contract_sha256)?;
        validate_non_empty_field("module_name", &self.module_name)?;
        validate_non_empty_field("module_source_sha256", &self.module_source_sha256)?;
        for (imp_mod, imp_sha) in &self.imported_artifact_sha256s {
            validate_non_empty_field("imported_module_name", imp_mod)?;
            validate_non_empty_field("imported_artifact_sha256", imp_sha)?;
        }
        canonical_sha256(self)
    }
}

pub fn expected_kernels_for_mode(mode: VerificationMode) -> Vec<String> {
    match mode {
        VerificationMode::Lightweight => vec!["lean_diagnostic".to_string()],
        VerificationMode::Strict => vec!["lean_default".to_string()],
        VerificationMode::Critical => vec!["lean_default".to_string(), "nanoda_bin".to_string()],
    }
}

fn validate_non_empty_field(name: &str, value: &str) -> Result<(), FallbackEvent> {
    if value.trim().is_empty() {
        return Err(FallbackEvent::new(
            FallbackReason::MissingKeyBinding,
            format!("missing required incremental key field `{name}`"),
        ));
    }
    Ok(())
}

fn canonical_sha256<T: Serialize>(value: &T) -> Result<String, FallbackEvent> {
    let bytes = serde_json::to_vec(value).map_err(|e| {
        FallbackEvent::new(
            FallbackReason::MissingKeyBinding,
            format!("failed to serialize incremental key: {e}"),
        )
    })?;
    Ok(sha256_bytes(&bytes))
}

/// Fresh, candidate-specific verification receipt. Never reused across candidates (`verdicts_cached`
/// is strictly `false`), and always bound to the actual candidate's input closure, full callsite
/// inventory digest, semantic model digest, `translation.json` digest, and live kernel execution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CandidateReceipt {
    pub schema: String,
    pub receipt_sha256: String,
    pub execution_mode: IncrementalExecutionMode,
    pub mode: VerificationMode,
    pub runtime_profile: RuntimeProfile,
    pub verdicts_cached: bool,
    pub full_callsite_inventory_regenerated: bool,
    pub passed: bool,
    pub candidate_input_closure_sha256: String,
    pub contract_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub baseline_contract_sha256: Option<String>,
    pub model_lean_sha256: String,
    pub translation_json_sha256: String,
    pub callsite_inventory_sha256: String,
    pub dependency_graph_sha256: String,
    pub reuse_key_sha256: String,
    pub versions: VersionBindings,
    pub lean_kernel_ran: bool,
    pub lean_kernel_accepted: bool,
    pub nanoda_kernel_ran: bool,
    pub nanoda_kernel_accepted: Option<bool>,
    pub reused_modules: BTreeSet<String>,
    pub reverified_modules: BTreeSet<String>,
    pub fallback_reasons: Vec<FallbackReason>,
}

#[derive(Debug, Clone)]
pub struct CandidateReceiptInput {
    pub execution_mode: IncrementalExecutionMode,
    pub mode: VerificationMode,
    pub runtime_profile: RuntimeProfile,
    pub passed: bool,
    pub candidate_input_closure_sha256: String,
    pub contract_sha256: String,
    pub baseline_contract_sha256: Option<String>,
    pub model_lean_sha256: String,
    pub translation_json_sha256: String,
    pub callsite_inventory_sha256: String,
    pub dependency_graph_sha256: String,
    pub reuse_key_sha256: String,
    pub versions: VersionBindings,
    pub lean_kernel_ran: bool,
    pub lean_kernel_accepted: bool,
    pub nanoda_kernel_ran: bool,
    pub nanoda_kernel_accepted: Option<bool>,
    pub reused_modules: BTreeSet<String>,
    pub reverified_modules: BTreeSet<String>,
    pub fallback_reasons: Vec<FallbackReason>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptExpectedBindings<'a> {
    pub mode: VerificationMode,
    pub candidate_input_closure_sha256: &'a str,
    pub contract_sha256: &'a str,
    pub model_lean_sha256: &'a str,
    pub translation_json_sha256: &'a str,
    pub callsite_inventory_sha256: &'a str,
}

#[derive(Serialize)]
struct ReceiptDigestPayload<'a> {
    schema: &'a str,
    execution_mode: IncrementalExecutionMode,
    mode: VerificationMode,
    runtime_profile: RuntimeProfile,
    verdicts_cached: bool,
    full_callsite_inventory_regenerated: bool,
    passed: bool,
    candidate_input_closure_sha256: &'a str,
    contract_sha256: &'a str,
    baseline_contract_sha256: Option<&'a str>,
    model_lean_sha256: &'a str,
    translation_json_sha256: &'a str,
    callsite_inventory_sha256: &'a str,
    dependency_graph_sha256: &'a str,
    reuse_key_sha256: &'a str,
    versions: &'a VersionBindings,
    lean_kernel_ran: bool,
    lean_kernel_accepted: bool,
    nanoda_kernel_ran: bool,
    nanoda_kernel_accepted: Option<bool>,
    reused_modules: &'a BTreeSet<String>,
    reverified_modules: &'a BTreeSet<String>,
    fallback_reasons: &'a [FallbackReason],
}

/// Mint an independent candidate receipt for this run. Enforces fail-closed kernel consistency:
/// if required live kernels did not run and accept, `passed` is forced to `false`.
pub fn mint_candidate_receipt(input: CandidateReceiptInput) -> CandidateReceipt {
    let kernels_satisfied = live_kernels_satisfied(
        input.mode,
        input.lean_kernel_ran,
        input.lean_kernel_accepted,
        input.nanoda_kernel_ran,
        input.nanoda_kernel_accepted,
    );
    let passed = input.passed && kernels_satisfied;
    let mut receipt = CandidateReceipt {
        schema: INCREMENTAL_RECEIPT_SCHEMA.to_string(),
        receipt_sha256: String::new(),
        execution_mode: input.execution_mode,
        mode: input.mode,
        runtime_profile: input.runtime_profile,
        verdicts_cached: false,
        full_callsite_inventory_regenerated: true,
        passed,
        candidate_input_closure_sha256: input.candidate_input_closure_sha256,
        contract_sha256: input.contract_sha256,
        baseline_contract_sha256: input.baseline_contract_sha256,
        model_lean_sha256: input.model_lean_sha256,
        translation_json_sha256: input.translation_json_sha256,
        callsite_inventory_sha256: input.callsite_inventory_sha256,
        dependency_graph_sha256: input.dependency_graph_sha256,
        reuse_key_sha256: input.reuse_key_sha256,
        versions: input.versions,
        lean_kernel_ran: input.lean_kernel_ran,
        lean_kernel_accepted: input.lean_kernel_accepted,
        nanoda_kernel_ran: input.nanoda_kernel_ran,
        nanoda_kernel_accepted: input.nanoda_kernel_accepted,
        reused_modules: input.reused_modules,
        reverified_modules: input.reverified_modules,
        fallback_reasons: input.fallback_reasons,
    };
    receipt.receipt_sha256 = compute_receipt_sha256(&receipt);
    receipt
}

/// Verify that a receipt is authentic, non-cached, bound to the actual candidate digests,
/// and never marks unexecuted kernels as passed.
pub fn verify_candidate_receipt(
    receipt: &CandidateReceipt,
    expected: &ReceiptExpectedBindings<'_>,
) -> Result<(), Vec<String>> {
    let mut errors = Vec::new();
    check_receipt_invariants(receipt, &mut errors);
    check_receipt_bindings(receipt, expected, &mut errors);
    let recomputed = compute_receipt_sha256(receipt);
    if receipt.receipt_sha256 != recomputed {
        errors.push(format!(
            "receipt_sha256 mismatch (recorded {}, actual {recomputed})",
            receipt.receipt_sha256
        ));
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

fn check_receipt_invariants(receipt: &CandidateReceipt, errors: &mut Vec<String>) {
    if receipt.schema != INCREMENTAL_RECEIPT_SCHEMA {
        errors.push(format!(
            "unexpected receipt schema `{}` (expected `{INCREMENTAL_RECEIPT_SCHEMA}`)",
            receipt.schema
        ));
    }
    if receipt.verdicts_cached {
        errors.push("receipt illegally sets verdicts_cached = true".to_string());
    }
    if !receipt.full_callsite_inventory_regenerated {
        errors.push("receipt did not regenerate full callsite inventory".to_string());
    }
    check_receipt_kernel_invariants(receipt, errors);
}

fn check_receipt_kernel_invariants(receipt: &CandidateReceipt, errors: &mut Vec<String>) {
    let kernels_ok = live_kernels_satisfied(
        receipt.mode,
        receipt.lean_kernel_ran,
        receipt.lean_kernel_accepted,
        receipt.nanoda_kernel_ran,
        receipt.nanoda_kernel_accepted,
    );
    if receipt.passed && !kernels_ok {
        errors.push(
            "receipt claims passed = true without all required live kernels running and accepting"
                .to_string(),
        );
    }
    if (!receipt.lean_kernel_ran && receipt.lean_kernel_accepted)
        || (!receipt.nanoda_kernel_ran && receipt.nanoda_kernel_accepted == Some(true))
    {
        errors.push("receipt marks unexecuted kernel as accepted".to_string());
    }
}

fn check_receipt_bindings(
    receipt: &CandidateReceipt,
    expected: &ReceiptExpectedBindings<'_>,
    errors: &mut Vec<String>,
) {
    if receipt.mode != expected.mode {
        errors.push(format!(
            "receipt mode `{}` != expected `{}`",
            receipt.mode, expected.mode
        ));
    }
    let pairs = [
        (
            "candidate_input_closure_sha256",
            receipt.candidate_input_closure_sha256.as_str(),
            expected.candidate_input_closure_sha256,
        ),
        (
            "contract_sha256",
            receipt.contract_sha256.as_str(),
            expected.contract_sha256,
        ),
        (
            "model_lean_sha256",
            receipt.model_lean_sha256.as_str(),
            expected.model_lean_sha256,
        ),
        (
            "translation_json_sha256",
            receipt.translation_json_sha256.as_str(),
            expected.translation_json_sha256,
        ),
        (
            "callsite_inventory_sha256",
            receipt.callsite_inventory_sha256.as_str(),
            expected.callsite_inventory_sha256,
        ),
    ];
    for (field, actual, want) in pairs {
        if actual != want {
            errors.push(format!(
                "stale or mismatched receipt `{field}` (got `{actual}`, expected `{want}`)"
            ));
        }
    }
}

fn live_kernels_satisfied(
    mode: VerificationMode,
    lean_ran: bool,
    lean_ok: bool,
    nanoda_ran: bool,
    nanoda_ok: Option<bool>,
) -> bool {
    match mode {
        VerificationMode::Lightweight => true,
        VerificationMode::Strict => lean_ran && lean_ok,
        VerificationMode::Critical => lean_ran && lean_ok && nanoda_ran && nanoda_ok == Some(true),
    }
}

fn compute_receipt_sha256(receipt: &CandidateReceipt) -> String {
    let payload = ReceiptDigestPayload {
        schema: &receipt.schema,
        execution_mode: receipt.execution_mode,
        mode: receipt.mode,
        runtime_profile: receipt.runtime_profile,
        verdicts_cached: receipt.verdicts_cached,
        full_callsite_inventory_regenerated: receipt.full_callsite_inventory_regenerated,
        passed: receipt.passed,
        candidate_input_closure_sha256: &receipt.candidate_input_closure_sha256,
        contract_sha256: &receipt.contract_sha256,
        baseline_contract_sha256: receipt.baseline_contract_sha256.as_deref(),
        model_lean_sha256: &receipt.model_lean_sha256,
        translation_json_sha256: &receipt.translation_json_sha256,
        callsite_inventory_sha256: &receipt.callsite_inventory_sha256,
        dependency_graph_sha256: &receipt.dependency_graph_sha256,
        reuse_key_sha256: &receipt.reuse_key_sha256,
        versions: &receipt.versions,
        lean_kernel_ran: receipt.lean_kernel_ran,
        lean_kernel_accepted: receipt.lean_kernel_accepted,
        nanoda_kernel_ran: receipt.nanoda_kernel_ran,
        nanoda_kernel_accepted: receipt.nanoda_kernel_accepted,
        reused_modules: &receipt.reused_modules,
        reverified_modules: &receipt.reverified_modules,
        fallback_reasons: &receipt.fallback_reasons,
    };
    let bytes = serde_json::to_vec(&payload).unwrap_or_default();
    sha256_bytes(&bytes)
}

#[cfg(test)]
mod tests;
