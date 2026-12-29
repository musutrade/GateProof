use crate::cli::VerificationMode;
use crate::runtime::RuntimeProfile;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

pub const INCREMENTAL_REPORT_SCHEMA: &str = "gateprobes-incremental/v1";
pub const INCREMENTAL_KEY_SCHEMA: &str = "gateprobes-incremental-key/v1";
pub const INCREMENTAL_GRAPH_SCHEMA: &str = "gateprobes-dep-graph/v1";
pub const INCREMENTAL_MODULE_CACHE_SCHEMA: &str = "gateprobes-solution-module-cache/v1";
pub const INCREMENTAL_RECEIPT_SCHEMA: &str = "gateprobes-incremental-receipt/v1";

/// Default `translation.json` parser schema version bound into incremental reuse keys.
/// Aligned with GateProof #2's `translation.json` parser version constant during Stage 2 wiring.
pub const DEFAULT_TRANSLATION_JSON_SCHEMA_VERSION: &str = "aeneas-translation-json/v1";

/// Default normalized `branch_path_signature` algorithm version bound into incremental reuse keys.
/// Aligned with GateProof #2's anchor normalizer version constant during Stage 2 wiring.
pub const DEFAULT_BRANCH_PATH_SIGNATURE_VERSION: &str = "branch-path-sig/v1";

/// Default Lean `Solution` sub-module `.olean` layout version bound into incremental reuse keys.
pub const DEFAULT_MODULE_LAYOUT_VERSION: &str = "lean-submodule-layout/v1";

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
    pub receipt: Option<receipt::CandidateReceipt>,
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

pub mod equivalence;
pub mod graph;
pub mod key;
pub mod planner;
pub mod profile;
pub mod receipt;
pub mod store;

pub use equivalence::*;
pub use graph::*;
pub use key::*;
pub use planner::*;
pub use profile::*;
pub use receipt::*;
pub use store::*;

#[cfg(test)]
mod tests;
