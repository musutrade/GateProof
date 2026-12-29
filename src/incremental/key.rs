use super::{
    FallbackEvent, FallbackReason, INCREMENTAL_KEY_SCHEMA, INCREMENTAL_MODULE_CACHE_SCHEMA,
};
use crate::cli::VerificationMode;
use crate::runtime::{sha256_bytes, RuntimeProfile};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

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
