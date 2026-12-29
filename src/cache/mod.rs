use crate::callsite::TRANSLATION_JSON_SCHEMA_VERSION;
use crate::cli::VerificationMode;
use crate::process::CommandOutput;
use crate::runtime::{sha256_bytes, RuntimeProfile};
use crate::workspace::IsolatedWorkspace;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::fmt;
use std::fs;
use std::io::ErrorKind;
use std::path::{Component, Path, PathBuf};
use std::time::Instant;

pub const CACHE_REPORT_SCHEMA: &str = "gateprobes-cache/v1";
pub const EXTRACT_CACHE_SCHEMA: &str = "gateprobes-extract-cache/v1";
pub const MODEL_CACHE_SCHEMA: &str = "gateprobes-model-cache/v1";

const ENTRY_MANIFEST_NAME: &str = "entry.json";
const ENTRY_SIDECAR_NAME: &str = "entry.json.sha256";
const ENTRY_PAYLOAD_DIR: &str = "payload";
const STAGING_DIR_NAME: &str = ".staging";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CacheIntegrityError {
    pub layer: &'static str,
    pub message: String,
}

impl CacheIntegrityError {
    pub fn new(layer: &'static str, message: impl Into<String>) -> Self {
        Self {
            layer,
            message: message.into(),
        }
    }
}

impl fmt::Display for CacheIntegrityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "cache integrity error ({}): {}",
            self.layer, self.message
        )
    }
}

impl std::error::Error for CacheIntegrityError {}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct CacheLayerReport {
    pub status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub key_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stored: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub verified_files: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub elapsed_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

impl CacheLayerReport {
    pub fn disabled() -> Self {
        Self {
            status: "disabled".to_string(),
            key_sha256: None,
            stored: None,
            verified_files: None,
            elapsed_ms: None,
            detail: None,
        }
    }

    pub fn not_run() -> Self {
        Self {
            status: "not_run".to_string(),
            key_sha256: None,
            stored: None,
            verified_files: None,
            elapsed_ms: None,
            detail: None,
        }
    }

    pub fn not_applicable(detail: impl Into<String>) -> Self {
        Self {
            status: "not_applicable".to_string(),
            key_sha256: None,
            stored: None,
            verified_files: None,
            elapsed_ms: None,
            detail: Some(detail.into()),
        }
    }

    pub fn corrupted(key: Option<String>, detail: impl Into<String>) -> Self {
        Self {
            status: "corrupted".to_string(),
            key_sha256: key,
            stored: Some(false),
            verified_files: None,
            elapsed_ms: None,
            detail: Some(detail.into()),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct CacheReport {
    pub schema: String,
    pub enabled: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cache_dir: Option<String>,
    pub verdicts_cached: bool,
    pub extract: CacheLayerReport,
    pub model: CacheLayerReport,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub verification_scope_sha256: Option<String>,
}

impl CacheReport {
    pub fn disabled() -> Self {
        Self {
            schema: CACHE_REPORT_SCHEMA.to_string(),
            enabled: false,
            cache_dir: None,
            verdicts_cached: false,
            extract: CacheLayerReport::disabled(),
            model: CacheLayerReport::disabled(),
            verification_scope_sha256: None,
        }
    }

    pub fn enabled(cache_dir: &Path) -> Self {
        Self {
            schema: CACHE_REPORT_SCHEMA.to_string(),
            enabled: true,
            cache_dir: Some(cache_dir.display().to_string()),
            verdicts_cached: false,
            extract: CacheLayerReport::not_run(),
            model: CacheLayerReport::not_run(),
            verification_scope_sha256: None,
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ExtractCacheKeyInput<'a> {
    pub schema: &'static str,
    pub plugin_version: &'static str,
    pub tool_lock_sha256: Option<&'a str>,
    pub toolchain_digest_sha256: &'a str,
    pub manifest_sha256: &'a str,
    pub rust_sources_closure_sha256: Option<&'a str>,
    pub cargo_lock_sha256: Option<&'a str>,
    pub is_workspace: bool,
    pub target_package: &'a str,
    pub target_crate_ident: &'a str,
    pub target_rel_dir: &'a str,
    pub target_has_default_feature: bool,
    pub target_resolved_features: &'a [String],
    pub extract_deps: Vec<ExtractDepKeyEntry<'a>>,
    pub requested_features: &'a [String],
    pub no_default_features: bool,
    pub resolved_features_by_pkg: &'a BTreeMap<String, Vec<String>>,
    pub active_cfg: &'a [String],
    pub include_namespaces: Option<&'a str>,
    pub charon_args: Option<&'a str>,
    pub aeneas_args: Option<&'a str>,
    pub keep_trait_impls: bool,
    pub extract_defs: &'a [String],
    pub runtime_profile: RuntimeProfile,
    pub runtime_manifest_sha256: Option<&'a str>,
    pub runtime_bundle_sha256: Option<&'a str>,
    pub native_clamp_adapter_enabled: bool,
    pub native_clamp_adapter_sha256: Option<&'a str>,
    /// Canonical map of all non-temporary host-derived variables retained for isolated
    /// `cargo metadata` / `cargo hax` subprocesses (`PATH`, `RUSTUP_HOME`, `RUSTUP_TOOLCHAIN`,
    /// `HAX_TOOLS_DIR`). Ensures any retained config change invalidates Layer 1 extract cache.
    pub retained_cargo_env: BTreeMap<String, String>,
    /// Stable canonical parent directory of the per-run isolated `TempDir` (excluding the
    /// random leaf directory name), closing host `TMPDIR` prefix drift across cold/warm runs.
    pub isolated_temp_parent: &'a str,
    pub emit_translation_json: bool,
    pub translation_json_schema_version: &'static str,
    pub locked_aeneas_version: Option<&'a str>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ExtractDepKeyEntry<'a> {
    pub package_name: &'a str,
    pub crate_ident: &'a str,
    pub rel_dir: &'a str,
    pub has_default_feature: bool,
    pub resolved_features: &'a [String],
}

impl ExtractCacheKeyInput<'_> {
    pub fn compute_key(&self) -> Result<String, CacheIntegrityError> {
        let bytes = serde_json::to_vec(self).map_err(|e| {
            CacheIntegrityError::new("extract", format!("failed to serialize extract key: {e}"))
        })?;
        Ok(sha256_bytes(&bytes))
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ModelCacheKeyInput<'a> {
    pub schema: &'static str,
    pub plugin_version: &'static str,
    pub extract_cache_key: &'a str,
    pub model_lean_sha256: &'a str,
    pub prelude_source: &'a str,
    pub prelude_sha256: Option<&'a str>,
    pub helpers_sha256: &'a BTreeMap<String, String>,
    pub tool_lock_sha256: Option<&'a str>,
    pub toolchain_digest_sha256: &'a str,
    pub runtime_profile: RuntimeProfile,
    pub runtime_manifest_sha256: Option<&'a str>,
    pub runtime_bundle_sha256: Option<&'a str>,
    pub native_clamp_adapter_enabled: bool,
    pub native_clamp_adapter_sha256: Option<&'a str>,
}

impl ModelCacheKeyInput<'_> {
    pub fn compute_key(&self) -> Result<String, CacheIntegrityError> {
        let bytes = serde_json::to_vec(self).map_err(|e| {
            CacheIntegrityError::new("model", format!("failed to serialize model key: {e}"))
        })?;
        Ok(sha256_bytes(&bytes))
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct VerificationScopeKeyInput<'a> {
    pub extract_cache_key: Option<&'a str>,
    pub model_cache_key: Option<&'a str>,
    pub mode: VerificationMode,
    pub contract_sha256: Option<&'a str>,
    pub baseline_contract_sha256: Option<&'a str>,
    pub specs_sha256: &'a BTreeMap<String, String>,
    pub allowed_axioms: Vec<&'a str>,
}

impl VerificationScopeKeyInput<'_> {
    pub fn compute_key(&self) -> Option<String> {
        serde_json::to_vec(self).ok().map(|b| sha256_bytes(&b))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CachedCrateMeta {
    pub slot_id: String,
    pub package_name: String,
    pub crate_ident: String,
    pub rel_dir: String,
}

#[derive(Debug, Clone)]
pub struct ExtractCrateSlot<'a> {
    pub slot_id: String,
    pub package_name: &'a str,
    pub crate_ident: &'a str,
    pub rel_dir: &'a str,
    pub isolated_dir: &'a Path,
}

pub fn build_extract_crate_slots(isolated: &IsolatedWorkspace) -> Vec<ExtractCrateSlot<'_>> {
    let mut slots = Vec::with_capacity(isolated.extract_deps.len() + 1);
    for (idx, dep) in isolated.extract_deps.iter().enumerate() {
        slots.push(ExtractCrateSlot {
            slot_id: format!("dep_{idx}_{}", dep.crate_ident),
            package_name: &dep.package_name,
            crate_ident: &dep.crate_ident,
            rel_dir: &dep.rel_dir,
            isolated_dir: &dep.isolated_dir,
        });
    }
    slots.push(ExtractCrateSlot {
        slot_id: "target".to_string(),
        package_name: &isolated.crate_name,
        crate_ident: &isolated.crate_ident,
        rel_dir: &isolated.crate_rel_dir,
        isolated_dir: &isolated.crate_dir,
    });
    slots
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct ExtractCacheManifest {
    schema: String,
    cache_key: String,
    crates: Vec<CachedCrateMeta>,
    exit_code: i32,
    timed_out: bool,
    stdout: String,
    stderr: String,
    files: BTreeMap<String, String>,
    #[serde(default)]
    translation_json_schema_version: String,
    #[serde(default)]
    translation_json_sha256: BTreeMap<String, String>,
    #[serde(default)]
    aeneas_version: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct ModelCacheManifest {
    schema: String,
    cache_key: String,
    exit_code: i32,
    timed_out: bool,
    stdout: String,
    stderr: String,
    files: BTreeMap<String, String>,
}

#[derive(Debug)]
pub struct RestoredExtractCache {
    pub extract_output: CommandOutput,
    pub verified_files: usize,
    pub elapsed_ms: u64,
}

#[derive(Debug)]
pub enum ExtractCacheLookup {
    Miss,
    Hit(RestoredExtractCache),
}

#[derive(Debug)]
pub struct RestoredModelCache {
    pub output: CommandOutput,
    pub verified_files: usize,
    pub elapsed_ms: u64,
}

#[derive(Debug)]
pub enum ModelCacheLookup {
    Miss,
    Hit(RestoredModelCache),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CacheStoreOutcome {
    Skipped,
    Published { verified_files: usize },
    VerifiedConcurrentWinner { verified_files: usize },
}

/// Pre-validate cache root path integrity & runtime overlap with ZERO directory creation.
/// Used before workspace resolution so symlinks, invalid `..`, and runtime-bundle overlaps
/// fail closed immediately while deferring `mkdir` until workspace/member overlap checks finish.
pub fn precheck_cache_root_no_mkdir(
    cache_root: &Path,
    runtime_bundle_root: Option<&Path>,
) -> Result<(), CacheIntegrityError> {
    precheck_cache_root_no_mkdir_with_forbidden(cache_root, runtime_bundle_root, &[])
}

/// Pre-validate cache root path integrity & bidirectional overlap against all forbidden roots
/// (including explicitly configured runtime bundle paths under any profile) with ZERO `mkdir`.
pub fn precheck_cache_root_no_mkdir_with_forbidden(
    cache_root: &Path,
    runtime_bundle_root: Option<&Path>,
    forbidden_roots: &[(&str, &Path)],
) -> Result<(), CacheIntegrityError> {
    let (_, _, projected) =
        resolve_and_check_cache_root_projected(cache_root, runtime_bundle_root, forbidden_roots)?;
    let _ = projected;
    Ok(())
}

/// Validate and initialize the controlled cache root directory without following symlinks and
/// refusing any overlap with a read-only frozen Lean runtime bundle BEFORE creating any directory.
pub fn validate_cache_root(
    cache_root: &Path,
    runtime_bundle_root: Option<&Path>,
) -> Result<PathBuf, CacheIntegrityError> {
    validate_cache_root_with_forbidden(cache_root, runtime_bundle_root, &[])
}

/// Validate and initialize the controlled cache root directory without following symlinks and
/// refusing any bidirectional overlap with either the frozen Lean runtime bundle OR any
/// forbidden directory (workspace root, target crate dir, reachable member dirs) BEFORE
/// creating any directory.
pub fn validate_cache_root_with_forbidden(
    cache_root: &Path,
    runtime_bundle_root: Option<&Path>,
    forbidden_roots: &[(&str, &Path)],
) -> Result<PathBuf, CacheIntegrityError> {
    let (existing_prefix, missing_suffix, _projected) =
        resolve_and_check_cache_root_projected(cache_root, runtime_bundle_root, forbidden_roots)?;
    let abs_root = absolutize_cache_root(cache_root)?;
    create_missing_dirs_no_symlinks(&existing_prefix, &missing_suffix)?;
    ensure_real_directory(&abs_root, "root", false)?;
    let canon_cache = canonicalize_cache_root(&abs_root, cache_root)?;
    check_all_cache_overlaps(&canon_cache, runtime_bundle_root, forbidden_roots)?;
    Ok(canon_cache)
}

fn canonicalize_cache_root(
    abs_root: &Path,
    cache_root: &Path,
) -> Result<PathBuf, CacheIntegrityError> {
    fs::canonicalize(abs_root).map_err(|e| {
        CacheIntegrityError::new(
            "root",
            format!(
                "failed to canonicalize cache dir {}: {e}",
                cache_root.display()
            ),
        )
    })
}

fn validate_non_empty_cache_path(cache_root: &Path) -> Result<(), CacheIntegrityError> {
    if cache_root.as_os_str().is_empty() || cache_root.as_os_str().as_encoded_bytes().contains(&0) {
        return Err(CacheIntegrityError::new(
            "root",
            "cache directory path must not be empty or contain NUL",
        ));
    }
    Ok(())
}

fn check_all_cache_overlaps(
    canon_cache: &Path,
    runtime_bundle_root: Option<&Path>,
    forbidden_roots: &[(&str, &Path)],
) -> Result<(), CacheIntegrityError> {
    check_canonical_overlap(canon_cache, runtime_bundle_root)?;
    check_forbidden_overlaps(canon_cache, forbidden_roots)
}

fn resolve_and_check_cache_root_projected(
    cache_root: &Path,
    runtime_bundle_root: Option<&Path>,
    forbidden_roots: &[(&str, &Path)],
) -> Result<(PathBuf, Vec<OsString>, PathBuf), CacheIntegrityError> {
    validate_non_empty_cache_path(cache_root)?;
    let abs_root = absolutize_cache_root(cache_root)?;
    let (existing_prefix, missing_suffix) = project_cache_root_before_create(&abs_root)?;
    let projected =
        canonicalize_projected_path(&existing_prefix, &missing_suffix, "existing cache ancestor")?;
    check_all_cache_overlaps(&projected, runtime_bundle_root, forbidden_roots)?;
    Ok((existing_prefix, missing_suffix, projected))
}

fn check_forbidden_overlaps(
    canon_cache: &Path,
    forbidden_roots: &[(&str, &Path)],
) -> Result<(), CacheIntegrityError> {
    for &(label, root) in forbidden_roots {
        check_canonical_overlap_labeled(canon_cache, root, label)?;
    }
    Ok(())
}

mod fs_guard;
pub use fs_guard::*;
mod verify_entry;
use verify_entry::*;

#[cfg(test)]
mod tests;
