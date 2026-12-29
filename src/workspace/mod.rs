use crate::diagnostics::RootCauseCategory;
use crate::process::{build_isolated_cargo_env, run_with_clean_env_timeout};
use crate::runtime::sha256_bytes;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::fs;
use std::path::{Component, Path, PathBuf};
use tempfile::TempDir;

const SKIP_DIRS: &[&str] = &["target", ".git", "node_modules"];
const METADATA_TIMEOUT_SECS: u64 = 120;
const BUILD_DEP_SECTIONS: &[&str] = &["build-dependencies", "build_dependencies"];
const NORMAL_AND_BUILD_DEP_SECTIONS: &[&str] =
    &["dependencies", "build-dependencies", "build_dependencies"];
const ALL_DEP_SECTIONS: &[&str] = &[
    "dependencies",
    "build-dependencies",
    "build_dependencies",
    "dev-dependencies",
    "dev_dependencies",
];

const FORBIDDEN_CFG_KEYS: &[&str] = &[
    "test",
    "debug_assertions",
    "hax",
    "hax_compilation",
    "hax_backend_lean",
    "anodized_hax",
    "feature",
    "not",
    "all",
    "any",
    "cfg",
];

#[derive(Debug, Clone)]
pub struct WorkspacePrepError {
    pub category: RootCauseCategory,
    pub message: String,
    pub path: Option<String>,
    pub exit_code: Option<i32>,
    pub raw_diagnostics: String,
}

impl WorkspacePrepError {
    pub fn escape(path: impl Into<String>, message: impl Into<String>) -> Self {
        let msg = message.into();
        Self {
            category: RootCauseCategory::WorkspaceBoundaryEscape,
            raw_diagnostics: msg.clone(),
            message: msg,
            path: Some(path.into()),
            exit_code: None,
        }
    }

    pub fn missing_dep(path: impl Into<String>, message: impl Into<String>) -> Self {
        let msg = message.into();
        Self {
            category: RootCauseCategory::MissingWorkspaceDependency,
            raw_diagnostics: msg.clone(),
            message: msg,
            path: Some(path.into()),
            exit_code: None,
        }
    }

    pub fn lockfile(path: Option<String>, message: impl Into<String>, raw: String) -> Self {
        Self {
            category: RootCauseCategory::LockfileError,
            message: message.into(),
            path,
            exit_code: None,
            raw_diagnostics: raw,
        }
    }

    pub fn unsupported_dep(path: Option<String>, message: impl Into<String>, raw: String) -> Self {
        Self {
            category: RootCauseCategory::UnsupportedDependency,
            message: message.into(),
            path,
            exit_code: None,
            raw_diagnostics: raw,
        }
    }

    pub fn unsupported_flag(message: impl Into<String>, raw: String) -> Self {
        Self {
            category: RootCauseCategory::UnsupportedFeatureOrCfg,
            message: message.into(),
            path: None,
            exit_code: None,
            raw_diagnostics: raw,
        }
    }

    pub fn resolution(path: Option<String>, message: impl Into<String>, raw: String) -> Self {
        Self {
            category: RootCauseCategory::WorkspaceResolutionError,
            message: message.into(),
            path,
            exit_code: None,
            raw_diagnostics: raw,
        }
    }

    pub fn with_exit_code(mut self, code: Option<i32>) -> Self {
        self.exit_code = code;
        self
    }
}

impl fmt::Display for WorkspacePrepError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for WorkspacePrepError {}

#[derive(Debug, Clone, Default)]
pub struct WorkspaceBuildOptions<'a> {
    pub package: Option<&'a str>,
    pub features: &'a [String],
    pub no_default_features: bool,
    pub cfg: &'a [String],
    pub require_lockfile: bool,
}

#[derive(Debug, Clone)]
pub struct WorkspacePackageCopy {
    pub package_id: String,
    pub package_name: String,
    pub crate_ident: String,
    pub rel_dir: String,
    pub source_dir: PathBuf,
    pub isolated_dir: PathBuf,
    pub resolved_features: Vec<String>,
    pub has_default_feature: bool,
    pub is_extract_dep: bool,
    pub is_target: bool,
}

#[derive(Debug)]
pub struct IsolatedWorkspace {
    pub _temp: TempDir,
    /// Stable canonical parent directory of the per-run `TempDir` (excluding the random leaf
    /// directory name). Bound into `ExtractCacheKeyInput` so host `TMPDIR` prefix changes
    /// invalidate Layer 1 extraction cache instead of causing cold/warm semantic drift.
    pub temp_parent_dir: PathBuf,
    pub source_workspace_root: PathBuf,
    pub source_crate_dir: PathBuf,
    pub workspace_root: PathBuf,
    pub crate_dir: PathBuf,
    pub crate_rel_dir: String,
    pub crate_name: String,
    pub crate_ident: String,
    pub target_dir: PathBuf,
    pub is_workspace: bool,
    pub manifest_sha256: String,
    pub cargo_lock_sha256: Option<String>,
    pub rust_sources_sha256: BTreeMap<String, String>,
    pub packages: Vec<WorkspacePackageCopy>,
    pub extract_deps: Vec<WorkspacePackageCopy>,
    pub target_resolved_features: Vec<String>,
    pub target_has_default_feature: bool,
    pub resolved_features_by_pkg: BTreeMap<String, Vec<String>>,
    pub validated_cfgs: Vec<String>,
}

struct LocatedWorkspace {
    ws_root: PathBuf,
    is_workspace: bool,
    ws_parsed: Option<toml::Value>,
    target_manifest: PathBuf,
    manifest_sha256: String,
    has_lockfile: bool,
    cargo_lock_sha256: Option<String>,
}

#[derive(Debug, Clone)]
struct MetadataPackage {
    id: String,
    name: String,
    crate_ident: String,
    has_lib_target: bool,
    manifest_path: PathBuf,
    crate_dir: PathBuf,
    rel_dir: String,
    target_src_paths: BTreeSet<PathBuf>,
    resolved_features: Vec<String>,
    resolved_dep_enables: BTreeSet<String>,
}

struct StaticPrecheckResult {
    reachable_dirs: BTreeSet<PathBuf>,
    parsed_manifests: BTreeMap<PathBuf, toml::Value>,
    extra_files_by_dir: BTreeMap<PathBuf, BTreeSet<PathBuf>>,
    #[cfg(test)]
    reachable_scan_counts: BTreeMap<PathBuf, usize>,
}

type ClosureGraph = (
    BTreeSet<String>,
    BTreeMap<String, Vec<String>>,
    BTreeMap<String, Vec<String>>,
);

/// Validate configured Cargo `features` and `--cfg` flags fail-closed before touching Cargo.
pub fn validate_build_flags(
    features: &[String],
    cfgs: &[String],
) -> Result<Vec<String>, WorkspacePrepError> {
    for feat in features {
        validate_feature_name(feat)?;
    }
    let mut validated = Vec::with_capacity(cfgs.len());
    for raw in cfgs {
        validated.push(validate_cfg_flag(raw)?);
    }
    Ok(validated)
}

fn validate_feature_name(feat: &str) -> Result<(), WorkspacePrepError> {
    let f = feat.trim();
    if f.is_empty() || f != feat || f.starts_with('-') || f.contains("..") {
        let msg = format!("invalid or unsupported Cargo feature name `{feat}`");
        return Err(WorkspacePrepError::unsupported_flag(msg.clone(), msg));
    }
    let ok = f
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'/' | b'.' | b'+'));
    if !ok {
        let msg = format!("unsupported character in Cargo feature name `{feat}`");
        return Err(WorkspacePrepError::unsupported_flag(msg.clone(), msg));
    }
    Ok(())
}

fn validate_cfg_flag(raw: &str) -> Result<String, WorkspacePrepError> {
    let s = raw.trim();
    if s.is_empty() || s != raw || s.starts_with('-') {
        let msg = format!("invalid or unsupported `--cfg` expression `{raw}`");
        return Err(WorkspacePrepError::unsupported_flag(msg.clone(), msg));
    }
    if let Some((k, v)) = s.split_once('=') {
        validate_cfg_key_value(k, v, raw)?;
        return Ok(s.to_string());
    }
    validate_cfg_ident(s, raw)?;
    Ok(s.to_string())
}

fn validate_cfg_key_value(k: &str, v: &str, raw: &str) -> Result<(), WorkspacePrepError> {
    validate_cfg_ident(k, raw)?;
    let inner = v
        .strip_prefix('"')
        .and_then(|rest| rest.strip_suffix('"'))
        .ok_or_else(|| {
            let msg =
                format!("unsupported `--cfg` value syntax `{raw}` (expected `key=\"value\"`)");
            WorkspacePrepError::unsupported_flag(msg.clone(), msg)
        })?;
    let val_ok = inner
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'/' | b':'));
    if !val_ok {
        let msg = format!("unsupported character in `--cfg` value `{raw}`");
        return Err(WorkspacePrepError::unsupported_flag(msg.clone(), msg));
    }
    Ok(())
}

fn validate_cfg_ident(ident: &str, full: &str) -> Result<(), WorkspacePrepError> {
    let mut bytes = ident.bytes();
    let Some(first) = bytes.next() else {
        let msg = format!("empty `--cfg` identifier in `{full}`");
        return Err(WorkspacePrepError::unsupported_flag(msg.clone(), msg));
    };
    let head_ok = first.is_ascii_alphabetic() || first == b'_';
    let tail_ok = bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_');
    if !head_ok || !tail_ok {
        let msg = format!("invalid `--cfg` identifier `{ident}` in `{full}`");
        return Err(WorkspacePrepError::unsupported_flag(msg.clone(), msg));
    }
    if FORBIDDEN_CFG_KEYS.contains(&ident) {
        let msg = format!("disallowed reserved `--cfg` key `{ident}` in `{full}`");
        return Err(WorkspacePrepError::unsupported_flag(msg.clone(), msg));
    }
    Ok(())
}

/// Safely hash a manifest file only after verifying it does not traverse an escaping symlink.
pub fn safe_manifest_sha256(manifest_path: &Path) -> Result<String, WorkspacePrepError> {
    let canon = precheck_raw_manifest_entry_before_read(manifest_path)?;
    let bytes = fs::read(&canon).map_err(|e| {
        let msg = format!("failed to read manifest {}: {e}", canon.display());
        WorkspacePrepError::missing_dep(canon.display().to_string(), msg)
    })?;
    Ok(sha256_bytes(&bytes))
}

/// Prepare a fail-closed isolated workspace closure for `manifest_path`:
/// 1. Validates build flags (`features`, `cfg`).
/// 2. Statically pre-checks workspace boundary, symlinks, members, `exclude`, `[patch]`/`[replace]`,
///    `[workspace.dependencies]`, non-virtual root package, `build.rs`, `#[path]`, and all reachable
///    `path` dependencies (including static cycle detection) BEFORE invoking `cargo metadata`
///    (zero reads outside `ws_root`).
/// 3. Runs offline `cargo metadata` (`--locked` when `Cargo.lock` exists) to resolve the exact
///    transitive normal + build dependency closure and per-package feature sets, rejecting divergent
///    normal vs build-dependency feature sets on shared packages.
/// 4. Copies ONLY the validated closure into an isolated `TempDir`, hashes original closure
///    sources/manifests/build scripts and `Cargo.lock` (propagating all read errors), and applies
///    isolated feature activation.
pub fn prepare_isolated_workspace(
    manifest_path: &Path,
    opts: &WorkspaceBuildOptions<'_>,
    cargo_bin: &Path,
    base_env: &BTreeMap<String, String>,
) -> Result<IsolatedWorkspace, WorkspacePrepError> {
    let validated_cfgs = validate_build_flags(opts.features, opts.cfg)?;
    let located = locate_workspace_and_target(manifest_path, opts.package)?;
    let static_res = static_precheck_workspace(&located)?;
    ensure_lockfile_if_required(&located, opts.require_lockfile)?;

    let (temp, temp_parent_dir) = create_isolated_temp_dir_in(&std::env::temp_dir())?;
    let target_dir = temp.path().join("target");
    let ws_dest = temp.path().join("ws");

    let meta_json = run_offline_metadata(&OfflineMetadataRequest {
        located: &located,
        static_crates: &static_res.reachable_dirs,
        opts,
        cargo_bin,
        base_env,
        temp_root: temp.path(),
        target_dir: &target_dir,
    })?;

    materialize_isolated_workspace(MaterializeWorkspaceArgs {
        temp,
        temp_parent_dir,
        ws_dest,
        target_dir,
        located,
        static_res,
        meta_json: &meta_json,
        opts,
        validated_cfgs,
    })
}

fn ensure_lockfile_if_required(
    located: &LocatedWorkspace,
    require_lockfile: bool,
) -> Result<(), WorkspacePrepError> {
    if require_lockfile && !located.has_lockfile {
        let lock_path = located.ws_root.join("Cargo.lock");
        let msg = format!(
            "`require_lockfile` is enabled but Cargo.lock is missing at {}",
            lock_path.display()
        );
        return Err(WorkspacePrepError::lockfile(
            Some(lock_path.display().to_string()),
            msg.clone(),
            msg,
        ));
    }
    Ok(())
}

struct MaterializeWorkspaceArgs<'a> {
    temp: TempDir,
    temp_parent_dir: PathBuf,
    ws_dest: PathBuf,
    target_dir: PathBuf,
    located: LocatedWorkspace,
    static_res: StaticPrecheckResult,
    meta_json: &'a (Value, PathBuf),
    opts: &'a WorkspaceBuildOptions<'a>,
    validated_cfgs: Vec<String>,
}

fn materialize_isolated_workspace(
    args: MaterializeWorkspaceArgs<'_>,
) -> Result<IsolatedWorkspace, WorkspacePrepError> {
    let MaterializeWorkspaceArgs {
        temp,
        temp_parent_dir,
        ws_dest,
        target_dir,
        located,
        static_res,
        meta_json,
        opts,
        validated_cfgs,
    } = args;
    let (all_pkgs, extract_dep_ids, target_id) =
        resolve_metadata_closure(&located, meta_json, &static_res.parsed_manifests, opts)?;
    let mut extra_files_by_dir = static_res.extra_files_by_dir;
    refine_extra_files_with_metadata_targets(&located, &all_pkgs, &mut extra_files_by_dir)?;
    copy_closure_into_dest(&located, &all_pkgs, &extra_files_by_dir, &ws_dest)?;
    let rust_sources_sha256 =
        collect_closure_digests(&located, &all_pkgs, &extra_files_by_dir, &ws_dest)?;
    let pkg_copies = build_package_copies(&all_pkgs, &extract_dep_ids, &target_id, &ws_dest)?;
    apply_isolated_feature_activation(&located, &all_pkgs, &ws_dest, opts)?;

    finalize_isolated_workspace(FinalizeWorkspaceInput {
        temp,
        temp_parent_dir,
        ws_dest,
        target_dir,
        located,
        pkg_copies,
        extract_dep_ids,
        rust_sources_sha256,
        validated_cfgs,
    })
}

/// Canonicalize the stable temporary parent directory BEFORE creating the per-run random
/// `TempDir` via `tempdir_in(&canonical_parent)`. This ensures `isolated.temp_parent_dir`
/// (bound into `ExtractCacheKey`), `isolated._temp.path()`, and every derived isolated
/// subprocess env path (`HOME`/`TMPDIR`/`XDG_*`/`CARGO_HOME`) share the exact same
/// canonical parent representation even when host `TMPDIR` uses non-canonical spellings
/// (e.g. `/tmp/./g4-b`) or symlinks.
pub(crate) fn create_isolated_temp_dir_in(
    raw_parent: &Path,
) -> Result<(TempDir, PathBuf), WorkspacePrepError> {
    let canonical_parent = fs::canonicalize(raw_parent).map_err(|e| {
        let msg = format!(
            "failed to canonicalize isolated temp parent {}: {e}",
            raw_parent.display()
        );
        WorkspacePrepError::resolution(None, msg.clone(), msg)
    })?;
    let temp = tempfile::Builder::new()
        .prefix("hg-rust-lean-")
        .tempdir_in(&canonical_parent)
        .map_err(|e| {
            let msg = format!(
                "failed to create isolated temp directory in {}: {e}",
                canonical_parent.display()
            );
            WorkspacePrepError::resolution(None, msg.clone(), msg)
        })?;
    Ok((temp, canonical_parent))
}

struct FinalizeWorkspaceInput {
    temp: TempDir,
    temp_parent_dir: PathBuf,
    ws_dest: PathBuf,
    target_dir: PathBuf,
    located: LocatedWorkspace,
    pkg_copies: Vec<WorkspacePackageCopy>,
    extract_dep_ids: Vec<String>,
    rust_sources_sha256: BTreeMap<String, String>,
    validated_cfgs: Vec<String>,
}

fn finalize_isolated_workspace(
    input: FinalizeWorkspaceInput,
) -> Result<IsolatedWorkspace, WorkspacePrepError> {
    let FinalizeWorkspaceInput {
        temp,
        temp_parent_dir,
        ws_dest,
        target_dir,
        located,
        pkg_copies,
        extract_dep_ids,
        rust_sources_sha256,
        validated_cfgs,
    } = input;
    let target_pkg = pkg_copies
        .iter()
        .find(|p| p.is_target)
        .ok_or_else(|| {
            let msg = "internal error: target package missing from resolved closure".to_string();
            WorkspacePrepError::resolution(None, msg.clone(), msg)
        })?
        .clone();
    let by_id: BTreeMap<&str, &WorkspacePackageCopy> = pkg_copies
        .iter()
        .map(|p| (p.package_id.as_str(), p))
        .collect();
    let extract_deps: Vec<WorkspacePackageCopy> = extract_dep_ids
        .iter()
        .filter_map(|id| by_id.get(id.as_str()).map(|p| (*p).clone()))
        .collect();
    let resolved_features_by_pkg: BTreeMap<String, Vec<String>> = pkg_copies
        .iter()
        .map(|p| (p.package_name.clone(), p.resolved_features.clone()))
        .collect();

    Ok(IsolatedWorkspace {
        _temp: temp,
        temp_parent_dir,
        source_workspace_root: located.ws_root,
        source_crate_dir: target_pkg.source_dir,
        workspace_root: ws_dest,
        crate_dir: target_pkg.isolated_dir,
        crate_rel_dir: target_pkg.rel_dir,
        crate_name: target_pkg.package_name,
        crate_ident: target_pkg.crate_ident,
        target_dir,
        is_workspace: located.is_workspace,
        manifest_sha256: located.manifest_sha256,
        cargo_lock_sha256: located.cargo_lock_sha256,
        rust_sources_sha256,
        packages: pkg_copies,
        extract_deps,
        target_resolved_features: target_pkg.resolved_features,
        target_has_default_feature: target_pkg.has_default_feature,
        resolved_features_by_pkg,
        validated_cfgs,
    })
}

mod manifest;
use manifest::*;
mod members;
use members::*;
mod precheck;
#[cfg(test)]
pub(crate) use precheck::precheck_workspace_reachable_scan_counts;
use precheck::*;
mod mod_scan;
use mod_scan::*;
mod path_walker;
use path_walker::*;
mod path_attrs;
pub(crate) use path_attrs::*;
mod metadata;
use metadata::*;
mod features;
use features::*;
mod copy;
use copy::*;
mod paths;
use paths::*;
#[cfg(test)]
mod tests;
