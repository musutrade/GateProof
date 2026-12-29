use crate::cli::VerificationMode;
use crate::diagnostics::{
    classify_lean_diagnostics, DiagnosticStage, RootCauseCategory, StructuredDiagnostic,
};
use crate::extract::DEFAULT_PRELUDE;
use crate::process::{run_with_timeout, CommandOutput};
use crate::toolchain::ToolStatus;
use anyhow::{bail, Context, Result};
use clap::ValueEnum;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

pub const RUNTIME_MANIFEST_SCHEMA: &str = "gateprobes-lean-runtime/v1";
pub const TOOL_LOCK_SCHEMA: &str = "gateprobes-tool-lock/v1";
const PROBE_TIMEOUT_SECS: u64 = 60;

pub const NATIVE_CLAMP_ADAPTER_ID: &str = "core_cmp_ord_clamp_i64_u32_v1";
pub const TRUSTED_NATIVE_CLAMP_RUNTIME_MANIFEST_SHA256: &str =
    "862aa8d5952c4fbc2560d2326be629b96f88ff206f9cd7418d54b3151cff8571";
pub const TRUSTED_NATIVE_CLAMP_RUNTIME_BUNDLE_SHA256: &str =
    "ce0625e1847eab76e363148ebd73828e147ee21a633bb6ce7da1cc23cda6f960";
const TRUSTED_NATIVE_CLAMP_LEAN_VERSION: &str = "4.36.0";
const TRUSTED_NATIVE_CLAMP_AENEAS_REV: &str = "cfd79c8dfbf5c40cce1fb0bcf0cd0698ba648139";
const TRUSTED_NATIVE_CLAMP_HAX_LEAN_REV: &str = "4ab7afa35b8f0e0d7902d7c660875d93af4ad88e";

pub const NATIVE_CLAMP_ADAPTER_LEAN: &str = "\
-- GateProbes audited restricted adapter: core_cmp_ord_clamp_i64_u32_v1
inductive GateProbesCompat.NativeClamp.ClampScope : {T : Type} → CoreModels.core.cmp.Ord T → Prop where
  | i64 : GateProbesCompat.NativeClamp.ClampScope CoreModels.core.I64.Insts.CoreCmpOrd
  | u32 : GateProbesCompat.NativeClamp.ClampScope CoreModels.core.U32.Insts.CoreCmpOrd
attribute [class] GateProbesCompat.NativeClamp.ClampScope
attribute [instance] GateProbesCompat.NativeClamp.ClampScope.i64 GateProbesCompat.NativeClamp.ClampScope.u32

abbrev CoreModels.core.cmp.Ord.clamp {T : Type} (o : CoreModels.core.cmp.Ord T)
    [GateProbesCompat.NativeClamp.ClampScope o] :=
  CoreModels.core.cmp.clamp o
";

pub const NATIVE_CLAMP_ADAPTER_SHA256: &str =
    "8fa2edbe832ca28420c69ffc9576b049cd3e2ed6bc14eeb777b48e1bea3bf549";

pub fn native_clamp_adapter_sha256() -> String {
    sha256_bytes(NATIVE_CLAMP_ADAPTER_LEAN.as_bytes())
}

pub const AENEAS_CORE_PRELUDE: &str = "\
import Aeneas
import CoreModels
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
";

#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, ValueEnum, Serialize, Deserialize,
)]
#[serde(rename_all = "snake_case")]
pub enum RuntimeProfile {
    #[default]
    #[value(name = "minimal_prelude", alias = "minimal-prelude")]
    MinimalPrelude,
    #[value(name = "aeneas_core", alias = "aeneas-core")]
    AeneasCore,
}

impl RuntimeProfile {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::MinimalPrelude => "minimal_prelude",
            Self::AeneasCore => "aeneas_core",
        }
    }

    pub fn default_required_modules(self) -> Vec<String> {
        match self {
            Self::MinimalPrelude => vec!["Std".to_string()],
            Self::AeneasCore => vec!["Aeneas".to_string(), "CoreModels".to_string()],
        }
    }

    pub fn default_required_packages(self) -> Vec<String> {
        match self {
            Self::MinimalPrelude => Vec::new(),
            Self::AeneasCore => vec![
                "aeneas".to_string(),
                "hax-lean".to_string(),
                "mathlib".to_string(),
                "batteries".to_string(),
                "aesop".to_string(),
                "Qq".to_string(),
            ],
        }
    }

    pub fn builtin_prelude(self) -> &'static str {
        match self {
            Self::MinimalPrelude => DEFAULT_PRELUDE,
            Self::AeneasCore => AENEAS_CORE_PRELUDE,
        }
    }
}

impl fmt::Display for RuntimeProfile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RuntimeConfig {
    pub profile: Option<RuntimeProfile>,
    pub bundle_dir: Option<PathBuf>,
    pub manifest: Option<PathBuf>,
    pub manifest_sha256: Option<String>,
    pub bundle_sha256: Option<String>,
    pub lean_version: Option<String>,
    pub aeneas_version: Option<String>,
    pub hax_lean_version: Option<String>,
    #[serde(default)]
    pub required_modules: Vec<String>,
    #[serde(default)]
    pub required_packages: Vec<String>,
    #[serde(default)]
    pub required_symbols: Vec<String>,
    pub tool_lock: Option<PathBuf>,
    #[serde(default)]
    pub native_clamp_adapter: bool,
    pub native_clamp_adapter_sha256: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedRuntimeConfig {
    pub profile: RuntimeProfile,
    pub bundle_dir: Option<PathBuf>,
    pub manifest_path: Option<PathBuf>,
    pub pinned_manifest_sha256: Option<String>,
    pub pinned_bundle_sha256: Option<String>,
    pub pinned_lean_version: Option<String>,
    pub pinned_aeneas_version: Option<String>,
    pub pinned_hax_lean_version: Option<String>,
    pub required_modules: Vec<String>,
    pub required_packages: Vec<String>,
    pub required_symbols: Vec<String>,
    pub tool_lock_path: Option<PathBuf>,
    pub tool_lock_sha256: Option<String>,
    pub native_clamp_adapter: bool,
    pub native_clamp_adapter_sha256: Option<String>,
}

impl Default for ResolvedRuntimeConfig {
    fn default() -> Self {
        Self::for_profile(RuntimeProfile::MinimalPrelude)
    }
}

impl ResolvedRuntimeConfig {
    pub fn for_profile(profile: RuntimeProfile) -> Self {
        Self {
            profile,
            bundle_dir: None,
            manifest_path: None,
            pinned_manifest_sha256: None,
            pinned_bundle_sha256: None,
            pinned_lean_version: None,
            pinned_aeneas_version: None,
            pinned_hax_lean_version: None,
            required_modules: profile.default_required_modules(),
            required_packages: profile.default_required_packages(),
            required_symbols: Vec::new(),
            tool_lock_path: None,
            tool_lock_sha256: None,
            native_clamp_adapter: false,
            native_clamp_adapter_sha256: None,
        }
    }
}

#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ToolLockEntry {
    #[serde(default)]
    pub version: Option<String>,
    pub sha256: String,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ToolLockFile {
    pub schema: String,
    pub tools: BTreeMap<String, ToolLockEntry>,
}

#[derive(Debug, Clone, Deserialize)]
struct FrozenToolPin {
    version: String,
    #[serde(default)]
    commit: Option<String>,
}

#[derive(Debug, Clone, Deserialize)]
struct FrozenPackagePin {
    #[allow(dead_code)]
    #[serde(default)]
    url: Option<String>,
    #[serde(default)]
    rev: Option<String>,
    #[serde(default)]
    version: Option<String>,
}

#[derive(Debug, Clone, Deserialize)]
struct FrozenRuntimeManifest {
    schema: String,
    profile: RuntimeProfile,
    lib_dir: String,
    lean: FrozenToolPin,
    lake: FrozenToolPin,
    packages: BTreeMap<String, FrozenPackagePin>,
    files_sha256: String,
    bundle_sha256: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct RuntimeProbeReport {
    pub profile: RuntimeProfile,
    pub healthy: bool,
    pub offline_only: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub manifest_schema: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bundle_dir: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub manifest_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub manifest_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bundle_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tool_lock_sha256: Option<String>,
    #[serde(default)]
    pub native_clamp_adapter_enabled: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub native_clamp_adapter_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub native_clamp_adapter_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub verified_file_count: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bundle_digest_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_toolchain: Option<String>,
    #[serde(default)]
    pub declared_packages: BTreeMap<String, String>,
    #[serde(default)]
    pub missing_packages: Vec<String>,
    #[serde(default)]
    pub missing_modules: Vec<String>,
    #[serde(default)]
    pub probed_modules: BTreeMap<String, bool>,
    #[serde(default)]
    pub probed_symbols: BTreeMap<String, bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub import_probe_exit_code: Option<i32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub import_probe_diagnostic: Option<String>,
    #[serde(default)]
    pub errors: Vec<String>,
    #[serde(default)]
    pub diagnostics: Vec<StructuredDiagnostic>,
}

#[derive(Debug, Clone)]
pub struct DiscoveredPackageDir {
    pub name: String,
    pub src_dir: PathBuf,
    pub config_file: String,
    pub manifest_file: String,
    pub inherited: bool,
    pub lib_lean_dir: Option<PathBuf>,
}

#[derive(Debug, Clone)]
pub struct RuntimeBundleInspection {
    pub report: RuntimeProbeReport,
    pub lean_path_entries: Vec<PathBuf>,
    pub package_dirs: Vec<DiscoveredPackageDir>,
    pub flat_lib_dir: Option<PathBuf>,
    pub bundle_root: Option<PathBuf>,
    pub runtime_lib_rel: Option<String>,
}

#[derive(Debug, Clone)]
pub struct SandboxSpec<'a> {
    pub bwrap: &'a Path,
    pub lean_sysroot: &'a Path,
    pub runtime_root: Option<&'a Path>,
    pub runtime_lib_rel: Option<&'a str>,
    pub work_dir: &'a Path,
    pub extra_lean_paths: &'a [String],
    pub timeout_secs: u64,
}

#[derive(Debug, Clone, Default)]
pub struct HostToolVersions<'a> {
    pub lean_version: Option<&'a str>,
    pub lake_version: Option<&'a str>,
}

pub fn resolve_runtime_config(
    base_dir: &Path,
    lean_profile: Option<RuntimeProfile>,
    raw: &RuntimeConfig,
    cli_profile: Option<RuntimeProfile>,
    cli_bundle: Option<&Path>,
) -> Result<ResolvedRuntimeConfig> {
    if let (Some(a), Some(b)) = (lean_profile, raw.profile) {
        if a != b {
            bail!(
                "conflicting runtime profiles: `[lean].runtime_profile = \"{a}\"` vs `[runtime].profile = \"{b}\"`"
            );
        }
    }
    let configured_profile = lean_profile.or(raw.profile).unwrap_or_default();
    let profile = cli_profile.unwrap_or(configured_profile);
    let bundle_dir = resolve_bundle_override(base_dir, raw.bundle_dir.as_deref(), cli_bundle);
    let manifest_path = raw
        .manifest
        .as_deref()
        .map(|p| resolve_relative(base_dir, p));
    let (tool_lock_path, tool_lock_sha256) = resolve_tool_lock(base_dir, raw.tool_lock.as_deref())?;
    if !raw.native_clamp_adapter && raw.native_clamp_adapter_sha256.is_some() {
        bail!(
            "`[runtime].native_clamp_adapter_sha256` cannot be set when `native_clamp_adapter = false`"
        );
    }
    let required_modules = merge_unique(&profile.default_required_modules(), &raw.required_modules);
    let required_packages =
        merge_unique(&profile.default_required_packages(), &raw.required_packages);

    Ok(ResolvedRuntimeConfig {
        profile,
        bundle_dir,
        manifest_path,
        pinned_manifest_sha256: raw.manifest_sha256.clone(),
        pinned_bundle_sha256: raw.bundle_sha256.clone(),
        pinned_lean_version: raw.lean_version.clone(),
        pinned_aeneas_version: raw.aeneas_version.clone(),
        pinned_hax_lean_version: raw.hax_lean_version.clone(),
        required_modules,
        required_packages,
        required_symbols: raw.required_symbols.clone(),
        tool_lock_path,
        tool_lock_sha256,
        native_clamp_adapter: raw.native_clamp_adapter,
        native_clamp_adapter_sha256: raw.native_clamp_adapter_sha256.clone(),
    })
}

fn merge_unique(mandatory: &[String], extra: &[String]) -> Vec<String> {
    let mut merged = Vec::new();
    for item in mandatory.iter().chain(extra.iter()) {
        if !item.trim().is_empty() && !merged.contains(item) {
            merged.push(item.clone());
        }
    }
    merged
}

fn resolve_bundle_override(
    base_dir: &Path,
    cfg_dir: Option<&Path>,
    cli_dir: Option<&Path>,
) -> Option<PathBuf> {
    if let Some(p) = cli_dir {
        return Some(p.to_path_buf());
    }
    cfg_dir.map(|p| resolve_relative(base_dir, p))
}

fn resolve_tool_lock(
    base_dir: &Path,
    rel: Option<&Path>,
) -> Result<(Option<PathBuf>, Option<String>)> {
    let Some(path) = rel else {
        return Ok((None, None));
    };
    let abs = resolve_relative(base_dir, path);
    let bytes = fs::read(&abs)
        .with_context(|| format!("failed to read runtime tool_lock {}", abs.display()))?;
    Ok((Some(abs), Some(sha256_bytes(&bytes))))
}

fn resolve_relative(base: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        base.join(path)
    }
}

pub struct RuntimeProbeContext<'a> {
    pub lean_bin: Option<&'a Path>,
    pub bwrap_bin: Option<&'a Path>,
    pub env_map: &'a BTreeMap<String, String>,
    pub tools_dir: Option<&'a Path>,
    pub host_versions: &'a HostToolVersions<'a>,
    pub mode: VerificationMode,
    pub probed_tools: &'a [ToolStatus],
}

/// Inspect and actively probe the requested runtime profile strictly offline.
/// Supports the frozen `gateprobes-lean-runtime/v1` bundle layout (`runtime-manifest.json` +
/// `files.sha256` + `lib/lean` + `manifests`) as well as diagnosing legacy incomplete Aeneas
/// backend directories fail-closed. Never falls back from `aeneas_core` to `minimal_prelude`.
pub fn inspect_and_probe_runtime(
    cfg: &ResolvedRuntimeConfig,
    ctx: &RuntimeProbeContext<'_>,
) -> RuntimeBundleInspection {
    let mut insp = match cfg.profile {
        RuntimeProfile::MinimalPrelude => inspect_minimal_prelude(cfg, ctx.lean_bin, ctx.env_map),
        RuntimeProfile::AeneasCore => inspect_aeneas_core(
            cfg,
            ctx.lean_bin,
            ctx.bwrap_bin,
            ctx.env_map,
            ctx.tools_dir,
            ctx.host_versions,
        ),
    };
    insp.report.tool_lock_sha256 = cfg.tool_lock_sha256.clone();
    if let Some(lock_path) = &cfg.tool_lock_path {
        verify_tool_lock_against_tools(
            lock_path,
            ctx.probed_tools,
            ctx.mode,
            cfg.profile,
            &mut insp.report.errors,
            &mut insp.report.diagnostics,
        );
        insp.report.healthy = insp.report.errors.is_empty();
    }
    insp
}

mod bundle;
use bundle::*;
mod manifest;
use manifest::*;
mod sandbox;
pub use sandbox::*;

#[cfg(test)]
mod tests;
