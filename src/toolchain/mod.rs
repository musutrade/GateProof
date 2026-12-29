use crate::cli::{DoctorArgs, OutputFormat, ToolchainArgs, VerificationMode};
use crate::diagnostics::{DiagnosticStage, RootCauseCategory, StructuredDiagnostic};
use crate::process::run_with_timeout;
use crate::runtime::{
    inspect_and_probe_runtime, HostToolVersions, ResolvedRuntimeConfig, RuntimeBundleInspection,
    RuntimeProbeReport, RuntimeProfile,
};
use anyhow::Result;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

const DOCTOR_TIMEOUT_SECS: u64 = 60;

#[derive(Debug, Clone)]
pub struct ResolvedToolchain {
    pub tools_dir: Option<PathBuf>,
    pub runtime_bundle: Option<PathBuf>,
    pub tool_lock: Option<PathBuf>,
    pub cache_dir: Option<PathBuf>,
    pub cargo: Option<PathBuf>,
    pub rustc: Option<PathBuf>,
    pub cargo_hax: Option<PathBuf>,
    pub charon: Option<PathBuf>,
    pub aeneas: Option<PathBuf>,
    pub lean: Option<PathBuf>,
    pub lake: Option<PathBuf>,
    pub bwrap: Option<PathBuf>,
    pub nanoda: Option<PathBuf>,
    pub env: BTreeMap<String, String>,
    /// Minimal deterministic base env for isolated `cargo metadata` / `cargo hax` subprocesses.
    /// Excludes host `HOME`, `XDG_DATA_HOME`, `XDG_CACHE_HOME`, and arbitrary `PATH` entries.
    pub cargo_env: BTreeMap<String, String>,
    /// Conflicts detected between explicit/probed `cargo`/`rustc` binaries and `RUSTUP_TOOLCHAIN`
    /// or isolated `PATH` resolution. Any entry causes Fail-Closed rejection before extraction.
    pub conflicts: Vec<(String, String)>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ToolStatus {
    pub name: String,
    pub found: bool,
    pub path: Option<String>,
    pub version: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sha256: Option<String>,
    pub error: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorReport {
    pub schema: String,
    pub mode: VerificationMode,
    pub runtime_profile: RuntimeProfile,
    pub healthy: bool,
    pub toolchain_digest_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tool_lock_sha256: Option<String>,
    pub tools: Vec<ToolStatus>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub runtime: Option<RuntimeProbeReport>,
}

pub fn discover_toolchain(args: &ToolchainArgs) -> ResolvedToolchain {
    let search_dirs = build_search_dirs(args);
    let rustup_home = resolve_rustup_home(args);
    let rustup_tc = env::var("RUSTUP_TOOLCHAIN").ok().filter(|s| !s.is_empty());
    let tc_bin_dir = resolve_rustup_toolchain_bin(rustup_home.as_deref(), rustup_tc.as_deref());

    let cargo = resolve_unified_rust_tool(
        args.cargo.as_deref(),
        "cargo",
        tc_bin_dir.as_deref(),
        &search_dirs,
    );
    let rustc = resolve_unified_rust_tool(
        args.rustc.as_deref(),
        "rustc",
        tc_bin_dir.as_deref(),
        &search_dirs,
    );
    let cargo_hax = resolve_binary(args.cargo_hax.as_deref(), "cargo-hax", &search_dirs);
    let lean = resolve_binary(args.lean.as_deref(), "lean", &search_dirs);
    let lake = resolve_binary(args.lake.as_deref(), "lake", &search_dirs);
    let bwrap = resolve_binary(args.bwrap.as_deref(), "bwrap", &search_dirs);
    let nanoda = resolve_binary(args.nanoda.as_deref(), "nanoda_bin", &search_dirs);

    let env = build_process_env(args, &search_dirs, cargo_hax.as_deref(), bwrap.as_deref());
    let cache_home = env.get("XDG_CACHE_HOME").map(PathBuf::from);
    let aeneas = discover_hax_cached_tool(cache_home.as_deref(), "aeneas", "aeneas")
        .or_else(|| resolve_binary(None, "aeneas", &search_dirs));
    let charon = discover_hax_cached_tool(cache_home.as_deref(), "aeneas", "charon")
        .or_else(|| discover_hax_cached_tool(cache_home.as_deref(), "charon", "charon"))
        .or_else(|| resolve_binary(None, "charon", &search_dirs));
    let (cargo_env, conflicts) = build_isolated_cargo_base_env(&IsolatedCargoEnvInput {
        args,
        search_dirs: &search_dirs,
        rustup_home: rustup_home.as_deref(),
        rustup_tc: rustup_tc.as_deref(),
        tc_bin_dir: tc_bin_dir.as_deref(),
        cargo: cargo.as_deref(),
        rustc: rustc.as_deref(),
        cargo_hax: cargo_hax.as_deref(),
        charon: charon.as_deref(),
        aeneas: aeneas.as_deref(),
        cache_home: cache_home.as_deref(),
    });

    ResolvedToolchain {
        tools_dir: args.tools_dir.clone(),
        runtime_bundle: args.runtime_bundle.clone(),
        tool_lock: args.tool_lock.clone(),
        cache_dir: args.cache_dir.clone(),
        cargo,
        rustc,
        cargo_hax,
        charon,
        aeneas,
        lean,
        lake,
        bwrap,
        nanoda,
        env,
        cargo_env,
        conflicts,
    }
}

fn resolve_unified_rust_tool(
    explicit: Option<&Path>,
    name: &str,
    tc_bin_dir: Option<&Path>,
    search_dirs: &[PathBuf],
) -> Option<PathBuf> {
    if explicit.is_some() {
        return resolve_binary(explicit, name, search_dirs);
    }
    if let Some(cand) = tc_bin_dir
        .map(|d| d.join(name))
        .filter(|p| is_executable_file(p))
    {
        return Some(cand);
    }
    resolve_binary(None, name, search_dirs)
}

struct IsolatedCargoEnvInput<'a> {
    args: &'a ToolchainArgs,
    search_dirs: &'a [PathBuf],
    rustup_home: Option<&'a Path>,
    rustup_tc: Option<&'a str>,
    tc_bin_dir: Option<&'a Path>,
    cargo: Option<&'a Path>,
    rustc: Option<&'a Path>,
    cargo_hax: Option<&'a Path>,
    charon: Option<&'a Path>,
    aeneas: Option<&'a Path>,
    cache_home: Option<&'a Path>,
}

fn build_isolated_cargo_base_env(
    input: &IsolatedCargoEnvInput<'_>,
) -> (BTreeMap<String, String>, Vec<(String, String)>) {
    let &IsolatedCargoEnvInput {
        args,
        search_dirs,
        rustup_home,
        rustup_tc,
        tc_bin_dir,
        cargo,
        rustc,
        cargo_hax,
        charon,
        aeneas,
        cache_home,
    } = input;
    let mut map = BTreeMap::new();
    let real_rustup = resolve_real_rustup(search_dirs);
    let min_dirs = collect_minimal_cargo_path_dirs(
        cargo_hax,
        cargo,
        rustc,
        real_rustup.as_deref(),
        charon,
        aeneas,
    );
    let conflicts = detect_cargo_rustc_conflicts(
        args,
        cargo,
        rustc,
        rustup_home,
        rustup_tc,
        tc_bin_dir,
        &min_dirs,
    );
    if let Ok(joined) = env::join_paths(&min_dirs) {
        if let Some(s) = joined.to_str() {
            map.insert("PATH".to_string(), s.to_string());
        }
    }
    if let Some(rh) = rustup_home {
        map.insert("RUSTUP_HOME".to_string(), rh.to_string_lossy().into_owned());
    }
    if let Some(tc) = rustup_tc {
        map.insert("RUSTUP_TOOLCHAIN".to_string(), tc.to_string());
    }
    if let Some(tools) = cache_home.map(|c| c.join("hax").join("tools")) {
        if tools.is_dir() {
            map.insert(
                "HAX_TOOLS_DIR".to_string(),
                tools.to_string_lossy().into_owned(),
            );
        }
    }
    (map, conflicts)
}

fn collect_minimal_cargo_path_dirs(
    cargo_hax: Option<&Path>,
    cargo: Option<&Path>,
    rustc: Option<&Path>,
    real_rustup: Option<&Path>,
    charon: Option<&Path>,
    aeneas: Option<&Path>,
) -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    let mut push_unique = |dir: PathBuf| {
        if dir.is_dir() && !dirs.contains(&dir) {
            dirs.push(dir);
        }
    };
    for bin in [cargo_hax, cargo, rustc, real_rustup, charon, aeneas]
        .into_iter()
        .flatten()
    {
        if let Some(p) = bin.parent() {
            push_unique(p.to_path_buf());
        }
    }
    for sys in ["/usr/local/bin", "/usr/bin", "/bin"] {
        push_unique(PathBuf::from(sys));
    }
    dirs
}

fn detect_cargo_rustc_conflicts(
    args: &ToolchainArgs,
    cargo: Option<&Path>,
    rustc: Option<&Path>,
    rustup_home: Option<&Path>,
    rustup_tc: Option<&str>,
    tc_bin_dir: Option<&Path>,
    min_dirs: &[PathBuf],
) -> Vec<(String, String)> {
    let mut conflicts = Vec::new();
    check_explicit_vs_rustup(
        "cargo",
        args.cargo.as_deref(),
        cargo,
        rustup_home,
        rustup_tc,
        tc_bin_dir,
        &mut conflicts,
    );
    check_explicit_vs_rustup(
        "rustc",
        args.rustc.as_deref(),
        rustc,
        rustup_home,
        rustup_tc,
        tc_bin_dir,
        &mut conflicts,
    );
    check_binary_matches_isolated_path("cargo", cargo, min_dirs, &mut conflicts);
    check_binary_matches_isolated_path("rustc", rustc, min_dirs, &mut conflicts);
    conflicts
}

fn check_explicit_vs_rustup(
    tool_name: &str,
    explicit: Option<&Path>,
    resolved: Option<&Path>,
    rustup_home: Option<&Path>,
    rustup_tc: Option<&str>,
    tc_bin_dir: Option<&Path>,
    conflicts: &mut Vec<(String, String)>,
) {
    if explicit.is_none() {
        return;
    }
    let Some(res_bin) = resolved else {
        return;
    };
    let Some(tc) = rustup_tc else {
        return;
    };
    if let Some(tc_dir) = tc_bin_dir {
        let tc_bin = tc_dir.join(tool_name);
        if is_executable_file(&tc_bin) && !same_canonical_path(res_bin, &tc_bin) {
            conflicts.push((
                tool_name.to_string(),
                format!(
                    "explicit `--{tool_name}` ({}) conflicts with RUSTUP_TOOLCHAIN=`{tc}` binary ({})",
                    res_bin.display(),
                    tc_bin.display()
                ),
            ));
        }
    } else if rustup_home.is_some() {
        conflicts.push((
            tool_name.to_string(),
            format!(
                "explicit `--{tool_name}` ({}) cannot be reconciled with unresolved RUSTUP_TOOLCHAIN=`{tc}`",
                res_bin.display()
            ),
        ));
    }
}

fn check_binary_matches_isolated_path(
    tool_name: &str,
    resolved: Option<&Path>,
    min_dirs: &[PathBuf],
    conflicts: &mut Vec<(String, String)>,
) {
    let Some(res_bin) = resolved else {
        return;
    };
    let Some(path_bin) = resolve_binary(None, tool_name, min_dirs) else {
        return;
    };
    if !same_canonical_path(res_bin, &path_bin) {
        conflicts.push((
            tool_name.to_string(),
            format!(
                "resolved `{tool_name}` ({}) conflicts with isolated PATH executable ({})",
                res_bin.display(),
                path_bin.display()
            ),
        ));
    }
}

fn same_canonical_path(a: &Path, b: &Path) -> bool {
    match (fs::canonicalize(a), fs::canonicalize(b)) {
        (Ok(ca), Ok(cb)) => ca == cb,
        _ => a == b,
    }
}

#[cfg(test)]
pub(crate) fn evaluate_cargo_rustc_conflicts_for_test(
    args: &ToolchainArgs,
    rustup_home: Option<&Path>,
    rustup_tc: Option<&str>,
) -> Vec<(String, String)> {
    let search_dirs = build_search_dirs(args);
    let tc_bin_dir = resolve_rustup_toolchain_bin(rustup_home, rustup_tc);
    let cargo = resolve_unified_rust_tool(
        args.cargo.as_deref(),
        "cargo",
        tc_bin_dir.as_deref(),
        &search_dirs,
    );
    let rustc = resolve_unified_rust_tool(
        args.rustc.as_deref(),
        "rustc",
        tc_bin_dir.as_deref(),
        &search_dirs,
    );
    let real_rustup = resolve_real_rustup(&search_dirs);
    let min_dirs = collect_minimal_cargo_path_dirs(
        None,
        cargo.as_deref(),
        rustc.as_deref(),
        real_rustup.as_deref(),
        None,
        None,
    );
    detect_cargo_rustc_conflicts(
        args,
        cargo.as_deref(),
        rustc.as_deref(),
        rustup_home,
        rustup_tc,
        tc_bin_dir.as_deref(),
        &min_dirs,
    )
}

fn resolve_rustup_toolchain_bin(
    rustup_home: Option<&Path>,
    rustup_tc: Option<&str>,
) -> Option<PathBuf> {
    let tc_root = rustup_home?.join("toolchains");
    let prefix = rustup_tc?;
    let exact = tc_root.join(prefix).join("bin");
    if exact.join("cargo").is_file() && exact.join("rustc").is_file() {
        return Some(exact);
    }
    let mut matches: Vec<PathBuf> = fs::read_dir(&tc_root)
        .ok()?
        .flatten()
        .filter_map(|e| toolchain_entry_bin_if_matches(&e, prefix))
        .collect();
    matches.sort();
    (matches.len() == 1).then(|| matches.remove(0))
}

fn toolchain_entry_bin_if_matches(entry: &fs::DirEntry, prefix: &str) -> Option<PathBuf> {
    let name = entry.file_name().into_string().ok()?;
    let matches_prefix = name == prefix || name.starts_with(&format!("{prefix}-"));
    if !matches_prefix {
        return None;
    }
    let bin = entry.path().join("bin");
    (is_executable_file(&bin.join("cargo")) && is_executable_file(&bin.join("rustc")))
        .then_some(bin)
}

fn resolve_real_rustup(search_dirs: &[PathBuf]) -> Option<PathBuf> {
    let mut fallback: Option<PathBuf> = None;
    for dir in search_dirs {
        let cand = dir.join("rustup");
        if !is_executable_file(&cand) {
            continue;
        }
        if !is_script_wrapper(&cand) {
            return Some(cand);
        }
        if fallback.is_none() {
            fallback = Some(cand);
        }
    }
    fallback
}

fn is_script_wrapper(path: &Path) -> bool {
    let Ok(mut f) = fs::File::open(path) else {
        return false;
    };
    let mut magic = [0u8; 2];
    f.read_exact(&mut magic).is_ok() && magic == *b"#!"
}

fn discover_hax_cached_tool(
    cache_home: Option<&Path>,
    subdir: &str,
    bin_name: &str,
) -> Option<PathBuf> {
    let root = cache_home?.join("hax/tools").join(subdir);
    let entries = fs::read_dir(&root).ok()?;
    let mut found: Vec<PathBuf> = entries
        .flatten()
        .map(|e| e.path().join(bin_name))
        .filter(|p| is_executable_file(p))
        .collect();
    found.sort();
    found.pop()
}

fn build_search_dirs(args: &ToolchainArgs) -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Some(root) = &args.tools_dir {
        collect_tools_dir_bins(root, &mut dirs);
    }
    if let Some(path_os) = env::var_os("PATH") {
        dirs.extend(env::split_paths(&path_os));
    }
    dirs
}

mod probe;
pub use probe::*;

#[cfg(test)]
mod tests;
