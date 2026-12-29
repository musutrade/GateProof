use super::*;

pub(super) fn collect_tools_dir_bins(root: &Path, dirs: &mut Vec<PathBuf>) {
    if !root.is_dir() {
        return;
    }
    dirs.push(root.to_path_buf());
    let bin = root.join("bin");
    if bin.is_dir() {
        dirs.push(bin);
    }
    let mut lean_bins = find_lean_subdirs(root);
    lean_bins.sort();
    lean_bins.reverse();
    dirs.extend(lean_bins);
}

pub(super) fn find_lean_subdirs(root: &Path) -> Vec<PathBuf> {
    let Ok(entries) = fs::read_dir(root) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else {
            continue;
        };
        if name_str.starts_with("lean") {
            let bin = entry.path().join("bin");
            if bin.is_dir() {
                found.push(bin);
            }
        }
    }
    found
}

pub(super) fn resolve_binary(
    explicit: Option<&Path>,
    name: &str,
    search_dirs: &[PathBuf],
) -> Option<PathBuf> {
    if let Some(path) = explicit {
        return is_executable_file(path).then(|| path.to_path_buf());
    }
    for dir in search_dirs {
        let candidate = dir.join(name);
        if is_executable_file(&candidate) {
            return Some(candidate);
        }
    }
    None
}

#[cfg(unix)]
pub(super) fn is_executable_file(path: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    fs::metadata(path)
        .map(|meta| meta.is_file() && (meta.permissions().mode() & 0o111 != 0))
        .unwrap_or(false)
}

#[cfg(not(unix))]
pub(super) fn is_executable_file(path: &Path) -> bool {
    path.is_file()
}

pub(super) fn build_process_env(
    args: &ToolchainArgs,
    search_dirs: &[PathBuf],
    cargo_hax: Option<&Path>,
    bwrap: Option<&Path>,
) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    if let Ok(joined) = env::join_paths(search_dirs) {
        if let Some(path_str) = joined.to_str() {
            map.insert("PATH".to_string(), path_str.to_string());
        }
    }
    if let Some(cache_home) = resolve_xdg_cache_home(args, cargo_hax) {
        map.insert(
            "XDG_CACHE_HOME".to_string(),
            cache_home.to_string_lossy().into_owned(),
        );
    }
    insert_xdg_data_and_rustup_env(args, &mut map);
    if let Some(bwrap_path) = bwrap {
        if args.bwrap.is_some() {
            map.insert(
                "COMPARATOR_BWRAP".to_string(),
                bwrap_path.to_string_lossy().into_owned(),
            );
        }
    }
    map.insert("CARGO_BUILD_JOBS".to_string(), "2".to_string());
    map
}

pub(super) fn insert_xdg_data_and_rustup_env(
    args: &ToolchainArgs,
    map: &mut BTreeMap<String, String>,
) {
    insert_xdg_data_env(args, map);
    if let Some(home) = env::var_os("HOME").and_then(|v| v.into_string().ok()) {
        if !home.is_empty() {
            map.insert("HOME".to_string(), home);
        }
    }
    insert_rustup_env(args, map);
}

fn insert_xdg_data_env(args: &ToolchainArgs, map: &mut BTreeMap<String, String>) {
    if let Some(root) = &args.tools_dir {
        let data = root.join("data");
        if data.is_dir() && env::var_os("XDG_DATA_HOME").is_none() {
            map.insert(
                "XDG_DATA_HOME".to_string(),
                data.to_string_lossy().into_owned(),
            );
        }
    }
    if let Some(s) = env::var_os("XDG_DATA_HOME").and_then(|v| v.into_string().ok()) {
        map.entry("XDG_DATA_HOME".to_string()).or_insert(s);
    }
}

fn insert_rustup_env(args: &ToolchainArgs, map: &mut BTreeMap<String, String>) {
    if let Some(rustup_home) = resolve_rustup_home(args) {
        map.insert(
            "RUSTUP_HOME".to_string(),
            rustup_home.to_string_lossy().into_owned(),
        );
    }
    if let Ok(tc) = env::var("RUSTUP_TOOLCHAIN") {
        if !tc.is_empty() {
            map.insert("RUSTUP_TOOLCHAIN".to_string(), tc);
        }
    }
}

pub(super) fn resolve_rustup_home(args: &ToolchainArgs) -> Option<PathBuf> {
    if let Some(val) = env::var_os("RUSTUP_HOME") {
        let p = PathBuf::from(val);
        if !p.as_os_str().is_empty() {
            return Some(p);
        }
    }
    if let Some(root) = &args.tools_dir {
        let bundled = root.join("rustup");
        if bundled.is_dir() {
            return Some(bundled);
        }
    }
    env::var_os("HOME")
        .map(PathBuf::from)
        .map(|h| h.join(".rustup"))
        .filter(|p| p.is_dir())
}

pub(super) fn resolve_xdg_cache_home(
    args: &ToolchainArgs,
    cargo_hax: Option<&Path>,
) -> Option<PathBuf> {
    if let Some(dir) = &args.hax_cache_dir {
        return Some(normalize_hax_cache_home(dir));
    }
    if let Some(root) = &args.tools_dir {
        let cache = root.join("cache");
        if cache.is_dir() {
            return Some(cache);
        }
    }
    if let Some(hax_bin) = cargo_hax {
        if let Some(parent) = hax_bin.parent() {
            let sibling_cache = parent.join("cache");
            if sibling_cache.join("hax").is_dir() && !existing_xdg_has_hax() {
                return Some(sibling_cache);
            }
        }
    }
    None
}

pub(super) fn normalize_hax_cache_home(dir: &Path) -> PathBuf {
    if dir.join("hax").is_dir() {
        return dir.to_path_buf();
    }
    if dir.file_name().and_then(|n| n.to_str()) == Some("hax") {
        if let Some(parent) = dir.parent() {
            return parent.to_path_buf();
        }
    }
    dir.to_path_buf()
}

pub(super) fn existing_xdg_has_hax() -> bool {
    env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .map(|p| p.join("hax").is_dir())
        .unwrap_or(false)
}

pub fn run_doctor(toolchain: &ResolvedToolchain) -> DoctorReport {
    run_doctor_for_mode(toolchain, VerificationMode::Lightweight)
}

pub fn run_doctor_for_mode(toolchain: &ResolvedToolchain, mode: VerificationMode) -> DoctorReport {
    run_doctor_for_profile(toolchain, mode, &ResolvedRuntimeConfig::default())
}

pub fn run_doctor_for_profile(
    toolchain: &ResolvedToolchain,
    mode: VerificationMode,
    runtime_cfg: &ResolvedRuntimeConfig,
) -> DoctorReport {
    let (report, _) = run_doctor_with_inspection(toolchain, mode, runtime_cfg);
    report
}

pub fn run_doctor_with_inspection(
    toolchain: &ResolvedToolchain,
    mode: VerificationMode,
    runtime_cfg: &ResolvedRuntimeConfig,
) -> (DoctorReport, RuntimeBundleInspection) {
    let effective_rt = resolve_effective_runtime_cfg(toolchain, runtime_cfg);
    let mut tools = probe_required_tools(toolchain, mode, &effective_rt);
    let host_versions = host_versions_from_tools(&tools);
    let mut inspection = inspect_and_probe_runtime(
        &effective_rt,
        &crate::runtime::RuntimeProbeContext {
            lean_bin: toolchain.lean.as_deref(),
            bwrap_bin: toolchain.bwrap.as_deref(),
            env_map: &toolchain.env,
            tools_dir: toolchain.tools_dir.as_deref(),
            host_versions: &host_versions,
            mode,
            probed_tools: &tools,
        },
    );
    apply_toolchain_conflicts(&mut tools, &toolchain.conflicts, &mut inspection);

    let tools_ok = tools.iter().all(|t| t.found && t.error.is_none());
    let healthy = tools_ok && inspection.report.healthy && toolchain.conflicts.is_empty();
    let toolchain_digest_sha256 = compute_toolchain_digest(&tools);

    let report = DoctorReport {
        schema: "gateprobes-rust-lean-doctor/v1".to_string(),
        mode,
        runtime_profile: effective_rt.profile,
        healthy,
        toolchain_digest_sha256,
        tool_lock_sha256: effective_rt.tool_lock_sha256,
        tools,
        runtime: Some(inspection.report.clone()),
    };
    (report, inspection)
}

fn resolve_effective_runtime_cfg(
    toolchain: &ResolvedToolchain,
    runtime_cfg: &ResolvedRuntimeConfig,
) -> ResolvedRuntimeConfig {
    let mut effective_rt = runtime_cfg.clone();
    if effective_rt.bundle_dir.is_none() {
        effective_rt.bundle_dir = toolchain.runtime_bundle.clone();
    }
    if effective_rt.tool_lock_path.is_none() {
        if let Some(ref p) = toolchain.tool_lock {
            effective_rt.tool_lock_path = Some(p.clone());
            effective_rt.tool_lock_sha256 = sha256_file_opt(p);
        }
    }
    effective_rt
}

fn probe_required_tools(
    toolchain: &ResolvedToolchain,
    mode: VerificationMode,
    effective_rt: &ResolvedRuntimeConfig,
) -> Vec<ToolStatus> {
    let mut tools = vec![
        probe_tool("cargo", toolchain.cargo.as_deref(), &toolchain.cargo_env),
        probe_tool("rustc", toolchain.rustc.as_deref(), &toolchain.cargo_env),
        probe_tool("cargo-hax", toolchain.cargo_hax.as_deref(), &toolchain.env),
        probe_tool_with_arg(
            "charon",
            toolchain.charon.as_deref(),
            "version",
            &toolchain.env,
        ),
        probe_tool_with_arg(
            "aeneas",
            toolchain.aeneas.as_deref(),
            "-version",
            &toolchain.env,
        ),
        probe_tool("lean", toolchain.lean.as_deref(), &toolchain.env),
    ];
    if mode.is_strict_or_higher() || effective_rt.profile == RuntimeProfile::AeneasCore {
        tools.push(probe_tool(
            "lake",
            toolchain.lake.as_deref(),
            &toolchain.env,
        ));
        tools.push(probe_bwrap(toolchain.bwrap.as_deref(), &toolchain.env));
    }
    if mode == VerificationMode::Critical
        || (effective_rt.tool_lock_path.is_some() && toolchain.nanoda.is_some())
    {
        tools.push(probe_nanoda(toolchain.nanoda.as_deref(), &toolchain.env));
    }
    tools
}

fn host_versions_from_tools(tools: &[ToolStatus]) -> HostToolVersions<'_> {
    HostToolVersions {
        lean_version: tools
            .iter()
            .find(|t| t.name == "lean")
            .and_then(|t| t.version.as_deref()),
        lake_version: tools
            .iter()
            .find(|t| t.name == "lake")
            .and_then(|t| t.version.as_deref()),
    }
}

pub(super) fn apply_toolchain_conflicts(
    tools: &mut [ToolStatus],
    conflicts: &[(String, String)],
    inspection: &mut RuntimeBundleInspection,
) {
    for (tool_name, reason) in conflicts {
        if let Some(status) = tools.iter_mut().find(|t| &t.name == tool_name) {
            status.error = Some(match &status.error {
                Some(prev) => format!("{prev}; {reason}"),
                None => reason.clone(),
            });
        }
        inspection.report.errors.push(reason.clone());
        inspection.report.diagnostics.push(StructuredDiagnostic {
            stage: DiagnosticStage::Preflight,
            category: RootCauseCategory::RuntimeDigestMismatch,
            message: reason.clone(),
            span: None,
            exit_code: None,
            symbol: Some(tool_name.clone()),
        });
        inspection.report.healthy = false;
    }
}

pub(super) fn compute_toolchain_digest(tools: &[ToolStatus]) -> String {
    let mut hasher = Sha256::new();
    for tool in tools {
        hasher.update(tool.name.as_bytes());
        hasher.update(b"=");
        hasher.update(tool.version.as_deref().unwrap_or("<missing>").as_bytes());
        hasher.update(b"|");
        hasher.update(tool.sha256.as_deref().unwrap_or("<none>").as_bytes());
        hasher.update(b"\n");
    }
    format!("{:x}", hasher.finalize())
}

pub(super) fn sha256_file_opt(path: &Path) -> Option<String> {
    let mut file = fs::File::open(path).ok()?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 65536];
    loop {
        let n = file.read(&mut buf).ok()?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Some(format!("{:x}", hasher.finalize()))
}

pub(super) fn probe_tool(
    name: &str,
    path: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> ToolStatus {
    probe_tool_with_arg(name, path, "--version", env)
}

pub(super) fn probe_tool_with_arg(
    name: &str,
    path: Option<&Path>,
    flag: &str,
    env: &BTreeMap<String, String>,
) -> ToolStatus {
    let Some(bin) = path else {
        return missing_tool(name);
    };

    let version_arg = vec![flag.to_string()];
    match run_with_timeout(bin, &version_arg, None, env, DOCTOR_TIMEOUT_SECS) {
        Ok(out) if !out.timed_out && out.exit_code == 0 => ToolStatus {
            name: name.to_string(),
            found: true,
            path: Some(bin.display().to_string()),
            version: Some(normalize_version(&out.combined())),
            sha256: sha256_file_opt(bin),
            error: None,
        },
        Ok(out) => failed_probe(name, bin, flag, out.exit_code, &out.combined()),
        Err(err) => spawn_error_probe(name, bin, &err.to_string()),
    }
}

pub(super) fn probe_bwrap(path: Option<&Path>, env: &BTreeMap<String, String>) -> ToolStatus {
    let status = probe_tool("bwrap", path, env);
    if !status.found || status.error.is_some() {
        return status;
    }
    let Some(bin) = path else {
        return status;
    };
    run_bwrap_smoke_test(bin, env, status)
}

pub(super) fn run_bwrap_smoke_test(
    bin: &Path,
    env: &BTreeMap<String, String>,
    status: ToolStatus,
) -> ToolStatus {
    let args = vec![
        "--ro-bind".to_string(),
        "/".to_string(),
        "/".to_string(),
        "--unshare-net".to_string(),
        "--".to_string(),
        "true".to_string(),
    ];
    match run_with_timeout(bin, &args, None, env, DOCTOR_TIMEOUT_SECS) {
        Ok(out) if !out.timed_out && out.exit_code == 0 => status,
        Ok(out) => ToolStatus {
            error: Some(format!(
                "bwrap sandbox smoke test failed (exit {}): {}",
                out.exit_code,
                out.combined()
            )),
            ..status
        },
        Err(err) => ToolStatus {
            error: Some(format!("bwrap sandbox smoke test error: {err}")),
            ..status
        },
    }
}

pub(super) fn probe_nanoda(path: Option<&Path>, env: &BTreeMap<String, String>) -> ToolStatus {
    let Some(bin) = path else {
        return missing_tool("nanoda_bin");
    };
    let args = vec!["--help".to_string()];
    match run_with_timeout(bin, &args, None, env, DOCTOR_TIMEOUT_SECS) {
        Ok(out) if !out.timed_out && out.exit_code == 0 => ToolStatus {
            name: "nanoda_bin".to_string(),
            found: true,
            path: Some(bin.display().to_string()),
            version: Some(first_non_empty_line(&out.combined(), "nanoda_bin")),
            sha256: sha256_file_opt(bin),
            error: None,
        },
        Ok(out) => failed_probe("nanoda_bin", bin, "--help", out.exit_code, &out.combined()),
        Err(err) => spawn_error_probe("nanoda_bin", bin, &err.to_string()),
    }
}

fn first_non_empty_line(text: &str, fallback: &str) -> String {
    text.lines()
        .map(str::trim)
        .find(|l| !l.is_empty())
        .unwrap_or(fallback)
        .to_string()
}

pub(super) fn missing_tool(name: &str) -> ToolStatus {
    ToolStatus {
        name: name.to_string(),
        found: false,
        path: None,
        version: None,
        sha256: None,
        error: Some(format!("`{name}` not found on PATH or --tools-dir")),
    }
}

pub(super) fn failed_probe(
    name: &str,
    bin: &Path,
    flag: &str,
    code: i32,
    output: &str,
) -> ToolStatus {
    ToolStatus {
        name: name.to_string(),
        found: true,
        path: Some(bin.display().to_string()),
        version: None,
        sha256: None,
        error: Some(format!("`{name} {flag}` failed (exit {code}): {output}")),
    }
}

pub(super) fn spawn_error_probe(name: &str, bin: &Path, err: &str) -> ToolStatus {
    ToolStatus {
        name: name.to_string(),
        found: false,
        path: Some(bin.display().to_string()),
        version: None,
        sha256: None,
        error: Some(err.to_string()),
    }
}

pub(super) fn normalize_version(raw: &str) -> String {
    raw.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

pub fn format_doctor_report(report: &DoctorReport, args: &DoctorArgs) -> Result<String> {
    match args.format {
        OutputFormat::Json => Ok(serde_json::to_string_pretty(report)?),
        OutputFormat::Text => Ok(render_doctor_text(report)),
    }
}

pub(super) fn render_doctor_text(report: &DoctorReport) -> String {
    let mut lines = Vec::new();
    for tool in &report.tools {
        if tool.found && tool.error.is_none() {
            lines.push(format!(
                "[OK]   {:<10} {} ({})",
                tool.name,
                tool.version.as_deref().unwrap_or("unknown"),
                tool.path.as_deref().unwrap_or("")
            ));
        } else {
            lines.push(format!(
                "[FAIL] {:<10} {}",
                tool.name,
                tool.error.as_deref().unwrap_or("missing")
            ));
        }
    }
    lines.join("\n")
}
