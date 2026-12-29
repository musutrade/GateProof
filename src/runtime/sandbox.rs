use super::*;

pub(super) fn compute_bundle_digest_once(
    bundle_root: &Path,
    manifest_path: &Path,
    lean_paths: &[PathBuf],
) -> Option<String> {
    let mut hasher = Sha256::new();
    let mut any_input = false;
    for path in [
        manifest_path.to_path_buf(),
        bundle_root.join("lean-toolchain"),
    ] {
        if let Ok(bytes) = fs::read(&path) {
            hasher.update(path.file_name().unwrap_or_default().as_encoded_bytes());
            hasher.update(b"\0");
            hasher.update(&bytes);
            hasher.update(b"\n");
            any_input = true;
        }
    }
    let mut olean_files = Vec::new();
    for lib_dir in lean_paths {
        collect_olean_files(lib_dir, lib_dir, &mut olean_files);
    }
    olean_files.sort_by(|a, b| a.0.cmp(&b.0));
    for (rel, abs) in olean_files {
        any_input = true;
        hasher.update(rel.as_bytes());
        hasher.update(b"\0");
        let sidecar = PathBuf::from(format!("{}.hash", abs.display()));
        if let Ok(sidecar_bytes) = fs::read(&sidecar) {
            hasher.update(b"hash:");
            hasher.update(&sidecar_bytes);
        } else if let Ok(file_hash) = sha256_file_streaming(&abs) {
            hasher.update(b"sha256:");
            hasher.update(file_hash.as_bytes());
        }
        hasher.update(b"\n");
    }
    any_input.then(|| format!("{:x}", hasher.finalize()))
}

pub(super) fn collect_olean_files(root: &Path, cur: &Path, out: &mut Vec<(String, PathBuf)>) {
    let Ok(entries) = fs::read_dir(cur) else {
        return;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            collect_olean_files(root, &p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("olean") {
            let rel = p
                .strip_prefix(root)
                .unwrap_or(&p)
                .to_string_lossy()
                .replace('\\', "/");
            out.push((rel, p));
        }
    }
}

pub(super) fn sha256_file_streaming(path: &Path) -> io::Result<String> {
    let mut file = fs::File::open(path)?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 65536];
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(format!("{:x}", hasher.finalize()))
}

pub(super) struct LegacyBundlePins<'a> {
    pub(super) actual_manifest_sha: Option<&'a str>,
    pub(super) actual_bundle_sha: Option<&'a str>,
    pub(super) actual_lean_toolchain: Option<&'a str>,
    pub(super) declared_packages: &'a BTreeMap<String, String>,
    pub(super) bundle_root: &'a Path,
}

pub(super) fn verify_legacy_pins(
    cfg: &ResolvedRuntimeConfig,
    pins: &LegacyBundlePins<'_>,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    let &LegacyBundlePins {
        actual_manifest_sha,
        actual_bundle_sha,
        actual_lean_toolchain,
        declared_packages,
        bundle_root,
    } = pins;
    check_pin(
        "runtime manifest_sha256",
        cfg.pinned_manifest_sha256.as_deref(),
        actual_manifest_sha,
        errors,
        diagnostics,
    );
    check_pin(
        "runtime bundle_sha256",
        cfg.pinned_bundle_sha256.as_deref(),
        actual_bundle_sha,
        errors,
        diagnostics,
    );
    check_version_contains(
        "runtime lean_version",
        cfg.pinned_lean_version.as_deref(),
        actual_lean_toolchain,
        errors,
        diagnostics,
    );
    let root_str = bundle_root.display().to_string();
    check_version_contains(
        "runtime aeneas_version",
        cfg.pinned_aeneas_version.as_deref(),
        Some(&root_str),
        errors,
        diagnostics,
    );
    let hax_lean_actual = declared_packages
        .get("hax-lean")
        .or_else(|| declared_packages.get("CoreModels"))
        .map(String::as_str);
    check_version_contains(
        "runtime hax_lean_version",
        cfg.pinned_hax_lean_version.as_deref(),
        hax_lean_actual,
        errors,
        diagnostics,
    );
}

pub(super) fn check_version_contains(
    label: &str,
    expected: Option<&str>,
    actual: Option<&str>,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    let Some(exp) = expected else {
        return;
    };
    let matched = actual.map(|val| val.contains(exp)).unwrap_or(false);
    if !matched {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            format!(
                "{label} mismatch: expected `{exp}`, found `{}`",
                actual.unwrap_or("<missing>")
            ),
            errors,
            diagnostics,
        );
    }
}

pub(super) fn check_pin(
    label: &str,
    expected: Option<&str>,
    actual: Option<&str>,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    let Some(exp) = expected else {
        return;
    };
    if actual != Some(exp) {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            format!(
                "{label} mismatch: expected `{exp}`, actual `{}`",
                actual.unwrap_or("<missing>")
            ),
            errors,
            diagnostics,
        );
    }
}

pub(super) fn record_missing_packages(
    missing: &[String],
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    if missing.is_empty() {
        return;
    }
    push_runtime_error(
        RootCauseCategory::RuntimeBundleIncomplete,
        format!(
            "offline `aeneas_core` runtime bundle is missing {} transitive package(s): [{}]",
            missing.len(),
            missing.join(", ")
        ),
        errors,
        diagnostics,
    );
}

pub(super) fn record_missing_modules(
    missing: &[String],
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    for module in missing {
        let msg = format!(
            "offline `aeneas_core` runtime bundle is missing compiled module `{module}.olean`"
        );
        diagnostics.push(runtime_diag(
            RootCauseCategory::RuntimeImportError,
            msg.clone(),
            Some(module.clone()),
        ));
        errors.push(msg);
    }
}

pub(super) struct LeanProbeOutcome {
    pub(super) exit_code: Option<i32>,
    pub(super) diagnostic: Option<String>,
    pub(super) probed_modules: BTreeMap<String, bool>,
    pub(super) probed_symbols: BTreeMap<String, bool>,
    pub(super) errors: Vec<String>,
    pub(super) diagnostics: Vec<StructuredDiagnostic>,
}

pub(super) struct LeanProbeRequest<'a> {
    pub(super) lean_bin: Option<&'a Path>,
    pub(super) bwrap_bin: Option<&'a Path>,
    pub(super) env_map: &'a BTreeMap<String, String>,
    pub(super) runtime_root: Option<&'a Path>,
    pub(super) runtime_lib_rel: Option<&'a str>,
    pub(super) required_modules: &'a [String],
    pub(super) required_symbols: &'a [String],
    pub(super) extra_prelude: Option<&'a str>,
}

pub(super) fn run_lean_import_and_symbol_probe(req: &LeanProbeRequest<'_>) -> LeanProbeOutcome {
    let &LeanProbeRequest {
        lean_bin,
        bwrap_bin,
        env_map,
        runtime_root,
        runtime_lib_rel,
        required_modules,
        required_symbols,
        extra_prelude,
    } = req;
    let probed_modules: BTreeMap<String, bool> = required_modules
        .iter()
        .map(|m| (m.clone(), false))
        .collect();
    let probed_symbols: BTreeMap<String, bool> = required_symbols
        .iter()
        .map(|s| (s.clone(), false))
        .collect();

    let Some(lean) = lean_bin else {
        return probe_missing_tool_outcome("lean", probed_modules, probed_symbols);
    };

    let snippet = build_probe_snippet(required_modules, required_symbols, extra_prelude);
    let outcome = if let Some(rt_root) = runtime_root {
        let Some(bwrap) = bwrap_bin else {
            return probe_missing_tool_outcome("bwrap", probed_modules, probed_symbols);
        };
        run_sandboxed_lean_stdin_probe(bwrap, lean, rt_root, runtime_lib_rel, &snippet)
    } else {
        run_lean_stdin_probe(lean, &snippet, env_map)
    };

    finalize_lean_probe_outcome(outcome, probed_modules, probed_symbols)
}

pub(super) fn probe_missing_tool_outcome(
    tool_name: &str,
    probed_modules: BTreeMap<String, bool>,
    probed_symbols: BTreeMap<String, bool>,
) -> LeanProbeOutcome {
    let msg = format!("`{tool_name}` executable unavailable for offline read-only runtime probe");
    LeanProbeOutcome {
        exit_code: None,
        diagnostic: Some(msg.clone()),
        probed_modules,
        probed_symbols,
        errors: vec![msg.clone()],
        diagnostics: vec![runtime_diag(
            RootCauseCategory::MissingTool,
            msg,
            Some(tool_name.to_string()),
        )],
    }
}

pub(super) fn finalize_lean_probe_outcome(
    outcome: Result<(i32, String)>,
    mut probed_modules: BTreeMap<String, bool>,
    mut probed_symbols: BTreeMap<String, bool>,
) -> LeanProbeOutcome {
    match outcome {
        Ok((0, _output)) => {
            for v in probed_modules.values_mut() {
                *v = true;
            }
            for v in probed_symbols.values_mut() {
                *v = true;
            }
            LeanProbeOutcome {
                exit_code: Some(0),
                diagnostic: None,
                probed_modules,
                probed_symbols,
                errors: Vec::new(),
                diagnostics: Vec::new(),
            }
        }
        Ok((code, output)) => {
            let mut diags =
                classify_lean_diagnostics(&output, Some(code), DiagnosticStage::RuntimeProfile);
            if diags.is_empty() {
                diags.push(runtime_diag(
                    RootCauseCategory::RuntimeImportError,
                    format!("Lean runtime probe failed (exit {code}): {}", output.trim()),
                    None,
                ));
            }
            LeanProbeOutcome {
                exit_code: Some(code),
                diagnostic: Some(output.trim().to_string()),
                probed_modules,
                probed_symbols,
                errors: vec![format!(
                    "runtime Lean import/symbol probe failed (exit {code})"
                )],
                diagnostics: diags,
            }
        }
        Err(err) => LeanProbeOutcome {
            exit_code: None,
            diagnostic: Some(err.to_string()),
            probed_modules,
            probed_symbols,
            errors: vec![format!("failed to execute Lean runtime probe: {err}")],
            diagnostics: vec![runtime_diag(
                RootCauseCategory::RuntimeImportError,
                err.to_string(),
                None,
            )],
        },
    }
}

pub(super) fn run_sandboxed_lean_stdin_probe(
    bwrap: &Path,
    lean: &Path,
    runtime_root: &Path,
    runtime_lib_rel: Option<&str>,
    snippet: &str,
) -> Result<(i32, String)> {
    let sysroot = lean_sysroot_from_bin(lean)?;
    let work = tempfile::Builder::new()
        .prefix("hg-lean-probe-")
        .tempdir()
        .context("failed to create ephemeral probe workdir")?;
    let spec = SandboxSpec {
        bwrap,
        lean_sysroot: &sysroot,
        runtime_root: Some(runtime_root),
        runtime_lib_rel,
        work_dir: work.path(),
        extra_lean_paths: &[],
        timeout_secs: PROBE_TIMEOUT_SECS,
    };
    let args = vec!["--stdin".to_string()];
    let out = run_in_readonly_runtime_sandbox(&spec, lean, &args, Some(snippet.as_bytes()))?;
    Ok((out.exit_code, out.combined()))
}

pub(super) fn build_probe_snippet(
    required_modules: &[String],
    required_symbols: &[String],
    extra_prelude: Option<&str>,
) -> String {
    let mut lines = Vec::new();
    for m in required_modules {
        lines.push(format!("import {m}"));
    }
    if required_modules.iter().any(|m| m == "CoreModels") {
        lines.push("open CoreModels Aeneas".to_string());
        lines.push("open Aeneas.Std hiding namespace core alloc".to_string());
        lines.push("open RustM ControlFlow Error".to_string());
    }
    if let Some(prelude) = extra_prelude {
        for l in prelude.lines() {
            if !l.trim().starts_with("import ") {
                lines.push(l.to_string());
            }
        }
    }
    for sym in required_symbols {
        if sym.contains(char::is_whitespace) {
            lines.push(format!("#check {sym}"));
        } else {
            lines.push(format!("#check @{sym}"));
        }
    }
    lines.push(String::new());
    lines.join("\n")
}

pub(super) fn run_lean_stdin_probe(
    lean: &Path,
    snippet: &str,
    env_map: &BTreeMap<String, String>,
) -> Result<(i32, String)> {
    let mut cmd = Command::new(lean);
    cmd.arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .envs(env_map);
    let mut child = cmd
        .spawn()
        .with_context(|| format!("failed to spawn `{}`", lean.display()))?;
    write_child_stdin(&mut child, snippet.as_bytes())?;
    let out = child.wait_with_output()?;
    let code = out.status.code().unwrap_or(-1);
    Ok((code, combine_probe_output(&out.stdout, &out.stderr)))
}

fn write_child_stdin(child: &mut std::process::Child, bytes: &[u8]) -> Result<()> {
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(bytes)?;
    }
    Ok(())
}

fn combine_probe_output(stdout: &[u8], stderr: &[u8]) -> String {
    let stdout_s = String::from_utf8_lossy(stdout);
    let stderr_s = String::from_utf8_lossy(stderr);
    match (stdout_s.trim(), stderr_s.trim()) {
        ("", "") => String::new(),
        (a, "") => a.to_string(),
        ("", b) => b.to_string(),
        (a, b) => format!("{a}\n{b}"),
    }
}

pub(super) fn merge_probe_into_errors(
    probe: &LeanProbeOutcome,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    for e in &probe.errors {
        if !errors.contains(e) {
            errors.push(e.clone());
        }
    }
    diagnostics.extend(probe.diagnostics.clone());
}

pub(super) fn runtime_diag(
    category: RootCauseCategory,
    message: String,
    symbol: Option<String>,
) -> StructuredDiagnostic {
    StructuredDiagnostic {
        stage: DiagnosticStage::RuntimeProfile,
        category,
        message,
        span: None,
        exit_code: None,
        symbol,
    }
}

/// Resolve the Lean sysroot directory (`<sysroot>/bin/lean` -> `<sysroot>`).
pub fn lean_sysroot_from_bin(lean_bin: &Path) -> Result<PathBuf> {
    let canonical = fs::canonicalize(lean_bin).unwrap_or_else(|_| lean_bin.to_path_buf());
    canonical
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .with_context(|| format!("cannot derive Lean sysroot from {}", lean_bin.display()))
}

/// Build `bwrap` arguments mounting `/` read-only, covering user homes, mounting the frozen
/// runtime root read-only at `/tmp/gp-runtime`, mounting the ephemeral build directory writable
/// at `/tmp/gp-work`, and unsharing network + namespaces (`--unshare-all`, no `--share-net`).
pub fn build_bwrap_args(spec: &SandboxSpec<'_>, cmd: &Path, cmd_args: &[String]) -> Vec<String> {
    let mut args: Vec<String> = [
        "--ro-bind",
        "/",
        "/",
        "--tmpfs",
        "/home",
        "--tmpfs",
        "/root",
        "--tmpfs",
        "/run/user",
        "--tmpfs",
        "/tmp",
        "--tmpfs",
        "/var",
        "--dev",
        "/dev",
        "--proc",
        "/proc",
        "--clearenv",
    ]
    .into_iter()
    .map(str::to_string)
    .collect();

    let sysroot_str = spec.lean_sysroot.to_string_lossy().into_owned();
    args.extend(["--ro-bind".into(), sysroot_str.clone(), sysroot_str.clone()]);

    if let Some(rt_root) = spec.runtime_root {
        let rt_str = rt_root.to_string_lossy().into_owned();
        args.extend(["--ro-bind".into(), rt_str, "/tmp/gp-runtime".into()]);
    }

    let work_str = spec.work_dir.to_string_lossy().into_owned();
    args.extend(["--bind".into(), work_str, "/tmp/gp-work".into()]);

    let path_env = format!("{}/bin:/usr/bin:/bin", sysroot_str);
    let lean_path = compose_sandbox_lean_path(spec, &sysroot_str);
    args.extend([
        "--setenv".into(),
        "PATH".into(),
        path_env,
        "--setenv".into(),
        "LEAN_PATH".into(),
        lean_path,
        "--setenv".into(),
        "HOME".into(),
        "/tmp/gp-work/home".into(),
        "--setenv".into(),
        "LEAN_ABORT_ON_PANIC".into(),
        "1".into(),
        "--unshare-all".into(),
        "--die-with-parent".into(),
        "--new-session".into(),
        "--chdir".into(),
        "/tmp/gp-work".into(),
        "--".into(),
        cmd.to_string_lossy().into_owned(),
    ]);
    args.extend(cmd_args.iter().cloned());
    args
}

pub(super) fn compose_sandbox_lean_path(spec: &SandboxSpec<'_>, sysroot_str: &str) -> String {
    let mut entries: Vec<String> = spec.extra_lean_paths.to_vec();
    if spec.runtime_root.is_some() {
        let lib_rel = spec
            .runtime_lib_rel
            .unwrap_or("lib/lean")
            .trim_start_matches('/');
        entries.push(format!("/tmp/gp-runtime/{lib_rel}"));
    }
    entries.push(format!("{sysroot_str}/lib/lean"));
    entries.join(":")
}

/// Execute `cmd` inside a read-only-runtime, network-isolated (`--unshare-all`) `bwrap` sandbox.
pub fn run_in_readonly_runtime_sandbox(
    spec: &SandboxSpec<'_>,
    cmd: &Path,
    cmd_args: &[String],
    stdin_bytes: Option<&[u8]>,
) -> Result<CommandOutput> {
    fs::create_dir_all(spec.work_dir.join("home"))?;
    let bwrap_args = build_bwrap_args(spec, cmd, cmd_args);
    if let Some(input) = stdin_bytes {
        return run_bwrap_with_stdin(spec.bwrap, &bwrap_args, input);
    }
    let empty_env = BTreeMap::new();
    run_with_timeout(spec.bwrap, &bwrap_args, None, &empty_env, spec.timeout_secs)
}

pub(super) fn run_bwrap_with_stdin(
    bwrap: &Path,
    args: &[String],
    input: &[u8],
) -> Result<CommandOutput> {
    let mut child = Command::new(bwrap)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("failed to spawn `{}`", bwrap.display()))?;
    write_child_stdin(&mut child, input)?;
    let out = child.wait_with_output()?;
    Ok(CommandOutput {
        exit_code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        timed_out: false,
    })
}

/// Parse a `gateprobes-tool-lock/v1` JSON or TOML file and verify every pinned tool's actual
/// version and SHA-256 digest against the live discovered toolchain.
pub fn verify_tool_lock_against_tools(
    lock_path: &Path,
    probed_tools: &[ToolStatus],
    mode: VerificationMode,
    profile: RuntimeProfile,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    let parsed = match load_tool_lock_file(lock_path) {
        Ok(lock) => lock,
        Err(err) => {
            push_runtime_error(
                RootCauseCategory::RuntimeDigestMismatch,
                format!("invalid tool_lock at {}: {err}", lock_path.display()),
                errors,
                diagnostics,
            );
            return;
        }
    };
    if parsed.schema != TOOL_LOCK_SCHEMA {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            format!(
                "unsupported tool_lock schema `{}` (expected `{TOOL_LOCK_SCHEMA}`)",
                parsed.schema
            ),
            errors,
            diagnostics,
        );
        return;
    }
    if parsed.tools.is_empty() {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            "tool_lock declares zero pinned tools".to_string(),
            errors,
            diagnostics,
        );
        return;
    }

    verify_required_lock_entries(&parsed, mode, profile, errors, diagnostics);
    for (name, pin) in &parsed.tools {
        verify_single_tool_pin(name, pin, probed_tools, errors, diagnostics);
    }
}

pub(super) fn load_tool_lock_file(lock_path: &Path) -> Result<ToolLockFile> {
    let raw = fs::read_to_string(lock_path)
        .with_context(|| format!("failed to read {}", lock_path.display()))?;
    let trimmed = raw.trim_start();
    if trimmed.starts_with('{') {
        Ok(serde_json::from_str(&raw)?)
    } else {
        Ok(toml::from_str(&raw)?)
    }
}

pub(super) fn verify_required_lock_entries(
    lock: &ToolLockFile,
    mode: VerificationMode,
    profile: RuntimeProfile,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    let mut required = vec!["cargo-hax", "charon", "aeneas", "lean"];
    if mode.is_strict_or_higher() || profile == RuntimeProfile::AeneasCore {
        required.push("lake");
    }
    if mode == VerificationMode::Critical {
        required.push("nanoda_bin");
    }
    for name in required {
        if !lock.tools.contains_key(name) {
            push_runtime_error(
                RootCauseCategory::RuntimeDigestMismatch,
                format!("tool_lock is missing required tool entry `{name}` for mode `{mode}`"),
                errors,
                diagnostics,
            );
        }
    }
}

pub(super) fn verify_single_tool_pin(
    name: &str,
    pin: &ToolLockEntry,
    probed_tools: &[ToolStatus],
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    if !is_lowercase_sha256_hex(&pin.sha256) {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            format!(
                "tool_lock entry `{name}` has invalid sha256 `{}`",
                pin.sha256
            ),
            errors,
            diagnostics,
        );
        return;
    }
    let Some(actual) = probed_tools.iter().find(|t| t.name == name) else {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            format!("tool_lock pins `{name}`, which was not probed in host toolchain"),
            errors,
            diagnostics,
        );
        return;
    };
    if !actual.found || actual.error.is_some() {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            format!(
                "tool_lock pins `{name}`, but host tool is missing or unhealthy: {}",
                actual.error.as_deref().unwrap_or("missing")
            ),
            errors,
            diagnostics,
        );
        return;
    }
    if actual.sha256.as_deref() != Some(pin.sha256.as_str()) {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            format!(
                "tool_lock sha256 mismatch for `{name}`: expected `{}`, actual `{}`",
                pin.sha256,
                actual.sha256.as_deref().unwrap_or("<none>")
            ),
            errors,
            diagnostics,
        );
    }
    if let Some(exp_ver) = pin.version.as_deref().filter(|v| !v.is_empty()) {
        let ver_ok = actual
            .version
            .as_deref()
            .map(|v| v.contains(exp_ver))
            .unwrap_or(false);
        if !ver_ok {
            push_runtime_error(
                RootCauseCategory::RuntimeDigestMismatch,
                format!(
                    "tool_lock version mismatch for `{name}`: expected substring `{exp_ver}`, actual `{}`",
                    actual.version.as_deref().unwrap_or("<none>")
                ),
                errors,
                diagnostics,
            );
        }
    }
}

pub fn sha256_bytes(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    format!("{:x}", hasher.finalize())
}
