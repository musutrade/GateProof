use super::*;

pub(super) fn inspect_minimal_prelude(
    cfg: &ResolvedRuntimeConfig,
    lean_bin: Option<&Path>,
    env_map: &BTreeMap<String, String>,
) -> RuntimeBundleInspection {
    let start = Instant::now();
    let bundle_sha = sha256_bytes(DEFAULT_PRELUDE.as_bytes());
    let digest_ms = start.elapsed().as_millis() as u64;
    let mut errors = Vec::new();
    let mut diagnostics = Vec::new();

    if cfg.native_clamp_adapter {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            "restricted `native_clamp_adapter` is forbidden under `minimal_prelude`; requires audited frozen `aeneas_core` runtime".to_string(),
            &mut errors,
            &mut diagnostics,
        );
    }

    if let Some(expected) = &cfg.pinned_bundle_sha256 {
        if expected != &bundle_sha {
            let msg = format!(
                "minimal_prelude bundle SHA-256 mismatch: expected `{expected}`, computed `{bundle_sha}`"
            );
            diagnostics.push(runtime_diag(
                RootCauseCategory::RuntimeDigestMismatch,
                msg.clone(),
                None,
            ));
            errors.push(msg);
        }
    }

    let required_modules = merge_unique(
        &RuntimeProfile::MinimalPrelude.default_required_modules(),
        &cfg.required_modules,
    );
    let probe = run_lean_import_and_symbol_probe(&LeanProbeRequest {
        lean_bin,
        bwrap_bin: None,
        env_map,
        runtime_root: None,
        runtime_lib_rel: None,
        required_modules: &required_modules,
        required_symbols: &cfg.required_symbols,
        extra_prelude: Some(DEFAULT_PRELUDE),
    });
    merge_probe_into_errors(&probe, &mut errors, &mut diagnostics);

    let report = RuntimeProbeReport {
        profile: RuntimeProfile::MinimalPrelude,
        healthy: errors.is_empty(),
        offline_only: true,
        manifest_schema: None,
        bundle_dir: None,
        manifest_path: None,
        manifest_sha256: None,
        bundle_sha256: Some(bundle_sha),
        tool_lock_sha256: cfg.tool_lock_sha256.clone(),
        native_clamp_adapter_enabled: false,
        native_clamp_adapter_id: None,
        native_clamp_adapter_sha256: None,
        verified_file_count: None,
        bundle_digest_ms: Some(digest_ms),
        lean_toolchain: None,
        declared_packages: BTreeMap::new(),
        missing_packages: Vec::new(),
        missing_modules: Vec::new(),
        probed_modules: probe.probed_modules,
        probed_symbols: probe.probed_symbols,
        import_probe_exit_code: probe.exit_code,
        import_probe_diagnostic: probe.diagnostic,
        errors,
        diagnostics,
    };

    RuntimeBundleInspection {
        report,
        lean_path_entries: Vec::new(),
        package_dirs: Vec::new(),
        flat_lib_dir: None,
        bundle_root: None,
        runtime_lib_rel: None,
    }
}

pub(super) fn inspect_aeneas_core(
    cfg: &ResolvedRuntimeConfig,
    lean_bin: Option<&Path>,
    bwrap_bin: Option<&Path>,
    env_map: &BTreeMap<String, String>,
    tools_dir: Option<&Path>,
    host_versions: &HostToolVersions<'_>,
) -> RuntimeBundleInspection {
    let mut errors = Vec::new();
    let mut diagnostics = Vec::new();
    let bundle_dir = discover_aeneas_bundle_dir(cfg, env_map, tools_dir);

    let Some(root) = bundle_dir else {
        let msg = "offline `aeneas_core` runtime bundle not found; pass `--runtime-bundle` / `RUST_LEAN_RUNTIME_DIR` or configure `[runtime].bundle_dir` (refusing fallback to minimal_prelude)".to_string();
        diagnostics.push(runtime_diag(
            RootCauseCategory::RuntimeBundleIncomplete,
            msg.clone(),
            None,
        ));
        errors.push(msg);
        return empty_failed_inspection(RuntimeProfile::AeneasCore, errors, diagnostics);
    };

    let frozen_manifest = cfg
        .manifest_path
        .clone()
        .unwrap_or_else(|| root.join("runtime-manifest.json"));
    if frozen_manifest.is_file() {
        return inspect_frozen_v1_bundle(
            cfg,
            &root,
            &frozen_manifest,
            lean_bin,
            bwrap_bin,
            env_map,
            host_versions,
        );
    }

    inspect_legacy_lake_bundle(cfg, &root, lean_bin, bwrap_bin, env_map)
}

pub(super) fn inspect_frozen_v1_bundle(
    cfg: &ResolvedRuntimeConfig,
    root: &Path,
    manifest_path: &Path,
    lean_bin: Option<&Path>,
    bwrap_bin: Option<&Path>,
    env_map: &BTreeMap<String, String>,
    host_versions: &HostToolVersions<'_>,
) -> RuntimeBundleInspection {
    let mut errors = Vec::new();
    let mut diagnostics = Vec::new();

    let (manifest_sha, parsed) =
        parse_frozen_manifest(manifest_path, &mut errors, &mut diagnostics);
    let Some(manifest) = parsed else {
        return failed_v1_inspection(root, manifest_path, manifest_sha, errors, diagnostics);
    };

    validate_frozen_manifest_fields(&manifest, host_versions, &mut errors, &mut diagnostics);

    let effective_modules = merge_unique(
        &RuntimeProfile::AeneasCore.default_required_modules(),
        &cfg.required_modules,
    );
    let effective_packages = merge_unique(
        &RuntimeProfile::AeneasCore.default_required_packages(),
        &cfg.required_packages,
    );

    let declared_packages: BTreeMap<String, String> = manifest
        .packages
        .iter()
        .map(|(k, v)| (k.clone(), format_pkg_pin(v)))
        .collect();
    let missing_packages = find_missing_declared_packages(&manifest.packages, &effective_packages);
    record_missing_packages(&missing_packages, &mut errors, &mut diagnostics);

    let safe_lib_rel = validate_safe_rel_path(&manifest.lib_dir);
    let lib_dir = safe_lib_rel
        .as_ref()
        .map(|rel| root.join(rel))
        .unwrap_or_else(|| root.join("lib/lean"));
    let start = Instant::now();
    let (actual_bundle_sha, verified_files) = verify_files_sha256_index(
        root,
        &manifest.files_sha256,
        &manifest.lib_dir,
        &manifest.bundle_sha256,
        &mut errors,
        &mut diagnostics,
    );
    let digest_ms = start.elapsed().as_millis() as u64;

    verify_v1_pins(
        cfg,
        manifest_sha.as_deref(),
        actual_bundle_sha.as_deref(),
        &manifest,
        &mut errors,
        &mut diagnostics,
    );
    let adapter_binding_ok = validate_native_clamp_adapter_binding(
        cfg,
        manifest_sha.as_deref(),
        actual_bundle_sha.as_deref(),
        &manifest,
        &mut errors,
        &mut diagnostics,
    );

    let lean_path_entries = if safe_lib_rel.is_some() && lib_dir.is_dir() {
        vec![lib_dir.clone()]
    } else {
        Vec::new()
    };
    let missing_modules = find_missing_module_oleans(&effective_modules, &lean_path_entries);
    record_missing_modules(&missing_modules, &mut errors, &mut diagnostics);

    let effective_symbols = effective_probe_symbols(cfg);
    let probe = run_lean_import_and_symbol_probe(&LeanProbeRequest {
        lean_bin,
        bwrap_bin,
        env_map,
        runtime_root: safe_lib_rel.as_ref().map(|_| root),
        runtime_lib_rel: safe_lib_rel.as_ref().map(|_| manifest.lib_dir.as_str()),
        required_modules: &effective_modules,
        required_symbols: &effective_symbols,
        extra_prelude: None,
    });
    merge_probe_into_errors(&probe, &mut errors, &mut diagnostics);

    let adapter_enabled = cfg.native_clamp_adapter && adapter_binding_ok;
    let adapter_id = adapter_enabled.then(|| NATIVE_CLAMP_ADAPTER_ID.to_string());
    let adapter_sha = adapter_enabled.then(native_clamp_adapter_sha256);

    let report = RuntimeProbeReport {
        profile: RuntimeProfile::AeneasCore,
        healthy: errors.is_empty(),
        offline_only: true,
        manifest_schema: Some(manifest.schema),
        bundle_dir: Some(root.display().to_string()),
        manifest_path: Some(manifest_path.display().to_string()),
        manifest_sha256: manifest_sha,
        bundle_sha256: actual_bundle_sha.or(Some(manifest.bundle_sha256)),
        tool_lock_sha256: cfg.tool_lock_sha256.clone(),
        native_clamp_adapter_enabled: adapter_enabled,
        native_clamp_adapter_id: adapter_id,
        native_clamp_adapter_sha256: adapter_sha,
        verified_file_count: Some(verified_files),
        bundle_digest_ms: Some(digest_ms),
        lean_toolchain: Some(manifest.lean.version),
        declared_packages,
        missing_packages,
        missing_modules,
        probed_modules: probe.probed_modules,
        probed_symbols: probe.probed_symbols,
        import_probe_exit_code: probe.exit_code,
        import_probe_diagnostic: probe.diagnostic,
        errors,
        diagnostics,
    };

    RuntimeBundleInspection {
        report,
        lean_path_entries,
        package_dirs: Vec::new(),
        flat_lib_dir: (safe_lib_rel.is_some() && lib_dir.is_dir()).then_some(lib_dir),
        bundle_root: safe_lib_rel.as_ref().map(|_| root.to_path_buf()),
        runtime_lib_rel: safe_lib_rel.map(|_| manifest.lib_dir),
    }
}

pub(super) fn parse_frozen_manifest(
    manifest_path: &Path,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) -> (Option<String>, Option<FrozenRuntimeManifest>) {
    let Ok(bytes) = fs::read(manifest_path) else {
        let msg = format!(
            "failed to read runtime manifest at {}",
            manifest_path.display()
        );
        diagnostics.push(runtime_diag(
            RootCauseCategory::RuntimeBundleIncomplete,
            msg.clone(),
            None,
        ));
        errors.push(msg);
        return (None, None);
    };
    let sha = sha256_bytes(&bytes);
    match serde_json::from_slice::<FrozenRuntimeManifest>(&bytes) {
        Ok(parsed) => (Some(sha), Some(parsed)),
        Err(err) => {
            let msg = format!(
                "malformed runtime-manifest.json at {}: {err}",
                manifest_path.display()
            );
            diagnostics.push(runtime_diag(
                RootCauseCategory::RuntimeBundleIncomplete,
                msg.clone(),
                None,
            ));
            errors.push(msg);
            (Some(sha), None)
        }
    }
}

pub(super) fn failed_v1_inspection(
    root: &Path,
    manifest_path: &Path,
    manifest_sha: Option<String>,
    errors: Vec<String>,
    diagnostics: Vec<StructuredDiagnostic>,
) -> RuntimeBundleInspection {
    RuntimeBundleInspection {
        report: RuntimeProbeReport {
            profile: RuntimeProfile::AeneasCore,
            healthy: false,
            offline_only: true,
            manifest_schema: None,
            bundle_dir: Some(root.display().to_string()),
            manifest_path: Some(manifest_path.display().to_string()),
            manifest_sha256: manifest_sha,
            bundle_sha256: None,
            tool_lock_sha256: None,
            native_clamp_adapter_enabled: false,
            native_clamp_adapter_id: None,
            native_clamp_adapter_sha256: None,
            verified_file_count: None,
            bundle_digest_ms: None,
            lean_toolchain: None,
            declared_packages: BTreeMap::new(),
            missing_packages: Vec::new(),
            missing_modules: Vec::new(),
            probed_modules: BTreeMap::new(),
            probed_symbols: BTreeMap::new(),
            import_probe_exit_code: None,
            import_probe_diagnostic: None,
            errors,
            diagnostics,
        },
        lean_path_entries: Vec::new(),
        package_dirs: Vec::new(),
        flat_lib_dir: None,
        bundle_root: None,
        runtime_lib_rel: None,
    }
}

pub(super) fn validate_frozen_manifest_fields(
    manifest: &FrozenRuntimeManifest,
    host_versions: &HostToolVersions<'_>,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    if manifest.schema != RUNTIME_MANIFEST_SCHEMA {
        push_runtime_error(
            RootCauseCategory::RuntimeBundleIncomplete,
            format!(
                "unsupported runtime manifest schema `{}` (expected `{RUNTIME_MANIFEST_SCHEMA}`)",
                manifest.schema
            ),
            errors,
            diagnostics,
        );
    }
    if manifest.profile != RuntimeProfile::AeneasCore {
        push_runtime_error(
            RootCauseCategory::RuntimeBundleIncomplete,
            format!(
                "runtime manifest profile `{}` does not match `aeneas_core`",
                manifest.profile
            ),
            errors,
            diagnostics,
        );
    }
    if validate_safe_rel_path(&manifest.lib_dir).is_none() {
        push_runtime_error(
            RootCauseCategory::RuntimeBundleIncomplete,
            format!(
                "unsafe `lib_dir` path `{}` in runtime manifest",
                manifest.lib_dir
            ),
            errors,
            diagnostics,
        );
    }
    if validate_safe_rel_path(&manifest.files_sha256).is_none() {
        push_runtime_error(
            RootCauseCategory::RuntimeBundleIncomplete,
            format!(
                "unsafe `files_sha256` path `{}` in runtime manifest",
                manifest.files_sha256
            ),
            errors,
            diagnostics,
        );
    }
    check_host_tool_pin(
        "lean",
        &manifest.lean,
        host_versions.lean_version,
        errors,
        diagnostics,
    );
    check_host_tool_pin(
        "lake",
        &manifest.lake,
        host_versions.lake_version,
        errors,
        diagnostics,
    );
}

pub(super) fn check_host_tool_pin(
    name: &str,
    pin: &FrozenToolPin,
    host_ver: Option<&str>,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    let Some(actual) = host_ver else {
        return;
    };
    if !pin.version.is_empty() && !actual.contains(&pin.version) {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            format!(
                "runtime manifest requires `{name}` version `{}`, but host reports `{actual}`",
                pin.version
            ),
            errors,
            diagnostics,
        );
    }
    if let Some(commit) = pin.commit.as_deref().filter(|c| !c.is_empty()) {
        let short_matches = commit.len() >= 7 && actual.contains(&format!("+{}", &commit[..7]));
        if !actual.contains(commit) && !short_matches {
            push_runtime_error(
                RootCauseCategory::RuntimeDigestMismatch,
                format!(
                    "runtime manifest requires `{name}` commit `{commit}`, but host reports `{actual}`"
                ),
                errors,
                diagnostics,
            );
        }
    }
}

pub(super) fn find_missing_declared_packages(
    packages: &BTreeMap<String, FrozenPackagePin>,
    extra_required: &[String],
) -> Vec<String> {
    let mut missing = Vec::new();
    for req in extra_required {
        if !packages.contains_key(req) {
            missing.push(req.clone());
        }
    }
    missing.sort();
    missing.dedup();
    missing
}

pub(super) fn format_pkg_pin(pin: &FrozenPackagePin) -> String {
    let ver = pin.version.as_deref().unwrap_or("");
    let rev = pin.rev.as_deref().unwrap_or("");
    match (ver.is_empty(), rev.is_empty()) {
        (false, false) => format!("{ver}@{rev}"),
        (false, true) => ver.to_string(),
        (true, false) => rev.to_string(),
        (true, true) => "unknown".to_string(),
    }
}

/// Strictly verify `files.sha256`:
/// - `bundle_sha256 == sha256(files.sha256)`
/// - LF lines of `<64-hex>  <rel_path>`, byte-order sorted, excluding `runtime-manifest.json` & `files.sha256`
/// - Every listed file is a non-symlink regular file under `lib_dir` or `manifests` with matching SHA-256
/// - No symlinks and no unregistered extra files exist under `lib_dir` or `manifests`.
pub(super) fn verify_files_sha256_index(
    root: &Path,
    index_rel: &str,
    lib_dir_rel: &str,
    expected_bundle_sha: &str,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) -> (Option<String>, usize) {
    let Some(safe_index) = validate_safe_rel_path(index_rel) else {
        return (None, 0);
    };
    let index_path = root.join(&safe_index);
    if is_symlink_path(&index_path) {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            format!("refusing symlink index file `{index_rel}`"),
            errors,
            diagnostics,
        );
        return (None, 0);
    }
    let Ok(raw_bytes) = fs::read(&index_path) else {
        push_runtime_error(
            RootCauseCategory::RuntimeBundleIncomplete,
            format!("missing runtime file index at {}", index_path.display()),
            errors,
            diagnostics,
        );
        return (None, 0);
    };

    let actual_bundle_sha = sha256_bytes(&raw_bytes);
    if !is_lowercase_sha256_hex(expected_bundle_sha) || actual_bundle_sha != expected_bundle_sha {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            format!(
                "runtime bundle_sha256 mismatch: manifest declares `{expected_bundle_sha}`, sha256({index_rel}) is `{actual_bundle_sha}`"
            ),
            errors,
            diagnostics,
        );
    }

    let entries = parse_files_sha256_lines(&raw_bytes, index_rel, lib_dir_rel, errors, diagnostics);
    let verified_count =
        verify_indexed_files_on_disk(root, lib_dir_rel, &entries, errors, diagnostics);
    (Some(actual_bundle_sha), verified_count)
}

pub(super) fn parse_files_sha256_lines(
    raw_bytes: &[u8],
    index_rel: &str,
    lib_dir_rel: &str,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let Ok(text) = std::str::from_utf8(raw_bytes) else {
        push_runtime_error(
            RootCauseCategory::RuntimeBundleIncomplete,
            format!("`{index_rel}` is not valid UTF-8"),
            errors,
            diagnostics,
        );
        return map;
    };
    if text.contains('\r') || (!text.is_empty() && !text.ends_with('\n')) {
        push_runtime_error(
            RootCauseCategory::RuntimeBundleIncomplete,
            format!("`{index_rel}` must use LF line endings with a trailing LF"),
            errors,
            diagnostics,
        );
    }

    let body = text.strip_suffix('\n').unwrap_or(text);
    if body.is_empty() {
        return map;
    }

    let lib_prefix = format!("{}/", lib_dir_rel.trim_end_matches('/'));
    let mut prev_path: Option<String> = None;

    for (idx, line) in body.split('\n').enumerate() {
        let Some((hex, rel)) = split_sha256_index_line(line) else {
            push_runtime_error(
                RootCauseCategory::RuntimeBundleIncomplete,
                format!(
                    "malformed entry at `{index_rel}` line {} (expected `<64-hex>  <path>`)",
                    idx + 1
                ),
                errors,
                diagnostics,
            );
            continue;
        };
        validate_index_entry(
            rel,
            hex,
            &mut IndexValidationCtx {
                index_rel,
                lib_prefix: &lib_prefix,
                prev_path: &mut prev_path,
                map: &mut map,
                errors,
                diagnostics,
            },
        );
    }
    map
}

pub(super) fn split_sha256_index_line(line: &str) -> Option<(&str, &str)> {
    let (hex, rel) = line.split_once("  ")?;
    if !is_lowercase_sha256_hex(hex) || rel.is_empty() {
        return None;
    }
    Some((hex, rel))
}

pub(super) struct IndexValidationCtx<'a> {
    pub(super) index_rel: &'a str,
    pub(super) lib_prefix: &'a str,
    pub(super) prev_path: &'a mut Option<String>,
    pub(super) map: &'a mut BTreeMap<String, String>,
    pub(super) errors: &'a mut Vec<String>,
    pub(super) diagnostics: &'a mut Vec<StructuredDiagnostic>,
}

pub(super) fn validate_index_entry(rel: &str, hex: &str, ctx: &mut IndexValidationCtx<'_>) {
    let index_rel = ctx.index_rel;
    let lib_prefix = ctx.lib_prefix;
    let prev_path = &mut *ctx.prev_path;
    let map = &mut *ctx.map;
    let errors = &mut *ctx.errors;
    let diagnostics = &mut *ctx.diagnostics;
    if rel == "runtime-manifest.json" || rel == index_rel {
        push_runtime_error(
            RootCauseCategory::RuntimeBundleIncomplete,
            format!("`{index_rel}` must not include self/manifest entry `{rel}`"),
            errors,
            diagnostics,
        );
        return;
    }
    if validate_safe_rel_path(rel).is_none()
        || (!rel.starts_with(lib_prefix) && !rel.starts_with("manifests/"))
    {
        push_runtime_error(
            RootCauseCategory::RuntimeBundleIncomplete,
            format!("`{index_rel}` contains out-of-scope or unsafe path `{rel}`"),
            errors,
            diagnostics,
        );
        return;
    }
    if let Some(prev) = prev_path.as_deref() {
        if rel.as_bytes() <= prev.as_bytes() {
            push_runtime_error(
                RootCauseCategory::RuntimeBundleIncomplete,
                format!("`{index_rel}` is not strictly sorted in byte order at `{rel}` (after `{prev}`)"),
                errors,
                diagnostics,
            );
        }
    }
    *prev_path = Some(rel.to_string());
    map.insert(rel.to_string(), hex.to_string());
}

pub(super) fn verify_indexed_files_on_disk(
    root: &Path,
    lib_dir_rel: &str,
    expected: &BTreeMap<String, String>,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) -> usize {
    let mut disk_files = BTreeSet::new();
    for subdir in [lib_dir_rel.trim_end_matches('/'), "manifests"] {
        let dir_path = root.join(subdir);
        if dir_path.exists() {
            walk_verified_tree(root, &dir_path, &mut disk_files, errors, diagnostics);
        } else {
            push_runtime_error(
                RootCauseCategory::RuntimeBundleIncomplete,
                format!("runtime bundle is missing required directory `{subdir}`"),
                errors,
                diagnostics,
            );
        }
    }

    for disk_rel in &disk_files {
        if !expected.contains_key(disk_rel) {
            push_runtime_error(
                RootCauseCategory::RuntimeDigestMismatch,
                format!("unregistered extra file `{disk_rel}` found in frozen runtime bundle"),
                errors,
                diagnostics,
            );
        }
    }

    let mut to_hash: Vec<(&str, &str)> = Vec::new();
    for (rel, expected_hex) in expected {
        if !disk_files.contains(rel) {
            push_runtime_error(
                RootCauseCategory::RuntimeBundleIncomplete,
                format!("indexed runtime file `{rel}` is missing on disk"),
                errors,
                diagnostics,
            );
        } else {
            to_hash.push((rel.as_str(), expected_hex.as_str()));
        }
    }

    hash_indexed_files_parallel(root, &to_hash, errors, diagnostics)
}

pub(super) fn hash_indexed_files_parallel(
    root: &Path,
    items: &[(&str, &str)],
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) -> usize {
    if items.is_empty() {
        return 0;
    }
    let workers = std::thread::available_parallelism()
        .map(|n| n.get().min(8))
        .unwrap_or(4)
        .min(items.len());
    let chunk_size = items.len().div_ceil(workers);

    let results: Vec<(usize, Vec<(RootCauseCategory, String)>)> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for chunk in items.chunks(chunk_size) {
            handles.push(s.spawn(move || hash_chunk(root, chunk)));
        }
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_default())
            .collect()
    });

    let mut verified = 0usize;
    for (ok_cnt, chunk_errs) in results {
        verified += ok_cnt;
        for (cat, msg) in chunk_errs {
            push_runtime_error(cat, msg, errors, diagnostics);
        }
    }
    verified
}
