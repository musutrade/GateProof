use super::*;

pub(super) fn hash_chunk(
    root: &Path,
    chunk: &[(&str, &str)],
) -> (usize, Vec<(RootCauseCategory, String)>) {
    let mut verified = 0usize;
    let mut errs = Vec::new();
    for (rel, expected_hex) in chunk {
        match sha256_file_streaming(&root.join(rel)) {
            Ok(actual) if actual == *expected_hex => verified += 1,
            Ok(actual) => errs.push((
                RootCauseCategory::RuntimeDigestMismatch,
                format!(
                    "tampered runtime file `{rel}`: expected SHA-256 `{expected_hex}`, actual `{actual}`"
                ),
            )),
            Err(err) => errs.push((
                RootCauseCategory::RuntimeBundleIncomplete,
                format!("failed to hash runtime file `{rel}`: {err}"),
            )),
        }
    }
    (verified, errs)
}

pub(super) fn walk_verified_tree(
    root: &Path,
    cur: &Path,
    out: &mut BTreeSet<String>,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    let Ok(meta) = fs::symlink_metadata(cur) else {
        return;
    };
    if meta.file_type().is_symlink() {
        let rel = cur.strip_prefix(root).unwrap_or(cur).display();
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            format!("symlink `{rel}` is forbidden inside frozen runtime bundle"),
            errors,
            diagnostics,
        );
        return;
    }
    if meta.is_file() {
        let rel = cur
            .strip_prefix(root)
            .unwrap_or(cur)
            .to_string_lossy()
            .replace('\\', "/");
        out.insert(rel);
        return;
    }
    if let Ok(entries) = fs::read_dir(cur) {
        for entry in entries.flatten() {
            walk_verified_tree(root, &entry.path(), out, errors, diagnostics);
        }
    }
}

pub(super) fn verify_v1_pins(
    cfg: &ResolvedRuntimeConfig,
    actual_manifest_sha: Option<&str>,
    actual_bundle_sha: Option<&str>,
    manifest: &FrozenRuntimeManifest,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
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
        Some(&manifest.lean.version),
        errors,
        diagnostics,
    );
    let aeneas_str = manifest.packages.get("aeneas").map(format_pkg_pin);
    check_version_contains(
        "runtime aeneas_version",
        cfg.pinned_aeneas_version.as_deref(),
        aeneas_str.as_deref(),
        errors,
        diagnostics,
    );
    let hax_str = manifest
        .packages
        .get("hax-lean")
        .or_else(|| manifest.packages.get("CoreModels"))
        .map(format_pkg_pin);
    check_version_contains(
        "runtime hax_lean_version",
        cfg.pinned_hax_lean_version.as_deref(),
        hax_str.as_deref(),
        errors,
        diagnostics,
    );
}

pub(super) fn effective_probe_symbols(cfg: &ResolvedRuntimeConfig) -> Vec<String> {
    if !cfg.native_clamp_adapter {
        return cfg.required_symbols.clone();
    }
    let mandatory = [
        "core.cmp.clamp core.I64.Insts.CoreCmpOrd".to_string(),
        "core.cmp.clamp core.U32.Insts.CoreCmpOrd".to_string(),
    ];
    merge_unique(&mandatory, &cfg.required_symbols)
}

pub(super) fn validate_native_clamp_adapter_binding(
    cfg: &ResolvedRuntimeConfig,
    actual_manifest_sha: Option<&str>,
    actual_bundle_sha: Option<&str>,
    manifest: &FrozenRuntimeManifest,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) -> bool {
    if !cfg.native_clamp_adapter {
        return false;
    }
    let before = errors.len();
    check_exact_adapter_pin(
        "contract pinned runtime manifest_sha256 for native_clamp_adapter",
        TRUSTED_NATIVE_CLAMP_RUNTIME_MANIFEST_SHA256,
        cfg.pinned_manifest_sha256.as_deref(),
        errors,
        diagnostics,
    );
    check_exact_adapter_pin(
        "contract pinned runtime bundle_sha256 for native_clamp_adapter",
        TRUSTED_NATIVE_CLAMP_RUNTIME_BUNDLE_SHA256,
        cfg.pinned_bundle_sha256.as_deref(),
        errors,
        diagnostics,
    );
    check_exact_adapter_pin(
        "inspected runtime manifest_sha256 for native_clamp_adapter",
        TRUSTED_NATIVE_CLAMP_RUNTIME_MANIFEST_SHA256,
        actual_manifest_sha,
        errors,
        diagnostics,
    );
    check_exact_adapter_pin(
        "inspected runtime bundle_sha256 for native_clamp_adapter",
        TRUSTED_NATIVE_CLAMP_RUNTIME_BUNDLE_SHA256,
        actual_bundle_sha,
        errors,
        diagnostics,
    );
    validate_native_clamp_manifest_versions(manifest, errors, diagnostics);
    let computed_sha = native_clamp_adapter_sha256();
    check_exact_adapter_pin(
        "built-in native_clamp_adapter SHA-256 self-check",
        NATIVE_CLAMP_ADAPTER_SHA256,
        Some(computed_sha.as_str()),
        errors,
        diagnostics,
    );
    check_exact_adapter_pin(
        "contract native_clamp_adapter_sha256",
        NATIVE_CLAMP_ADAPTER_SHA256,
        cfg.native_clamp_adapter_sha256.as_deref(),
        errors,
        diagnostics,
    );
    errors.len() == before
}

pub(super) fn validate_native_clamp_manifest_versions(
    manifest: &FrozenRuntimeManifest,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    check_exact_adapter_pin(
        "runtime manifest lean.version for native_clamp_adapter",
        TRUSTED_NATIVE_CLAMP_LEAN_VERSION,
        Some(manifest.lean.version.as_str()),
        errors,
        diagnostics,
    );
    let aeneas_rev = manifest
        .packages
        .get("aeneas")
        .and_then(|p| p.rev.as_deref());
    check_exact_adapter_pin(
        "runtime manifest aeneas rev for native_clamp_adapter",
        TRUSTED_NATIVE_CLAMP_AENEAS_REV,
        aeneas_rev,
        errors,
        diagnostics,
    );
    let hax_rev = manifest
        .packages
        .get("hax-lean")
        .and_then(|p| p.rev.as_deref());
    check_exact_adapter_pin(
        "runtime manifest hax-lean rev for native_clamp_adapter",
        TRUSTED_NATIVE_CLAMP_HAX_LEAN_REV,
        hax_rev,
        errors,
        diagnostics,
    );
}

pub(super) fn check_exact_adapter_pin(
    label: &str,
    expected: &str,
    actual: Option<&str>,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    if actual != Some(expected) {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            format!(
                "{label} mismatch: expected `{expected}`, got `{}`",
                actual.unwrap_or("<missing>")
            ),
            errors,
            diagnostics,
        );
    }
}

pub(super) fn inspect_legacy_lake_bundle(
    cfg: &ResolvedRuntimeConfig,
    root: &Path,
    lean_bin: Option<&Path>,
    bwrap_bin: Option<&Path>,
    env_map: &BTreeMap<String, String>,
) -> RuntimeBundleInspection {
    let mut errors = Vec::new();
    let mut diagnostics = Vec::new();
    if cfg.native_clamp_adapter {
        push_runtime_error(
            RootCauseCategory::RuntimeDigestMismatch,
            "restricted `native_clamp_adapter` requires a frozen `gateprobes-lean-runtime/v1` runtime bundle".to_string(),
            &mut errors,
            &mut diagnostics,
        );
    }
    let manifest_path = root.join("lake-manifest.json");
    let (manifest_sha, declared_packages, manifest_entries) =
        read_lake_manifest(&manifest_path, &mut errors, &mut diagnostics);
    let lean_toolchain = fs::read_to_string(root.join("lean-toolchain"))
        .ok()
        .map(|s| s.trim().to_string());

    let effective_modules = merge_unique(
        &RuntimeProfile::AeneasCore.default_required_modules(),
        &cfg.required_modules,
    );
    let effective_packages = merge_unique(
        &RuntimeProfile::AeneasCore.default_required_packages(),
        &cfg.required_packages,
    );

    let (package_dirs, missing_packages) =
        locate_offline_packages(root, &manifest_entries, &effective_packages);
    record_missing_packages(&missing_packages, &mut errors, &mut diagnostics);

    let lean_path_entries = collect_bundle_lean_paths(root, &package_dirs);
    let missing_modules = find_missing_module_oleans(&effective_modules, &lean_path_entries);
    record_missing_modules(&missing_modules, &mut errors, &mut diagnostics);

    let start = Instant::now();
    let bundle_sha = compute_bundle_digest_once(root, &manifest_path, &lean_path_entries);
    let digest_ms = start.elapsed().as_millis() as u64;

    verify_legacy_pins(
        cfg,
        &LegacyBundlePins {
            actual_manifest_sha: manifest_sha.as_deref(),
            actual_bundle_sha: bundle_sha.as_deref(),
            actual_lean_toolchain: lean_toolchain.as_deref(),
            declared_packages: &declared_packages,
            bundle_root: root,
        },
        &mut errors,
        &mut diagnostics,
    );

    let legacy_lib_rel = if root.join("lib/lean").is_dir() {
        Some("lib/lean")
    } else if root.join(".lake/build/lib/lean").is_dir() {
        Some(".lake/build/lib/lean")
    } else {
        None
    };

    let probe = run_lean_import_and_symbol_probe(&LeanProbeRequest {
        lean_bin,
        bwrap_bin,
        env_map,
        runtime_root: Some(root),
        runtime_lib_rel: legacy_lib_rel,
        required_modules: &effective_modules,
        required_symbols: &cfg.required_symbols,
        extra_prelude: None,
    });
    merge_probe_into_errors(&probe, &mut errors, &mut diagnostics);

    let report = RuntimeProbeReport {
        profile: RuntimeProfile::AeneasCore,
        healthy: errors.is_empty(),
        offline_only: true,
        manifest_schema: None,
        bundle_dir: Some(root.display().to_string()),
        manifest_path: manifest_path
            .is_file()
            .then(|| manifest_path.display().to_string()),
        manifest_sha256: manifest_sha,
        bundle_sha256: bundle_sha,
        tool_lock_sha256: cfg.tool_lock_sha256.clone(),
        native_clamp_adapter_enabled: false,
        native_clamp_adapter_id: None,
        native_clamp_adapter_sha256: None,
        verified_file_count: None,
        bundle_digest_ms: Some(digest_ms),
        lean_toolchain,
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
        package_dirs,
        flat_lib_dir: None,
        bundle_root: Some(root.to_path_buf()),
        runtime_lib_rel: legacy_lib_rel.map(str::to_string),
    }
}

pub(super) fn empty_failed_inspection(
    profile: RuntimeProfile,
    errors: Vec<String>,
    diagnostics: Vec<StructuredDiagnostic>,
) -> RuntimeBundleInspection {
    RuntimeBundleInspection {
        report: RuntimeProbeReport {
            profile,
            healthy: false,
            offline_only: true,
            manifest_schema: None,
            bundle_dir: None,
            manifest_path: None,
            manifest_sha256: None,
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

pub(super) fn discover_aeneas_bundle_dir(
    cfg: &ResolvedRuntimeConfig,
    env_map: &BTreeMap<String, String>,
    tools_dir: Option<&Path>,
) -> Option<PathBuf> {
    if let Some(dir) = &cfg.bundle_dir {
        return dir.is_dir().then(|| dir.clone());
    }
    if let Ok(env_dir) = env::var("RUST_LEAN_RUNTIME_DIR") {
        let p = PathBuf::from(env_dir);
        if p.is_dir() {
            return Some(p);
        }
    }
    if let Some(root) = tools_dir {
        let explicit = root.join("runtime/aeneas_core");
        if explicit.is_dir() {
            return Some(explicit);
        }
    }
    let cache_home = env_map
        .get("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .or_else(|| tools_dir.map(|t| t.join("cache")))?;
    find_aeneas_backend_dir(&cache_home.join("hax/tools/aeneas"))
}

pub(super) fn find_aeneas_backend_dir(aeneas_tools: &Path) -> Option<PathBuf> {
    let entries = fs::read_dir(aeneas_tools).ok()?;
    let mut dirs: Vec<PathBuf> = entries
        .flatten()
        .map(|e| e.path().join("backends/lean"))
        .filter(|p| p.is_dir())
        .collect();
    dirs.sort();
    dirs.pop()
}

pub(super) fn validate_safe_rel_path(rel: &str) -> Option<PathBuf> {
    if rel.is_empty() || rel.starts_with('/') || rel.contains('\\') {
        return None;
    }
    let path = Path::new(rel);
    for comp in path.components() {
        if !matches!(comp, Component::Normal(_)) {
            return None;
        }
    }
    Some(path.to_path_buf())
}

pub(super) fn is_lowercase_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub(super) fn is_symlink_path(path: &Path) -> bool {
    fs::symlink_metadata(path)
        .map(|m| m.file_type().is_symlink())
        .unwrap_or(false)
}

pub(super) fn push_runtime_error(
    category: RootCauseCategory,
    message: String,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) {
    diagnostics.push(runtime_diag(category, message.clone(), None));
    errors.push(message);
}

pub(super) struct ManifestPkgEntry {
    pub(super) name: String,
    pub(super) rev_or_dir: String,
    pub(super) config_file: String,
    pub(super) manifest_file: String,
    pub(super) inherited: bool,
    pub(super) explicit_dir: Option<String>,
}

pub(super) fn read_lake_manifest(
    manifest_path: &Path,
    errors: &mut Vec<String>,
    diagnostics: &mut Vec<StructuredDiagnostic>,
) -> (
    Option<String>,
    BTreeMap<String, String>,
    Vec<ManifestPkgEntry>,
) {
    let Ok(bytes) = fs::read(manifest_path) else {
        push_runtime_error(
            RootCauseCategory::RuntimeBundleIncomplete,
            format!(
                "missing frozen runtime manifest (`runtime-manifest.json` or `lake-manifest.json`) at {}",
                manifest_path.display()
            ),
            errors,
            diagnostics,
        );
        return (None, BTreeMap::new(), Vec::new());
    };
    let sha = sha256_bytes(&bytes);
    let Ok(parsed) = serde_json::from_slice::<Value>(&bytes) else {
        push_runtime_error(
            RootCauseCategory::RuntimeBundleIncomplete,
            format!(
                "malformed Lake manifest JSON at {}",
                manifest_path.display()
            ),
            errors,
            diagnostics,
        );
        return (Some(sha), BTreeMap::new(), Vec::new());
    };
    let mut declared = BTreeMap::new();
    let mut entries = Vec::new();
    if let Some(pkgs) = parsed.get("packages").and_then(Value::as_array) {
        for pkg in pkgs {
            if let Some(entry) = parse_manifest_pkg(pkg) {
                declared.insert(entry.name.clone(), entry.rev_or_dir.clone());
                entries.push(entry);
            }
        }
    }
    (Some(sha), declared, entries)
}

pub(super) fn parse_manifest_pkg(pkg: &Value) -> Option<ManifestPkgEntry> {
    let name = pkg.get("name").and_then(Value::as_str)?.to_string();
    let rev_or_dir = pkg
        .get("rev")
        .or_else(|| pkg.get("dir"))
        .and_then(Value::as_str)
        .unwrap_or("unknown")
        .to_string();
    let config_file = pkg
        .get("configFile")
        .and_then(Value::as_str)
        .unwrap_or("lakefile.toml")
        .to_string();
    let manifest_file = pkg
        .get("manifestFile")
        .and_then(Value::as_str)
        .unwrap_or("lake-manifest.json")
        .to_string();
    let inherited = pkg
        .get("inherited")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let explicit_dir = pkg.get("dir").and_then(Value::as_str).map(str::to_string);
    Some(ManifestPkgEntry {
        name,
        rev_or_dir,
        config_file,
        manifest_file,
        inherited,
        explicit_dir,
    })
}

pub(super) fn locate_offline_packages(
    bundle_root: &Path,
    manifest_entries: &[ManifestPkgEntry],
    extra_required: &[String],
) -> (Vec<DiscoveredPackageDir>, Vec<String>) {
    let mut found = Vec::new();
    let mut missing = Vec::new();
    let mut seen_names = BTreeSet::new();

    if let Some(root_pkg) = inspect_package_dir(
        bundle_root,
        "aeneas",
        infer_lake_config_file(bundle_root),
        "lake-manifest.json",
        false,
    ) {
        seen_names.insert("aeneas".to_string());
        found.push(root_pkg);
    }

    for entry in manifest_entries {
        seen_names.insert(entry.name.clone());
        match find_package_dir_candidate(bundle_root, &entry.name, entry.explicit_dir.as_deref()) {
            Some(dir) => {
                if let Some(pkg) = inspect_package_dir(
                    &dir,
                    &entry.name,
                    &entry.config_file,
                    &entry.manifest_file,
                    entry.inherited,
                ) {
                    found.push(pkg);
                } else {
                    missing.push(entry.name.clone());
                }
            }
            None => missing.push(entry.name.clone()),
        }
    }

    for req in extra_required {
        if seen_names.contains(req) {
            continue;
        }
        match find_package_dir_candidate(bundle_root, req, None) {
            Some(dir) => {
                let cfg = infer_lake_config_file(&dir);
                if let Some(pkg) = inspect_package_dir(&dir, req, cfg, "lake-manifest.json", false)
                {
                    found.push(pkg);
                } else {
                    missing.push(req.clone());
                }
            }
            None => missing.push(req.clone()),
        }
    }

    missing.sort();
    missing.dedup();
    (found, missing)
}

pub(super) fn find_package_dir_candidate(
    bundle_root: &Path,
    name: &str,
    explicit_dir: Option<&str>,
) -> Option<PathBuf> {
    if let Some(dir) = explicit_dir {
        let p = resolve_relative(bundle_root, Path::new(dir));
        if p.is_dir() {
            return Some(p);
        }
    }
    for rel in [
        PathBuf::from(".lake/packages").join(name),
        PathBuf::from("packages").join(name),
        PathBuf::from(name),
    ] {
        let p = bundle_root.join(rel);
        if p.is_dir() {
            return Some(p);
        }
    }
    None
}

pub(super) fn inspect_package_dir(
    dir: &Path,
    name: &str,
    config_file: &str,
    manifest_file: &str,
    inherited: bool,
) -> Option<DiscoveredPackageDir> {
    let lib_dir = dir.join(".lake/build/lib/lean");
    let has_olean = lib_dir.is_dir() && dir_has_any_olean(&lib_dir);
    if !has_olean {
        return None;
    }
    Some(DiscoveredPackageDir {
        name: name.to_string(),
        src_dir: dir.to_path_buf(),
        config_file: config_file.to_string(),
        manifest_file: manifest_file.to_string(),
        inherited,
        lib_lean_dir: Some(lib_dir),
    })
}

pub(super) fn infer_lake_config_file(dir: &Path) -> &'static str {
    if dir.join("lakefile.toml").is_file() {
        "lakefile.toml"
    } else {
        "lakefile.lean"
    }
}

pub(super) fn dir_has_any_olean(dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(dir) else {
        return false;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_file() && p.extension().and_then(|e| e.to_str()) == Some("olean") {
            return true;
        }
        if p.is_dir() && dir_has_any_olean(&p) {
            return true;
        }
    }
    false
}

pub(super) fn collect_bundle_lean_paths(
    bundle_root: &Path,
    packages: &[DiscoveredPackageDir],
) -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    let root_lib = bundle_root.join(".lake/build/lib/lean");
    if root_lib.is_dir() {
        dirs.push(root_lib);
    }
    let flat_lib = bundle_root.join("lib/lean");
    if flat_lib.is_dir() && !dirs.contains(&flat_lib) {
        dirs.push(flat_lib);
    }
    for pkg in packages {
        if let Some(lib) = &pkg.lib_lean_dir {
            if !dirs.contains(lib) {
                dirs.push(lib.clone());
            }
        }
    }
    dirs
}

pub(super) fn find_missing_module_oleans(
    required_modules: &[String],
    lean_paths: &[PathBuf],
) -> Vec<String> {
    let mut missing = Vec::new();
    for module in required_modules {
        let rel = module.replace('.', "/") + ".olean";
        let found = lean_paths.iter().any(|base| base.join(&rel).is_file());
        if !found {
            missing.push(module.clone());
        }
    }
    missing
}
