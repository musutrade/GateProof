use super::*;
use tempfile::tempdir;

#[test]
fn aeneas_core_config_cannot_shrink_mandatory_modules_or_packages() {
    let dir = tempdir().unwrap();
    let raw = RuntimeConfig {
        profile: Some(RuntimeProfile::AeneasCore),
        required_modules: vec!["CustomMod".to_string()],
        required_packages: vec!["custom_pkg".to_string()],
        ..RuntimeConfig::default()
    };
    let resolved = resolve_runtime_config(dir.path(), None, &raw, None, None).unwrap();
    assert!(resolved.required_modules.contains(&"Aeneas".to_string()));
    assert!(resolved
        .required_modules
        .contains(&"CoreModels".to_string()));
    assert!(resolved.required_modules.contains(&"CustomMod".to_string()));
    for pkg in [
        "aeneas",
        "hax-lean",
        "mathlib",
        "batteries",
        "aesop",
        "Qq",
        "custom_pkg",
    ] {
        assert!(
            resolved.required_packages.contains(&pkg.to_string()),
            "missing mandatory package {pkg}"
        );
    }
}

#[test]
fn frozen_v1_rejects_path_traversal_in_manifest_and_files_sha256() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("lib/lean")).unwrap();
    fs::create_dir_all(dir.path().join("manifests")).unwrap();
    let fake_sha = "a".repeat(64);
    let bad_index = format!("{fake_sha}  ../etc/passwd\n{fake_sha}  lib/lean/../../escape.olean\n");
    fs::write(dir.path().join("files.sha256"), &bad_index).unwrap();
    let bundle_sha = sha256_bytes(bad_index.as_bytes());
    let manifest = serde_json::json!({
        "schema": RUNTIME_MANIFEST_SCHEMA,
        "profile": "aeneas_core",
        "lib_dir": "../escape_lib",
        "lean": { "version": "4.36.0" },
        "lake": { "version": "5.0.0" },
        "packages": {},
        "files_sha256": "../files.sha256",
        "bundle_sha256": bundle_sha
    });
    fs::write(
        dir.path().join("runtime-manifest.json"),
        serde_json::to_string_pretty(&manifest).unwrap(),
    )
    .unwrap();

    let mut cfg = ResolvedRuntimeConfig::for_profile(RuntimeProfile::AeneasCore);
    cfg.bundle_dir = Some(dir.path().to_path_buf());
    let empty_env = BTreeMap::new();
    let default_host = HostToolVersions::default();
    let probe_ctx = RuntimeProbeContext {
        lean_bin: None,
        bwrap_bin: None,
        env_map: &empty_env,
        tools_dir: None,
        host_versions: &default_host,
        mode: VerificationMode::Critical,
        probed_tools: &[],
    };
    let insp = inspect_and_probe_runtime(&cfg, &probe_ctx);
    assert!(!insp.report.healthy);
    let joined = insp.report.errors.join("\n");
    assert!(joined.contains("unsafe `lib_dir` path"));
    assert!(joined.contains("unsafe `files_sha256` path"));

    // Also test traversal directly inside files.sha256 when manifest paths are safe
    let manifest_safe = serde_json::json!({
        "schema": RUNTIME_MANIFEST_SCHEMA,
        "profile": "aeneas_core",
        "lib_dir": "lib/lean",
        "lean": { "version": "4.36.0" },
        "lake": { "version": "5.0.0" },
        "packages": {},
        "files_sha256": "files.sha256",
        "bundle_sha256": bundle_sha
    });
    fs::write(
        dir.path().join("runtime-manifest.json"),
        serde_json::to_string_pretty(&manifest_safe).unwrap(),
    )
    .unwrap();
    let insp2 = inspect_and_probe_runtime(&cfg, &probe_ctx);
    assert!(!insp2.report.healthy);
    assert!(insp2
        .report
        .errors
        .iter()
        .any(|e| e.contains("out-of-scope or unsafe path `../etc/passwd`")));
    assert!(insp2
        .report
        .errors
        .iter()
        .any(|e| e.contains("out-of-scope or unsafe path `lib/lean/../../escape.olean`")));
}

#[test]
fn tool_lock_verifies_real_sha256_and_version_and_rejects_mismatch() {
    let dir = tempdir().unwrap();
    let make_tool = |name: &str, ver: &str, hex_char: char| ToolStatus {
        name: name.to_string(),
        found: true,
        path: Some(format!("/usr/bin/{name}")),
        version: Some(ver.to_string()),
        sha256: Some(hex_char.to_string().repeat(64)),
        error: None,
    };
    let tools = vec![
        make_tool("cargo-hax", "hax version=0.5.1", '1'),
        make_tool("charon", "0.1.333", '2'),
        make_tool("aeneas", "aeneas build-cfd79c8", '3'),
        make_tool("lean", "Lean (version 4.36.0)", '4'),
        make_tool("lake", "Lake version 5.0.0", '5'),
        make_tool("nanoda_bin", "nanoda_bin 0.4.17", '6'),
    ];

    let lock_path = dir.path().join("tool-lock.json");
    let write_lock = |aeneas_sha: String, lean_ver: &str| {
        let doc = serde_json::json!({
            "schema": TOOL_LOCK_SCHEMA,
            "tools": {
                "cargo-hax": { "version": "0.5.1", "sha256": "1".repeat(64) },
                "charon": { "version": "0.1.333", "sha256": "2".repeat(64) },
                "aeneas": { "version": "build-cfd79c8", "sha256": aeneas_sha },
                "lean": { "version": lean_ver, "sha256": "4".repeat(64) },
                "lake": { "version": "5.0.0", "sha256": "5".repeat(64) },
                "nanoda_bin": { "version": "0.4.17", "sha256": "6".repeat(64) }
            }
        });
        fs::write(&lock_path, serde_json::to_string_pretty(&doc).unwrap()).unwrap();
    };

    write_lock("3".repeat(64), "4.36.0");
    let mut errs = Vec::new();
    let mut diags = Vec::new();
    verify_tool_lock_against_tools(
        &lock_path,
        &tools,
        VerificationMode::Critical,
        RuntimeProfile::AeneasCore,
        &mut errs,
        &mut diags,
    );
    assert!(
        errs.is_empty(),
        "expected clean lock verification: {errs:?}"
    );

    write_lock("f".repeat(64), "4.99.0");
    let mut bad_errs = Vec::new();
    let mut bad_diags = Vec::new();
    verify_tool_lock_against_tools(
        &lock_path,
        &tools,
        VerificationMode::Critical,
        RuntimeProfile::AeneasCore,
        &mut bad_errs,
        &mut bad_diags,
    );
    assert!(bad_errs
        .iter()
        .any(|e| e.contains("tool_lock sha256 mismatch for `aeneas`")));
    assert!(bad_errs
        .iter()
        .any(|e| e.contains("tool_lock version mismatch for `lean`")));
    assert!(bad_diags
        .iter()
        .all(|d| d.category == RootCauseCategory::RuntimeDigestMismatch));
}

#[test]
fn bwrap_sandbox_enforces_readonly_runtime_writable_work_and_network_isolation() {
    let bwrap = Path::new("/usr/bin/bwrap");
    if !bwrap.is_file() {
        return;
    }
    let temp = tempdir().unwrap();
    let rt_root = temp.path().join("fake_rt");
    let work_dir = temp.path().join("work");
    let sysroot = temp.path().join("sysroot");
    fs::create_dir_all(rt_root.join("lib/lean")).unwrap();
    fs::create_dir_all(&work_dir).unwrap();
    fs::create_dir_all(sysroot.join("bin")).unwrap();
    fs::create_dir_all(sysroot.join("lib/lean")).unwrap();

    let spec = SandboxSpec {
        bwrap,
        lean_sysroot: &sysroot,
        runtime_root: Some(&rt_root),
        runtime_lib_rel: Some("lib/lean"),
        work_dir: &work_dir,
        extra_lean_paths: &[],
        timeout_secs: 15,
    };
    let args = vec![
            "-c".to_string(),
            concat!(
                "touch /tmp/gp-work/writable_ok && echo WORK_OK; ",
                "if touch /tmp/gp-runtime/lib/lean/mutated 2>/dev/null; then echo RT_WRITABLE; else echo RT_RO_OK; fi; ",
                "printf 'NET='; awk -F: 'NR>2 {gsub(/ /,\"\",$1); printf \"%s,\", $1}' /proc/net/dev; echo"
            )
            .to_string(),
        ];
    let out = run_in_readonly_runtime_sandbox(&spec, Path::new("/bin/sh"), &args, None)
        .expect("run bwrap sandbox check");
    assert_eq!(out.exit_code, 0, "stderr={}", out.stderr);
    assert!(out.stdout.contains("WORK_OK"), "stdout={}", out.stdout);
    assert!(out.stdout.contains("RT_RO_OK"), "stdout={}", out.stdout);
    assert!(
        out.stdout.contains("NET=lo,"),
        "expected isolated loopback-only network namespace, stdout={}",
        out.stdout
    );
    assert!(work_dir.join("writable_ok").is_file());
    assert!(!rt_root.join("lib/lean/mutated").exists());
}

#[test]
fn native_clamp_adapter_pins_enforce_aeneas_core_digests_and_forbid_minimal_or_tamper() {
    assert_eq!(native_clamp_adapter_sha256(), NATIVE_CLAMP_ADAPTER_SHA256);

    let dir = tempdir().unwrap();
    // Setting adapter sha without enabling flag must fail
    let bad_sha_only = RuntimeConfig {
        profile: Some(RuntimeProfile::AeneasCore),
        native_clamp_adapter: false,
        native_clamp_adapter_sha256: Some(NATIVE_CLAMP_ADAPTER_SHA256.to_string()),
        ..RuntimeConfig::default()
    };
    assert!(resolve_runtime_config(dir.path(), None, &bad_sha_only, None, None).is_err());

    // MinimalPrelude must reject native_clamp_adapter = true
    let mut min_cfg = ResolvedRuntimeConfig::for_profile(RuntimeProfile::MinimalPrelude);
    min_cfg.native_clamp_adapter = true;
    min_cfg.native_clamp_adapter_sha256 = Some(NATIVE_CLAMP_ADAPTER_SHA256.to_string());
    let empty_env = BTreeMap::new();
    let default_host = HostToolVersions::default();
    let probe_ctx = RuntimeProbeContext {
        lean_bin: None,
        bwrap_bin: None,
        env_map: &empty_env,
        tools_dir: None,
        host_versions: &default_host,
        mode: VerificationMode::Critical,
        probed_tools: &[],
    };
    let min_insp = inspect_and_probe_runtime(&min_cfg, &probe_ctx);
    assert!(!min_insp.report.healthy);
    assert!(!min_insp.report.native_clamp_adapter_enabled);
    assert!(min_insp
        .report
        .errors
        .iter()
        .any(|e| e.contains("minimal_prelude")));

    // Frozen v1 bundle with wrong runtime manifest/bundle SHA or tampered adapter SHA must fail
    let fake_bundle = dir.path().join("fake_bundle");
    fs::create_dir_all(fake_bundle.join("lib/lean")).unwrap();
    fs::create_dir_all(fake_bundle.join("manifests")).unwrap();
    fs::write(fake_bundle.join("files.sha256"), "").unwrap();
    let empty_sha = sha256_bytes(b"");
    let manifest = serde_json::json!({
        "schema": RUNTIME_MANIFEST_SCHEMA,
        "profile": "aeneas_core",
        "lib_dir": "lib/lean",
        "lean": { "version": "4.36.0" },
        "lake": { "version": "5.0.0" },
        "packages": {
            "aeneas": { "rev": TRUSTED_NATIVE_CLAMP_AENEAS_REV, "version": "build-cfd79c8" },
            "hax-lean": { "rev": TRUSTED_NATIVE_CLAMP_HAX_LEAN_REV, "version": "v0.3.46" }
        },
        "files_sha256": "files.sha256",
        "bundle_sha256": empty_sha
    });
    fs::write(
        fake_bundle.join("runtime-manifest.json"),
        serde_json::to_string_pretty(&manifest).unwrap(),
    )
    .unwrap();

    let mut rt_cfg = ResolvedRuntimeConfig::for_profile(RuntimeProfile::AeneasCore);
    rt_cfg.bundle_dir = Some(fake_bundle);
    rt_cfg.native_clamp_adapter = true;
    rt_cfg.native_clamp_adapter_sha256 = Some("0".repeat(64));
    rt_cfg.pinned_manifest_sha256 = Some("1".repeat(64));
    rt_cfg.pinned_bundle_sha256 = Some("2".repeat(64));
    let bad_insp = inspect_and_probe_runtime(&rt_cfg, &probe_ctx);
    assert!(!bad_insp.report.healthy);
    assert!(!bad_insp.report.native_clamp_adapter_enabled);
    let joined = bad_insp.report.errors.join("\n");
    assert!(joined.contains("contract pinned runtime manifest_sha256 for native_clamp_adapter"));
    assert!(joined.contains("contract pinned runtime bundle_sha256 for native_clamp_adapter"));
    assert!(joined.contains("inspected runtime manifest_sha256 for native_clamp_adapter"));
    assert!(joined.contains("contract native_clamp_adapter_sha256"));
}
