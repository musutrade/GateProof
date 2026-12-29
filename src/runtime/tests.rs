#![cfg(test)]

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

fn write_exec_script(path: &Path, script: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, script).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }
}

fn make_fake_bwrap_passthrough(path: &Path) {
    // Emulates bwrap by finding `--` and executing the target command directly, forwarding stdin.
    write_exec_script(
        path,
        "#!/bin/sh\nwhile [ \"$#\" -gt 0 ]; do\n  if [ \"$1\" = \"--\" ]; then shift; exec \"$@\"; fi\n  shift\ndone\nexit 1\n",
    );
}

fn create_valid_frozen_v1_bundle(root: &Path) -> (String, String) {
    fs::create_dir_all(root.join("lib/lean")).unwrap();
    fs::create_dir_all(root.join("manifests")).unwrap();
    let aeneas_bytes = b"AENEAS_OLEAN_V1";
    let core_bytes = b"COREMODELS_OLEAN_V1";
    let manifest_file_bytes = b"{\"packages\":[]}\n";
    fs::write(root.join("lib/lean/Aeneas.olean"), aeneas_bytes).unwrap();
    fs::write(root.join("lib/lean/CoreModels.olean"), core_bytes).unwrap();
    fs::write(root.join("manifests/aeneas.json"), manifest_file_bytes).unwrap();

    let mut entries = [
        ("lib/lean/Aeneas.olean", sha256_bytes(aeneas_bytes)),
        ("lib/lean/CoreModels.olean", sha256_bytes(core_bytes)),
        ("manifests/aeneas.json", sha256_bytes(manifest_file_bytes)),
    ];
    entries.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    let index_text: String = entries
        .iter()
        .map(|(rel, sha)| format!("{sha}  {rel}\n"))
        .collect();
    fs::write(root.join("files.sha256"), &index_text).unwrap();
    let bundle_sha = sha256_bytes(index_text.as_bytes());

    let manifest = serde_json::json!({
        "schema": RUNTIME_MANIFEST_SCHEMA,
        "profile": "aeneas_core",
        "lib_dir": "lib/lean",
        "lean": { "version": "4.36.0", "commit": "abcdef1234567890" },
        "lake": { "version": "5.0.0", "commit": "1234567890abcdef" },
        "packages": {
            "aeneas": { "version": "0.1.0", "rev": "rev-aeneas" },
            "hax-lean": { "version": "0.3.46", "rev": "rev-hax" },
            "mathlib": { "version": "4.36.0" },
            "batteries": { "rev": "rev-bat" },
            "aesop": {},
            "Qq": { "version": "4.36.0" }
        },
        "files_sha256": "files.sha256",
        "bundle_sha256": bundle_sha
    });
    let raw_manifest = serde_json::to_vec_pretty(&manifest).unwrap();
    fs::write(root.join("runtime-manifest.json"), &raw_manifest).unwrap();
    let manifest_sha = sha256_bytes(&raw_manifest);
    (manifest_sha, bundle_sha)
}

#[test]
fn frozen_v1_valid_bundle_passes_offline_probe_and_detects_tampering_and_bad_pins() {
    let dir = tempdir().unwrap();
    let bundle_root = dir.path().join("bundle");
    let (manifest_sha, bundle_sha) = create_valid_frozen_v1_bundle(&bundle_root);

    let sysroot = dir.path().join("lean-sysroot");
    let fake_lean = sysroot.join("bin/lean");
    let fake_bwrap = dir.path().join("bin/bwrap");
    write_exec_script(
        &fake_lean,
        "#!/bin/sh\ncat >/dev/null\necho 'probe ok'\nexit 0\n",
    );
    make_fake_bwrap_passthrough(&fake_bwrap);

    let mut cfg = ResolvedRuntimeConfig::for_profile(RuntimeProfile::AeneasCore);
    cfg.bundle_dir = Some(bundle_root.clone());
    cfg.pinned_manifest_sha256 = Some(manifest_sha);
    cfg.pinned_bundle_sha256 = Some(bundle_sha);
    cfg.pinned_lean_version = Some("4.36.0".to_string());
    cfg.pinned_aeneas_version = Some("0.1.0".to_string());
    cfg.pinned_hax_lean_version = Some("0.3.46".to_string());
    cfg.required_symbols = vec![
        "CoreModels.core.cmp.clamp".to_string(),
        "Nat.add 1".to_string(),
    ];

    let env_map = BTreeMap::new();
    let host_ok = HostToolVersions {
        lean_version: Some("Lean (version 4.36.0, commit abcdef1234567890)"),
        lake_version: Some("Lake version 5.0.0+1234567"),
    };
    let insp = inspect_and_probe_runtime(
        &cfg,
        &RuntimeProbeContext {
            lean_bin: Some(&fake_lean),
            bwrap_bin: Some(&fake_bwrap),
            env_map: &env_map,
            tools_dir: None,
            host_versions: &host_ok,
            mode: VerificationMode::Critical,
            probed_tools: &[],
        },
    );
    assert!(
        insp.report.healthy,
        "expected healthy v1 bundle: {:?}",
        insp.report.errors
    );
    assert_eq!(insp.report.verified_file_count, Some(3));
    assert_eq!(insp.report.probed_modules.get("Aeneas"), Some(&true));
    assert_eq!(insp.report.probed_modules.get("CoreModels"), Some(&true));
    assert_eq!(insp.report.probed_symbols.get("Nat.add 1"), Some(&true));

    // Host tool version & commit mismatch
    let host_bad = HostToolVersions {
        lean_version: Some("Lean (version 4.99.0, commit deadbeef)"),
        lake_version: Some("Lake version 5.9.0+0000000"),
    };
    let bad_host_insp = inspect_and_probe_runtime(
        &cfg,
        &RuntimeProbeContext {
            lean_bin: Some(&fake_lean),
            bwrap_bin: Some(&fake_bwrap),
            env_map: &env_map,
            tools_dir: None,
            host_versions: &host_bad,
            mode: VerificationMode::Critical,
            probed_tools: &[],
        },
    );
    assert!(!bad_host_insp.report.healthy);
    assert!(bad_host_insp
        .report
        .errors
        .iter()
        .any(|e| e.contains("requires `lean` version")));
    assert!(bad_host_insp
        .report
        .errors
        .iter()
        .any(|e| e.contains("requires `lean` commit")));

    // Tamper Aeneas.olean and add unregistered extra file -> both caught
    fs::write(bundle_root.join("lib/lean/Aeneas.olean"), b"TAMPERED").unwrap();
    fs::write(bundle_root.join("lib/lean/Extra.olean"), b"UNREGISTERED").unwrap();
    let tampered = inspect_and_probe_runtime(
        &cfg,
        &RuntimeProbeContext {
            lean_bin: Some(&fake_lean),
            bwrap_bin: Some(&fake_bwrap),
            env_map: &env_map,
            tools_dir: None,
            host_versions: &host_ok,
            mode: VerificationMode::Critical,
            probed_tools: &[],
        },
    );
    assert!(!tampered.report.healthy);
    let joined = tampered.report.errors.join("\n");
    assert!(joined.contains("tampered runtime file `lib/lean/Aeneas.olean`"));
    assert!(joined.contains("unregistered extra file `lib/lean/Extra.olean`"));

    // Symlink inside lib/lean and missing indexed file
    fs::remove_file(bundle_root.join("lib/lean/Extra.olean")).unwrap();
    fs::remove_file(bundle_root.join("lib/lean/CoreModels.olean")).unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink(
        bundle_root.join("lib/lean/Aeneas.olean"),
        bundle_root.join("lib/lean/Link.olean"),
    )
    .unwrap();
    let sym_insp = inspect_and_probe_runtime(
        &cfg,
        &RuntimeProbeContext {
            lean_bin: Some(&fake_lean),
            bwrap_bin: Some(&fake_bwrap),
            env_map: &env_map,
            tools_dir: None,
            host_versions: &host_ok,
            mode: VerificationMode::Critical,
            probed_tools: &[],
        },
    );
    assert!(!sym_insp.report.healthy);
    assert!(sym_insp
        .report
        .errors
        .iter()
        .any(|e| e.contains("is missing on disk")));
    #[cfg(unix)]
    assert!(sym_insp.report.errors.iter().any(|e| e.contains("symlink")));
}

#[test]
fn files_sha256_parser_and_index_rejects_malformed_unsorted_crlf_self_and_symlink() {
    let dir = tempdir().unwrap();
    let mut errs = Vec::new();
    let mut diags = Vec::new();

    // Invalid UTF-8
    parse_files_sha256_lines(
        b"\xff\xfe",
        "files.sha256",
        "lib/lean",
        &mut errs,
        &mut diags,
    );
    assert!(errs.iter().any(|e| e.contains("not valid UTF-8")));

    // CRLF, malformed line, self entry, unsorted entries
    errs.clear();
    diags.clear();
    let sha = "a".repeat(64);
    let content = format!(
        "bad-line\r\n{sha}  runtime-manifest.json\n{sha}  lib/lean/Z.olean\n{sha}  lib/lean/A.olean"
    );
    let parsed = parse_files_sha256_lines(
        content.as_bytes(),
        "files.sha256",
        "lib/lean",
        &mut errs,
        &mut diags,
    );
    assert_eq!(parsed.len(), 2);
    assert!(errs.iter().any(|e| e.contains("LF line endings")));
    assert!(errs.iter().any(|e| e.contains("malformed entry")));
    assert!(errs.iter().any(|e| e.contains("self/manifest entry")));
    assert!(errs.iter().any(|e| e.contains("not strictly sorted")));

    // Symlink index file rejected fail-closed
    #[cfg(unix)]
    {
        let real_idx = dir.path().join("real.sha256");
        fs::write(&real_idx, "").unwrap();
        std::os::unix::fs::symlink(&real_idx, dir.path().join("files.sha256")).unwrap();
        let mut s_errs = Vec::new();
        let mut s_diags = Vec::new();
        let (res_sha, cnt) = verify_files_sha256_index(
            dir.path(),
            "files.sha256",
            "lib/lean",
            &sha256_bytes(b""),
            &mut s_errs,
            &mut s_diags,
        );
        assert!(res_sha.is_none());
        assert_eq!(cnt, 0);
        assert!(s_errs
            .iter()
            .any(|e| e.contains("refusing symlink index file")));
    }

    // Missing index file rejected fail-closed
    let mut m_errs = Vec::new();
    let mut m_diags = Vec::new();
    let (res_sha2, _) = verify_files_sha256_index(
        dir.path(),
        "missing.sha256",
        "lib/lean",
        &sha256_bytes(b""),
        &mut m_errs,
        &mut m_diags,
    );
    assert!(res_sha2.is_none());
    assert!(m_errs
        .iter()
        .any(|e| e.contains("missing runtime file index")));

    // hash_chunk error on unreadable/missing file
    let (verified, chunk_errs) = hash_chunk(dir.path(), &[("lib/lean/nope.olean", &sha)]);
    assert_eq!(verified, 0);
    assert_eq!(chunk_errs.len(), 1);
    assert!(chunk_errs[0].1.contains("failed to hash runtime file"));
}

#[test]
fn legacy_lake_bundle_discovers_packages_oleans_sidecars_and_enforces_pins() {
    let dir = tempdir().unwrap();
    let bundle = dir.path().join("legacy_aeneas");
    fs::create_dir_all(bundle.join(".lake/build/lib/lean")).unwrap();
    fs::write(bundle.join("lakefile.toml"), "name = \"aeneas\"\n").unwrap();
    fs::write(bundle.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
    fs::write(
        bundle.join(".lake/build/lib/lean/Aeneas.olean"),
        b"AENEAS_DATA",
    )
    .unwrap();
    fs::write(
        bundle.join(".lake/build/lib/lean/Aeneas.olean.hash"),
        b"sidecar-hash",
    )
    .unwrap();

    // Package with explicit dir & nested olean (no sidecar -> streaming sha256)
    let hax_pkg = bundle.join("vendor/hax-lean");
    fs::create_dir_all(hax_pkg.join(".lake/build/lib/lean/Sub")).unwrap();
    fs::write(
        hax_pkg.join(".lake/build/lib/lean/CoreModels.olean"),
        b"CORE_DATA",
    )
    .unwrap();
    fs::write(
        hax_pkg.join(".lake/build/lib/lean/Sub/Leaf.olean"),
        b"LEAF_DATA",
    )
    .unwrap();

    // Package under .lake/packages/mathlib with olean, and empty package dir (no olean -> missing)
    let mathlib_pkg = bundle.join(".lake/packages/mathlib");
    fs::create_dir_all(mathlib_pkg.join(".lake/build/lib/lean")).unwrap();
    fs::write(
        mathlib_pkg.join(".lake/build/lib/lean/Mathlib.olean"),
        b"MATH",
    )
    .unwrap();
    fs::create_dir_all(bundle.join(".lake/packages/batteries")).unwrap();

    // Extra required package under packages/extra_pkg with ONLY nested subdir olean
    let extra_pkg = bundle.join("packages/extra_pkg");
    fs::create_dir_all(extra_pkg.join(".lake/build/lib/lean/EmptySub")).unwrap();
    fs::create_dir_all(extra_pkg.join(".lake/build/lib/lean/Deep")).unwrap();
    fs::write(
        extra_pkg.join(".lake/build/lib/lean/Deep/Extra.olean"),
        b"EXTRA",
    )
    .unwrap();
    let empty_olean_dir = dir.path().join("no_oleans");
    fs::create_dir_all(empty_olean_dir.join("sub")).unwrap();
    fs::write(empty_olean_dir.join("sub/readme.txt"), b"not olean").unwrap();
    assert!(!dir_has_any_olean(&empty_olean_dir));
    assert!(!dir_has_any_olean(&dir.path().join("nonexistent_dir")));
    assert!(dir_has_any_olean(&extra_pkg.join(".lake/build/lib/lean")));

    let lake_manifest = serde_json::json!({
        "packages": [
            { "name": "hax-lean", "dir": "vendor/hax-lean", "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json", "inherited": false },
            { "name": "mathlib", "rev": "rev-math", "inherited": true },
            { "name": "batteries", "rev": "rev-bat" },
            { "name": "missing_manifest_pkg", "rev": "rev-none" }
        ]
    });
    fs::write(
        bundle.join("lake-manifest.json"),
        serde_json::to_string_pretty(&lake_manifest).unwrap(),
    )
    .unwrap();

    let sysroot = dir.path().join("sysroot");
    let fake_lean = sysroot.join("bin/lean");
    let fake_bwrap = dir.path().join("bin/bwrap");
    write_exec_script(&fake_lean, "#!/bin/sh\ncat >/dev/null\nexit 0\n");
    make_fake_bwrap_passthrough(&fake_bwrap);

    let mut cfg = ResolvedRuntimeConfig::for_profile(RuntimeProfile::AeneasCore);
    cfg.bundle_dir = Some(bundle.clone());
    cfg.required_packages = vec!["extra_pkg".to_string(), "totally_missing_pkg".to_string()];
    cfg.pinned_lean_version = Some("4.36.0".to_string());
    cfg.pinned_aeneas_version = Some("legacy_aeneas".to_string());
    cfg.pinned_hax_lean_version = Some("vendor/hax-lean".to_string());
    cfg.native_clamp_adapter = true; // forbidden on legacy bundle

    let env_map = BTreeMap::new();
    let default_host = HostToolVersions::default();
    let insp = inspect_and_probe_runtime(
        &cfg,
        &RuntimeProbeContext {
            lean_bin: Some(&fake_lean),
            bwrap_bin: Some(&fake_bwrap),
            env_map: &env_map,
            tools_dir: None,
            host_versions: &default_host,
            mode: VerificationMode::Strict,
            probed_tools: &[],
        },
    );
    assert!(!insp.report.healthy);
    assert!(insp.report.bundle_sha256.is_some());
    assert!(insp
        .report
        .missing_packages
        .contains(&"batteries".to_string()));
    assert!(insp
        .report
        .missing_packages
        .contains(&"missing_manifest_pkg".to_string()));
    assert!(insp
        .report
        .missing_packages
        .contains(&"totally_missing_pkg".to_string()));
    assert!(insp.package_dirs.iter().any(|p| p.name == "aeneas"));
    assert!(insp.package_dirs.iter().any(|p| p.name == "hax-lean"));
    assert!(insp.package_dirs.iter().any(|p| p.name == "extra_pkg"));
    assert!(insp
        .report
        .errors
        .iter()
        .any(|e| e.contains("native_clamp_adapter")));

    // Malformed and missing lake-manifest.json
    let bad_dir = dir.path().join("bad_legacy");
    fs::create_dir_all(&bad_dir).unwrap();
    let mut e1 = Vec::new();
    let mut d1 = Vec::new();
    let (s1, _, _) = read_lake_manifest(&bad_dir.join("lake-manifest.json"), &mut e1, &mut d1);
    assert!(s1.is_none());
    assert!(e1
        .iter()
        .any(|e| e.contains("missing frozen runtime manifest")));

    fs::write(bad_dir.join("lake-manifest.json"), "{not-json").unwrap();
    let mut e2 = Vec::new();
    let mut d2 = Vec::new();
    let (s2, _, _) = read_lake_manifest(&bad_dir.join("lake-manifest.json"), &mut e2, &mut d2);
    assert!(s2.is_some());
    assert!(e2
        .iter()
        .any(|e| e.contains("malformed Lake manifest JSON")));
}

#[test]
fn offline_lean_stdin_probe_and_bundle_discovery_cover_success_failure_and_spawn_errors() {
    let dir = tempdir().unwrap();
    let env_map = BTreeMap::from([("TEST_FLAG".to_string(), "1".to_string())]);

    // build_probe_snippet with CoreModels + extra_prelude + both symbol forms
    let snippet = build_probe_snippet(
        &["Aeneas".to_string(), "CoreModels".to_string()],
        &["Foo.bar".to_string(), "core.cmp.clamp inst".to_string()],
        Some("import Std\ndef helper := 1\n"),
    );
    assert!(snippet.contains("import CoreModels"));
    assert!(snippet.contains("open CoreModels Aeneas"));
    assert!(!snippet.contains("import Std"));
    assert!(snippet.contains("def helper := 1"));
    assert!(snippet.contains("#check @Foo.bar"));
    assert!(snippet.contains("#check core.cmp.clamp inst"));

    // Fake lean emitting stdout + stderr
    let lean_both = dir.path().join("lean_both");
    write_exec_script(
        &lean_both,
        "#!/bin/sh\ncat >/dev/null\necho 'out line'\necho 'err line' >&2\nexit 0\n",
    );
    let (code, combined) = run_lean_stdin_probe(&lean_both, &snippet, &env_map).unwrap();
    assert_eq!(code, 0);
    assert_eq!(combined, "out line\nerr line");

    // Fake lean failing with exit 1 and unknown error -> finalize_lean_probe_outcome fallback diag
    let lean_fail = dir.path().join("lean_fail");
    write_exec_script(
        &lean_fail,
        "#!/bin/sh\ncat >/dev/null\necho 'boom' >&2\nexit 1\n",
    );
    let fail_req = LeanProbeRequest {
        lean_bin: Some(&lean_fail),
        bwrap_bin: None,
        env_map: &env_map,
        runtime_root: None,
        runtime_lib_rel: None,
        required_modules: &["Std".to_string()],
        required_symbols: &["Nat".to_string()],
        extra_prelude: None,
    };
    let fail_out = run_lean_import_and_symbol_probe(&fail_req);
    assert_eq!(fail_out.exit_code, Some(1));
    assert!(!fail_out.errors.is_empty());
    assert!(!fail_out.diagnostics.is_empty());

    // Spawn error -> finalize_lean_probe_outcome Err branch
    let missing_bin = dir.path().join("no_such_lean");
    let err_out = finalize_lean_probe_outcome(
        run_lean_stdin_probe(&missing_bin, "", &env_map),
        BTreeMap::from([("Std".to_string(), false)]),
        BTreeMap::new(),
    );
    assert!(err_out.exit_code.is_none());
    assert!(err_out.errors[0].contains("failed to execute Lean runtime probe"));

    // discover_aeneas_bundle_dir via tools_dir and XDG_CACHE_HOME
    let tools_dir = dir.path().join("tools");
    fs::create_dir_all(tools_dir.join("runtime/aeneas_core")).unwrap();
    let empty_cfg = ResolvedRuntimeConfig::for_profile(RuntimeProfile::AeneasCore);
    if env::var_os("RUST_LEAN_RUNTIME_DIR").is_none() {
        assert_eq!(
            discover_aeneas_bundle_dir(&empty_cfg, &env_map, Some(&tools_dir)),
            Some(tools_dir.join("runtime/aeneas_core"))
        );

        let xdg = dir.path().join("xdg");
        let backend = xdg.join("hax/tools/aeneas/v1/backends/lean");
        fs::create_dir_all(&backend).unwrap();
        let xdg_env = BTreeMap::from([(
            "XDG_CACHE_HOME".to_string(),
            xdg.to_string_lossy().into_owned(),
        )]);
        assert_eq!(
            discover_aeneas_bundle_dir(&empty_cfg, &xdg_env, None),
            Some(backend)
        );
    }

    // Tool lock TOML + bad schema + empty + invalid sha256 + unprobed + unhealthy
    let toml_lock = dir.path().join("lock.toml");
    fs::write(
        &toml_lock,
        format!(
            "schema = \"{TOOL_LOCK_SCHEMA}\"\n[tools.bad_hex]\nsha256 = \"not-hex\"\n[tools.unprobed]\nsha256 = \"{}\"\n[tools.broken]\nsha256 = \"{}\"\n",
            "a".repeat(64),
            "b".repeat(64)
        ),
    )
    .unwrap();
    let mut l_errs = Vec::new();
    let mut l_diags = Vec::new();
    let probed = vec![ToolStatus {
        name: "broken".to_string(),
        found: false,
        path: None,
        version: None,
        sha256: None,
        error: Some("not found".to_string()),
    }];
    verify_tool_lock_against_tools(
        &toml_lock,
        &probed,
        VerificationMode::Critical,
        RuntimeProfile::AeneasCore,
        &mut l_errs,
        &mut l_diags,
    );
    assert!(l_errs.iter().any(|e| e.contains("invalid sha256")));
    assert!(l_errs.iter().any(|e| e.contains("was not probed")));
    assert!(l_errs.iter().any(|e| e.contains("missing or unhealthy")));
    assert!(l_errs
        .iter()
        .any(|e| e.contains("missing required tool entry `nanoda_bin`")));

    let empty_lock = dir.path().join("empty.json");
    fs::write(
        &empty_lock,
        format!("{{\"schema\":\"{TOOL_LOCK_SCHEMA}\",\"tools\":{{}}}}"),
    )
    .unwrap();
    let mut e_errs = Vec::new();
    let mut e_diags = Vec::new();
    verify_tool_lock_against_tools(
        &empty_lock,
        &[],
        VerificationMode::Lightweight,
        RuntimeProfile::MinimalPrelude,
        &mut e_errs,
        &mut e_diags,
    );
    assert!(e_errs.iter().any(|e| e.contains("zero pinned tools")));
}
