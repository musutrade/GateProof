#![cfg(test)]

use super::*;
use crate::cli::{DoctorArgs, OutputFormat, ToolchainArgs, VerificationMode};
use crate::runtime::{ResolvedRuntimeConfig, RuntimeProfile, TOOL_LOCK_SCHEMA};
use tempfile::tempdir;

fn write_exec(path: &Path, script: &str) {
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

fn make_fake_toolchain_dir(dir: &Path, bwrap_smoke_ok: bool, nanoda_ok: bool) -> ResolvedToolchain {
    let lean_bin = dir.join("lean-4.36.0-linux/bin");
    fs::create_dir_all(&lean_bin).unwrap();
    let bin = dir.join("bin");
    fs::create_dir_all(&bin).unwrap();
    let cache = dir.join("cache/hax");
    fs::create_dir_all(&cache).unwrap();
    fs::create_dir_all(dir.join("data")).unwrap();
    fs::create_dir_all(dir.join("rustup")).unwrap();

    write_exec(&bin.join("cargo"), "#!/bin/sh\necho 'cargo 1.86.0'\n");
    write_exec(&bin.join("rustc"), "#!/bin/sh\necho 'rustc 1.86.0'\n");
    write_exec(
        &bin.join("cargo-hax"),
        "#!/bin/sh\necho 'hax version=0.5.1'\n",
    );
    write_exec(&bin.join("charon"), "#!/bin/sh\necho '0.1.333'\n");
    write_exec(&bin.join("aeneas"), "#!/bin/sh\necho 'aeneas build-1'\n");
    write_exec(
        &lean_bin.join("lean"),
        "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo 'Lean (version 4.36.0)'; exit 0; fi\ncat >/dev/null\nexit 0\n",
    );
    write_exec(
        &lean_bin.join("lake"),
        "#!/bin/sh\necho 'Lake version 5.0.0'\n",
    );
    let bwrap_script = if bwrap_smoke_ok {
        "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo 'bubblewrap 0.9.0'; exit 0; fi\nexit 0\n"
    } else {
        "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo 'bubblewrap 0.9.0'; exit 0; fi\necho 'userns denied' >&2\nexit 1\n"
    };
    write_exec(&bin.join("bwrap"), bwrap_script);
    let nanoda_script = if nanoda_ok {
        "#!/bin/sh\nprintf '\\n  nanoda_bin 0.4.17\\nusage\\n'\nexit 0\n"
    } else {
        "#!/bin/sh\necho 'nanoda crashed' >&2\nexit 2\n"
    };
    write_exec(&lean_bin.join("nanoda_bin"), nanoda_script);

    let args = ToolchainArgs {
        tools_dir: Some(dir.to_path_buf()),
        cargo: Some(bin.join("cargo")),
        rustc: Some(bin.join("rustc")),
        cargo_hax: Some(bin.join("cargo-hax")),
        lean: Some(lean_bin.join("lean")),
        lake: Some(lean_bin.join("lake")),
        bwrap: Some(bin.join("bwrap")),
        nanoda: Some(lean_bin.join("nanoda_bin")),
        ..ToolchainArgs::default()
    };
    let mut resolved = discover_toolchain(&args);
    resolved.charon = Some(bin.join("charon"));
    resolved.aeneas = Some(bin.join("aeneas"));
    resolved.conflicts.clear();
    resolved
}

#[test]
fn discovers_lean_versioned_subdir_in_tools_dir() {
    let dir = tempdir().unwrap();
    let lean_bin = dir.path().join("lean-4.36.0-linux/bin");
    fs::create_dir_all(&lean_bin).unwrap();
    let cache = dir.path().join("cache/hax");
    fs::create_dir_all(&cache).unwrap();

    let lean_exe = lean_bin.join("lean");
    let lake_exe = lean_bin.join("lake");
    let nanoda_exe = lean_bin.join("nanoda_bin");
    let hax_exe = dir.path().join("cargo-hax");
    for exe in [&lean_exe, &lake_exe, &nanoda_exe, &hax_exe] {
        write_exec(exe, "#!/bin/sh\necho ok\n");
    }

    let args = ToolchainArgs {
        tools_dir: Some(dir.path().to_path_buf()),
        ..ToolchainArgs::default()
    };
    let resolved = discover_toolchain(&args);
    assert_eq!(resolved.lean.as_deref(), Some(lean_exe.as_path()));
    assert_eq!(resolved.lake.as_deref(), Some(lake_exe.as_path()));
    assert_eq!(resolved.nanoda.as_deref(), Some(nanoda_exe.as_path()));
    assert_eq!(resolved.cargo_hax.as_deref(), Some(hax_exe.as_path()));
    assert_eq!(
        resolved.env.get("XDG_CACHE_HOME").map(String::as_str),
        Some(dir.path().join("cache").to_str().unwrap())
    );
}

#[test]
fn normalize_hax_cache_accepts_either_parent_or_hax_leaf() {
    let dir = tempdir().unwrap();
    let hax_leaf = dir.path().join("hax");
    fs::create_dir_all(&hax_leaf).unwrap();
    assert_eq!(normalize_hax_cache_home(dir.path()), dir.path());
    assert_eq!(normalize_hax_cache_home(&hax_leaf), dir.path());
    let plain = dir.path().join("plain");
    fs::create_dir_all(&plain).unwrap();
    assert_eq!(normalize_hax_cache_home(&plain), plain);
}

#[test]
fn doctor_runs_offline_across_modes_tool_lock_and_formats() {
    let dir = tempdir().unwrap();
    let mut tc = make_fake_toolchain_dir(dir.path(), true, true);

    let light = run_doctor(&tc);
    assert!(light.healthy, "lightweight doctor failed: {light:?}");
    assert_eq!(light.mode, VerificationMode::Lightweight);
    assert!(!light.tools.iter().any(|t| t.name == "lake"));

    let strict = run_doctor_for_mode(&tc, VerificationMode::Strict);
    assert!(strict.healthy, "strict doctor failed: {strict:?}");
    assert!(strict.tools.iter().any(|t| t.name == "lake"));
    assert!(strict.tools.iter().any(|t| t.name == "bwrap"));
    assert!(!strict.tools.iter().any(|t| t.name == "nanoda_bin"));

    let critical = run_doctor_for_profile(
        &tc,
        VerificationMode::Critical,
        &ResolvedRuntimeConfig::default(),
    );
    assert!(critical.healthy, "critical doctor failed: {critical:?}");
    let nanoda_status = critical
        .tools
        .iter()
        .find(|t| t.name == "nanoda_bin")
        .unwrap();
    assert_eq!(nanoda_status.version.as_deref(), Some("nanoda_bin 0.4.17"));

    // Wire tool_lock via toolchain.tool_lock and verify formatting (text & json)
    let lock_path = dir.path().join("tool-lock.json");
    let mut tools_map = serde_json::Map::new();
    for t in &critical.tools {
        if matches!(
            t.name.as_str(),
            "cargo-hax" | "charon" | "aeneas" | "lean" | "lake" | "nanoda_bin"
        ) {
            tools_map.insert(
                t.name.clone(),
                serde_json::json!({
                    "version": t.version.as_deref().unwrap_or(""),
                    "sha256": t.sha256.as_deref().unwrap_or(""),
                }),
            );
        }
    }
    fs::write(
        &lock_path,
        serde_json::to_string_pretty(&serde_json::json!({
            "schema": TOOL_LOCK_SCHEMA,
            "tools": tools_map,
        }))
        .unwrap(),
    )
    .unwrap();
    tc.tool_lock = Some(lock_path);
    let (locked_report, _) = run_doctor_with_inspection(
        &tc,
        VerificationMode::Critical,
        &ResolvedRuntimeConfig::default(),
    );
    assert!(locked_report.healthy, "locked report: {locked_report:?}");
    assert!(locked_report.tool_lock_sha256.is_some());

    let text_out = format_doctor_report(
        &locked_report,
        &DoctorArgs {
            format: OutputFormat::Text,
            mode: VerificationMode::Critical,
            runtime_profile: RuntimeProfile::MinimalPrelude,
            check_symbols: Vec::new(),
        },
    )
    .unwrap();
    assert!(text_out.contains("[OK]"));
    assert!(text_out.contains("nanoda_bin"));

    let json_out = format_doctor_report(
        &locked_report,
        &DoctorArgs {
            format: OutputFormat::Json,
            mode: VerificationMode::Critical,
            runtime_profile: RuntimeProfile::MinimalPrelude,
            check_symbols: Vec::new(),
        },
    )
    .unwrap();
    assert!(json_out.contains("gateprobes-rust-lean-doctor/v1"));
}

#[test]
fn doctor_handles_bwrap_smoke_failure_nanoda_failures_and_conflicts() {
    let dir = tempdir().unwrap();
    let mut tc = make_fake_toolchain_dir(dir.path(), false, false);
    tc.conflicts.push((
        "cargo".to_string(),
        "explicit cargo conflicts with rustup".to_string(),
    ));

    let (report, inspection) = run_doctor_with_inspection(
        &tc,
        VerificationMode::Critical,
        &ResolvedRuntimeConfig::default(),
    );
    assert!(!report.healthy);
    assert!(!inspection.report.healthy);
    let bwrap_st = report.tools.iter().find(|t| t.name == "bwrap").unwrap();
    assert!(bwrap_st
        .error
        .as_deref()
        .unwrap_or("")
        .contains("bwrap sandbox smoke test failed"));
    let nanoda_st = report
        .tools
        .iter()
        .find(|t| t.name == "nanoda_bin")
        .unwrap();
    assert!(nanoda_st
        .error
        .as_deref()
        .unwrap_or("")
        .contains("`nanoda_bin --help` failed"));

    let text_out = render_doctor_text(&report);
    assert!(text_out.contains("[FAIL]"));

    // Missing and spawn-error nanoda & bwrap probes
    let missing_nanoda = probe_nanoda(None, &tc.env);
    assert!(!missing_nanoda.found);
    let bad_path = dir.path().join("nonexistent-bin");
    let spawn_err_nanoda = probe_nanoda(Some(&bad_path), &tc.env);
    assert!(!spawn_err_nanoda.found);
    assert!(spawn_err_nanoda.error.is_some());

    let missing_bwrap = probe_bwrap(None, &tc.env);
    assert!(!missing_bwrap.found);
    let smoke_spawn_err = run_bwrap_smoke_test(
        &bad_path,
        &tc.env,
        ToolStatus {
            name: "bwrap".to_string(),
            found: true,
            path: Some(bad_path.display().to_string()),
            version: Some("0.9".to_string()),
            sha256: None,
            error: None,
        },
    );
    assert!(smoke_spawn_err
        .error
        .as_deref()
        .unwrap_or("")
        .contains("smoke test error"));
}

#[test]
fn resolves_rustup_toolchains_xdg_cache_and_conflicts() {
    let dir = tempdir().unwrap();
    let rustup_home = dir.path().join("rustup");
    let exact_bin = rustup_home.join("toolchains/nightly-2025-01-01/bin");
    let pref_bin = rustup_home.join("toolchains/stable-x86_64/bin");
    write_exec(&exact_bin.join("cargo"), "#!/bin/sh\necho ok\n");
    write_exec(&exact_bin.join("rustc"), "#!/bin/sh\necho ok\n");
    write_exec(&pref_bin.join("cargo"), "#!/bin/sh\necho ok\n");
    write_exec(&pref_bin.join("rustc"), "#!/bin/sh\necho ok\n");

    assert_eq!(
        resolve_rustup_toolchain_bin(Some(&rustup_home), Some("nightly-2025-01-01")),
        Some(exact_bin.clone())
    );
    assert_eq!(
        resolve_rustup_toolchain_bin(Some(&rustup_home), Some("stable")),
        Some(pref_bin.clone())
    );
    assert_eq!(
        resolve_rustup_toolchain_bin(Some(&rustup_home), Some("unknown")),
        None
    );

    // Ambiguous double match -> None
    let pref_bin2 = rustup_home.join("toolchains/stable-aarch64/bin");
    write_exec(&pref_bin2.join("cargo"), "#!/bin/sh\necho ok\n");
    write_exec(&pref_bin2.join("rustc"), "#!/bin/sh\necho ok\n");
    assert_eq!(
        resolve_rustup_toolchain_bin(Some(&rustup_home), Some("stable")),
        None
    );

    // Explicit cargo/rustc conflict with rustup toolchain AND unresolved toolchain
    let alt_bin = dir.path().join("alt_bin");
    write_exec(&alt_bin.join("cargo"), "#!/bin/sh\necho ok\n");
    write_exec(&alt_bin.join("rustc"), "#!/bin/sh\necho ok\n");
    let args_conflict = ToolchainArgs {
        cargo: Some(alt_bin.join("cargo")),
        rustc: Some(alt_bin.join("rustc")),
        ..ToolchainArgs::default()
    };
    let conflicts = evaluate_cargo_rustc_conflicts_for_test(
        &args_conflict,
        Some(&rustup_home),
        Some("nightly-2025-01-01"),
    );
    assert!(conflicts
        .iter()
        .any(|(t, msg)| t == "cargo" && msg.contains("conflicts with RUSTUP_TOOLCHAIN")));
    let unresolved_conflicts = evaluate_cargo_rustc_conflicts_for_test(
        &args_conflict,
        Some(&rustup_home),
        Some("nonexistent-tc"),
    );
    assert!(unresolved_conflicts
        .iter()
        .any(|(t, msg)| t == "cargo" && msg.contains("cannot be reconciled")));

    // resolve_xdg_cache_home branches: explicit hax_cache_dir, tools_dir/cache, sibling cache
    let hax_dir = dir.path().join("explicit_cache/hax");
    fs::create_dir_all(&hax_dir).unwrap();
    let args_explicit = ToolchainArgs {
        hax_cache_dir: Some(hax_dir.clone()),
        ..ToolchainArgs::default()
    };
    assert_eq!(
        resolve_xdg_cache_home(&args_explicit, None),
        Some(dir.path().join("explicit_cache"))
    );

    let sibling_parent = dir.path().join("hax_sibling");
    fs::create_dir_all(sibling_parent.join("cache/hax")).unwrap();
    let sibling_hax = sibling_parent.join("cargo-hax");
    write_exec(&sibling_hax, "#!/bin/sh\necho ok\n");
    let res_sibling = resolve_xdg_cache_home(&ToolchainArgs::default(), Some(&sibling_hax));
    if !existing_xdg_has_hax() {
        assert_eq!(res_sibling, Some(sibling_parent.join("cache")));
    }

    // resolve_real_rustup prefers non-script binary over #! wrapper
    let wrap_dir = dir.path().join("wrap");
    let real_dir = dir.path().join("real");
    write_exec(&wrap_dir.join("rustup"), "#!/bin/sh\necho wrap\n");
    write_exec(&real_dir.join("rustup"), "\x7fELFbinary");
    assert_eq!(
        resolve_real_rustup(&[wrap_dir.clone(), real_dir.clone()]),
        Some(real_dir.join("rustup"))
    );
    assert_eq!(
        resolve_real_rustup(std::slice::from_ref(&wrap_dir)),
        Some(wrap_dir.join("rustup"))
    );

    // insert_xdg_data_and_rustup_env with tools_dir/data and tools_dir/rustup
    let td = dir.path().join("td");
    fs::create_dir_all(td.join("data")).unwrap();
    fs::create_dir_all(td.join("rustup")).unwrap();
    let mut env_map = BTreeMap::new();
    insert_xdg_data_and_rustup_env(
        &ToolchainArgs {
            tools_dir: Some(td),
            ..ToolchainArgs::default()
        },
        &mut env_map,
    );
    assert!(env_map.contains_key("RUSTUP_HOME"));
}
