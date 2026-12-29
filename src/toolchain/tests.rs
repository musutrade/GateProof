use super::*;
use tempfile::tempdir;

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
        fs::write(exe, "#!/bin/sh\necho ok\n").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(exe, fs::Permissions::from_mode(0o755)).unwrap();
        }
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
}
