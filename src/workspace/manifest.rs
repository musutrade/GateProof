use super::*;

pub(super) fn precheck_raw_manifest_entry_before_read(
    manifest_path: &Path,
) -> Result<PathBuf, WorkspacePrepError> {
    let lex_manifest = resolve_lexical_manifest_path(manifest_path)?;
    let lex_parent = lex_manifest.parent().ok_or_else(|| {
        let msg = format!("manifest has no parent: {}", lex_manifest.display());
        WorkspacePrepError::resolution(Some(lex_manifest.display().to_string()), msg.clone(), msg)
    })?;
    check_manifest_ancestors_before_read(&lex_manifest, lex_parent)?;
    check_file_not_escaping_dir(&lex_manifest, lex_parent, "manifest path")?;
    canonicalize_manifest_file(&lex_manifest, manifest_path)
}

fn resolve_lexical_manifest_path(manifest_path: &Path) -> Result<PathBuf, WorkspacePrepError> {
    let abs_manifest = if manifest_path.is_absolute() {
        manifest_path.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|e| {
                let msg = format!("failed to resolve current directory: {e}");
                WorkspacePrepError::resolution(None, msg.clone(), msg)
            })?
            .join(manifest_path)
    };
    normalize_lexical(&abs_manifest).ok_or_else(|| {
        WorkspacePrepError::escape(
            manifest_path.display().to_string(),
            format!(
                "manifest path `{}` escapes filesystem root",
                manifest_path.display()
            ),
        )
    })
}

fn canonicalize_manifest_file(
    lex_manifest: &Path,
    manifest_path: &Path,
) -> Result<PathBuf, WorkspacePrepError> {
    let canon = fs::canonicalize(lex_manifest).map_err(|e| {
        let msg = format!(
            "failed to resolve manifest {}: {e}",
            manifest_path.display()
        );
        WorkspacePrepError::missing_dep(manifest_path.display().to_string(), msg)
    })?;
    if !canon.is_file() {
        let msg = format!("manifest path is not a file: {}", manifest_path.display());
        return Err(WorkspacePrepError::missing_dep(
            manifest_path.display().to_string(),
            msg,
        ));
    }
    Ok(canon)
}

pub(super) fn check_manifest_ancestors_before_read(
    lex_manifest: &Path,
    lex_parent: &Path,
) -> Result<(), WorkspacePrepError> {
    check_manifest_parent_symlink(lex_parent)?;
    let mut anc = lex_parent.parent();
    while let Some(dir) = anc {
        if check_ancestor_workspace_boundary(dir, lex_manifest)? {
            break;
        }
        anc = dir.parent();
    }
    Ok(())
}

fn check_manifest_parent_symlink(lex_parent: &Path) -> Result<(), WorkspacePrepError> {
    if let Ok(pm) = fs::symlink_metadata(lex_parent) {
        if pm.file_type().is_symlink() {
            let grand = lex_parent.parent().unwrap_or(lex_parent);
            let canon_grand = fs::canonicalize(grand).unwrap_or_else(|_| grand.to_path_buf());
            validate_symlink_stays_inside(lex_parent, &canon_grand, "manifest parent directory")?;
        }
    }
    Ok(())
}

fn check_ancestor_workspace_boundary(
    dir: &Path,
    lex_manifest: &Path,
) -> Result<bool, WorkspacePrepError> {
    let cand = dir.join("Cargo.toml");
    if !is_workspace_toml_candidate(&cand, dir)? {
        return Ok(false);
    }
    let canon_ws = fs::canonicalize(dir).map_err(|e| {
        let msg = format!("failed to canonicalize {}: {e}", dir.display());
        WorkspacePrepError::resolution(Some(dir.display().to_string()), msg.clone(), msg)
    })?;
    verify_no_escaping_symlinks_between_lex(dir, &canon_ws, lex_manifest)?;
    Ok(true)
}

pub(super) fn is_workspace_toml_candidate(
    cand: &Path,
    dir: &Path,
) -> Result<bool, WorkspacePrepError> {
    match fs::symlink_metadata(cand) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => {
            let msg = format!("failed to inspect {}: {e}", cand.display());
            Err(WorkspacePrepError::resolution(
                Some(cand.display().to_string()),
                msg.clone(),
                msg,
            ))
        }
        Ok(meta) => inspect_workspace_toml_meta(cand, dir, &meta),
    }
}

fn inspect_workspace_toml_meta(
    cand: &Path,
    dir: &Path,
    meta: &fs::Metadata,
) -> Result<bool, WorkspacePrepError> {
    if meta.file_type().is_symlink() {
        check_file_not_escaping_dir(cand, dir, "enclosing workspace Cargo.toml")?;
    }
    if !meta.file_type().is_file() && !meta.file_type().is_symlink() {
        return Ok(false);
    }
    let parsed = read_toml_file(cand)?;
    Ok(parsed.get("workspace").is_some())
}

pub(super) fn check_file_not_escaping_dir(
    file_path: &Path,
    dir: &Path,
    label: &str,
) -> Result<(), WorkspacePrepError> {
    let meta = fs::symlink_metadata(file_path).map_err(|e| {
        let msg = format!("manifest not found at {}: {e}", file_path.display());
        WorkspacePrepError::missing_dep(file_path.display().to_string(), msg)
    })?;
    if !meta.file_type().is_file() && !meta.file_type().is_symlink() {
        let msg = format!("path is not a file: {}", file_path.display());
        return Err(WorkspacePrepError::missing_dep(
            file_path.display().to_string(),
            msg,
        ));
    }
    if meta.file_type().is_symlink() {
        let canon_dir = fs::canonicalize(dir).map_err(|e| {
            let msg = format!("failed to canonicalize {}: {e}", dir.display());
            WorkspacePrepError::missing_dep(dir.display().to_string(), msg)
        })?;
        validate_symlink_stays_inside(file_path, &canon_dir, label)?;
    }
    Ok(())
}

pub(super) fn verify_no_escaping_symlinks_between_lex(
    lex_root: &Path,
    canon_root: &Path,
    lex_path: &Path,
) -> Result<(), WorkspacePrepError> {
    let Ok(rel) = lex_path.strip_prefix(lex_root) else {
        return Ok(());
    };
    let mut cur = lex_root.to_path_buf();
    for comp in rel.components() {
        cur.push(comp);
        if !inspect_lex_component_symlink(&cur, canon_root)? {
            return Ok(());
        }
    }
    Ok(())
}

fn inspect_lex_component_symlink(
    cur: &Path,
    canon_root: &Path,
) -> Result<bool, WorkspacePrepError> {
    match fs::symlink_metadata(cur) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => {
            let msg = format!("failed to inspect {}: {e}", cur.display());
            Err(WorkspacePrepError::resolution(
                Some(cur.display().to_string()),
                msg.clone(),
                msg,
            ))
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                validate_symlink_stays_inside(cur, canon_root, "manifest path")?;
            }
            Ok(true)
        }
    }
}

pub(super) fn locate_workspace_and_target(
    manifest_path: &Path,
    package: Option<&str>,
) -> Result<LocatedWorkspace, WorkspacePrepError> {
    let (canon_manifest, manifest_dir, parsed, manifest_sha256) =
        load_initial_manifest(manifest_path)?;
    let (ws_root, is_workspace, ws_parsed) =
        discover_and_verify_workspace(manifest_path, &canon_manifest, &manifest_dir, &parsed)?;
    let target_manifest =
        resolve_target_manifest_safe(&ws_root, &canon_manifest, &parsed, package)?;
    let (has_lockfile, cargo_lock_sha256) = inspect_lockfile_present(&ws_root)?;
    check_optional_root_files(&ws_root)?;

    Ok(LocatedWorkspace {
        ws_root,
        is_workspace,
        ws_parsed,
        target_manifest,
        manifest_sha256,
        has_lockfile,
        cargo_lock_sha256,
    })
}

fn load_initial_manifest(
    manifest_path: &Path,
) -> Result<(PathBuf, PathBuf, toml::Value, String), WorkspacePrepError> {
    let canon_manifest = precheck_raw_manifest_entry_before_read(manifest_path)?;
    let (raw_bytes, parsed) = read_toml_file_with_bytes(&canon_manifest)?;
    let manifest_sha256 = sha256_bytes(&raw_bytes);
    let manifest_dir = manifest_parent_dir(&canon_manifest)?;
    Ok((canon_manifest, manifest_dir, parsed, manifest_sha256))
}

fn discover_and_verify_workspace(
    manifest_path: &Path,
    canon_manifest: &Path,
    manifest_dir: &Path,
    parsed: &toml::Value,
) -> Result<(PathBuf, bool, Option<toml::Value>), WorkspacePrepError> {
    let (ws_root, is_workspace, ws_parsed) =
        discover_workspace_root(canon_manifest, manifest_dir, parsed)?;
    verify_no_escaping_symlinks_between(&ws_root, manifest_path)?;
    precheck_optional_workspace_toml(&ws_root, ws_parsed.as_ref())?;
    Ok((ws_root, is_workspace, ws_parsed))
}

fn precheck_optional_workspace_toml(
    ws_root: &Path,
    ws_parsed: Option<&toml::Value>,
) -> Result<(), WorkspacePrepError> {
    if let Some(ws_toml) = ws_parsed {
        precheck_workspace_root_toml(ws_root, ws_toml)?;
    }
    Ok(())
}

pub(super) fn discover_workspace_root(
    canon_manifest: &Path,
    manifest_dir: &Path,
    parsed: &toml::Value,
) -> Result<(PathBuf, bool, Option<toml::Value>), WorkspacePrepError> {
    if parsed.get("workspace").is_some() {
        return Ok((manifest_dir.to_path_buf(), true, Some(parsed.clone())));
    }
    if let Some(ws_rel) = parsed
        .get("package")
        .and_then(|p| p.get("workspace"))
        .and_then(toml::Value::as_str)
    {
        return resolve_explicit_package_workspace(manifest_dir, ws_rel);
    }
    if let Some((anc_dir, anc_toml)) = find_enclosing_workspace_checked(manifest_dir, parsed)? {
        return Ok((anc_dir, true, Some(anc_toml)));
    }
    let _ = canon_manifest;
    Ok((manifest_dir.to_path_buf(), false, None))
}

pub(super) fn resolve_explicit_package_workspace(
    manifest_dir: &Path,
    ws_rel: &str,
) -> Result<(PathBuf, bool, Option<toml::Value>), WorkspacePrepError> {
    let joined = manifest_dir.join(ws_rel);
    let lex_ws = normalize_lexical(&joined).ok_or_else(|| {
        WorkspacePrepError::escape(
            ws_rel,
            format!("package.workspace `{ws_rel}` escapes filesystem root"),
        )
    })?;
    ensure_enclosing_workspace_dir(manifest_dir, &lex_ws, ws_rel)?;
    let raw_ws_manifest = lex_ws.join("Cargo.toml");
    check_file_not_escaping_dir(&raw_ws_manifest, &lex_ws, "package.workspace Cargo.toml")?;
    let canon_ws = fs::canonicalize(&lex_ws).map_err(|e| {
        let msg = format!("package.workspace `{ws_rel}` cannot be resolved: {e}");
        WorkspacePrepError::missing_dep(joined.display().to_string(), msg)
    })?;
    ensure_enclosing_workspace_dir(manifest_dir, &canon_ws, ws_rel)?;
    let ws_toml = read_workspace_toml_checked(&canon_ws.join("Cargo.toml"))?;
    Ok((canon_ws, true, Some(ws_toml)))
}

fn ensure_enclosing_workspace_dir(
    manifest_dir: &Path,
    candidate_ws: &Path,
    ws_rel: &str,
) -> Result<(), WorkspacePrepError> {
    if !manifest_dir.starts_with(candidate_ws) {
        return Err(WorkspacePrepError::escape(
            ws_rel,
            format!(
                "package.workspace `{ws_rel}` resolves to {} which does not enclose {}",
                candidate_ws.display(),
                manifest_dir.display()
            ),
        ));
    }
    Ok(())
}

fn read_workspace_toml_checked(ws_manifest: &Path) -> Result<toml::Value, WorkspacePrepError> {
    let ws_toml = read_toml_file(ws_manifest)?;
    if ws_toml.get("workspace").is_none() {
        let msg = format!(
            "package.workspace `{}` has no [workspace] section",
            ws_manifest.display()
        );
        return Err(WorkspacePrepError::resolution(
            Some(ws_manifest.display().to_string()),
            msg.clone(),
            msg,
        ));
    }
    Ok(ws_toml)
}

pub(super) fn find_enclosing_workspace_checked(
    manifest_dir: &Path,
    crate_parsed: &toml::Value,
) -> Result<Option<(PathBuf, toml::Value)>, WorkspacePrepError> {
    let mut cur = manifest_dir.parent();
    while let Some(dir) = cur {
        let candidate = dir.join("Cargo.toml");
        if is_workspace_toml_candidate(&candidate, dir)? {
            return inspect_enclosing_workspace_dir(dir, &candidate, manifest_dir, crate_parsed);
        }
        cur = dir.parent();
    }
    Ok(None)
}

fn inspect_enclosing_workspace_dir(
    dir: &Path,
    candidate: &Path,
    manifest_dir: &Path,
    crate_parsed: &toml::Value,
) -> Result<Option<(PathBuf, toml::Value)>, WorkspacePrepError> {
    let parsed = read_toml_file(candidate)?;
    let canon_ws = fs::canonicalize(dir).map_err(|e| {
        let msg = format!("failed to canonicalize {}: {e}", dir.display());
        WorkspacePrepError::resolution(Some(dir.display().to_string()), msg.clone(), msg)
    })?;
    if let Some(ws) = parsed.get("workspace") {
        if is_dir_in_workspace(&canon_ws, ws, manifest_dir, crate_parsed) {
            return Ok(Some((canon_ws, parsed)));
        }
    }
    Ok(None)
}

pub(super) fn is_dir_in_workspace(
    ws_root: &Path,
    ws_table: &toml::Value,
    manifest_dir: &Path,
    crate_parsed: &toml::Value,
) -> bool {
    let Ok(rel) = manifest_dir.strip_prefix(ws_root) else {
        return false;
    };
    let rel_str = rel.to_string_lossy().replace('\\', "/");
    if array_globs_match(ws_table.get("exclude"), &rel_str) {
        return false;
    }
    if array_globs_match(ws_table.get("members"), &rel_str) {
        return true;
    }
    manifest_uses_workspace_or_parent_dep(crate_parsed)
}

fn array_globs_match(val: Option<&toml::Value>, rel_str: &str) -> bool {
    let Some(arr) = val.and_then(toml::Value::as_array) else {
        return false;
    };
    arr.iter()
        .filter_map(toml::Value::as_str)
        .any(|pat| glob_matches_rel(pat, rel_str))
}

pub(super) fn manifest_uses_workspace_or_parent_dep(parsed: &toml::Value) -> bool {
    if package_uses_workspace_inheritance(parsed) {
        return true;
    }
    for key in ALL_DEP_SECTIONS {
        if let Some(tbl) = parsed.get(key).and_then(toml::Value::as_table) {
            if dep_table_uses_workspace_or_parent(tbl) {
                return true;
            }
        }
    }
    false
}

fn package_uses_workspace_inheritance(parsed: &toml::Value) -> bool {
    parsed
        .get("package")
        .and_then(toml::Value::as_table)
        .is_some_and(|pkg| {
            pkg.values()
                .any(|v| v.get("workspace").and_then(toml::Value::as_bool) == Some(true))
        })
}

fn dep_table_uses_workspace_or_parent(tbl: &toml::map::Map<String, toml::Value>) -> bool {
    for dep in tbl.values() {
        if dep.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
            return true;
        }
        if dep
            .get("path")
            .and_then(toml::Value::as_str)
            .is_some_and(|p| p.starts_with(".."))
        {
            return true;
        }
    }
    false
}

pub(super) fn inspect_lockfile_present(
    ws_root: &Path,
) -> Result<(bool, Option<String>), WorkspacePrepError> {
    let lock_path = ws_root.join("Cargo.lock");
    match fs::symlink_metadata(&lock_path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok((false, None)),
        Err(e) => {
            let msg = format!("failed to inspect {}: {e}", lock_path.display());
            Err(WorkspacePrepError::lockfile(
                Some(lock_path.display().to_string()),
                msg.clone(),
                msg,
            ))
        }
        Ok(meta) => read_validated_lockfile(&lock_path, ws_root, &meta),
    }
}

fn read_validated_lockfile(
    lock_path: &Path,
    ws_root: &Path,
    meta: &fs::Metadata,
) -> Result<(bool, Option<String>), WorkspacePrepError> {
    if meta.file_type().is_symlink() {
        validate_symlink_stays_inside(lock_path, ws_root, "Cargo.lock")?;
    }
    let bytes = fs::read(lock_path).map_err(|e| {
        let msg = format!("failed to read {}: {e}", lock_path.display());
        WorkspacePrepError::lockfile(Some(lock_path.display().to_string()), msg.clone(), msg)
    })?;
    Ok((true, Some(sha256_bytes(&bytes))))
}

pub(super) fn check_optional_root_files(ws_root: &Path) -> Result<(), WorkspacePrepError> {
    for rel in [
        "rust-toolchain.toml",
        "rust-toolchain",
        ".cargo",
        ".cargo/config.toml",
        ".cargo/config",
    ] {
        check_single_optional_root_file(ws_root, rel)?;
    }
    Ok(())
}

fn check_single_optional_root_file(ws_root: &Path, rel: &str) -> Result<(), WorkspacePrepError> {
    let p = ws_root.join(rel);
    match fs::symlink_metadata(&p) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => {
            let msg = format!("failed to inspect {}: {e}", p.display());
            Err(WorkspacePrepError::resolution(
                Some(p.display().to_string()),
                msg.clone(),
                msg,
            ))
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                validate_symlink_stays_inside(&p, ws_root, rel)?;
            }
            Ok(())
        }
    }
}

pub(super) fn precheck_workspace_root_toml(
    ws_root: &Path,
    ws_toml: &toml::Value,
) -> Result<(), WorkspacePrepError> {
    precheck_patch_and_replace(ws_root, ws_root, ws_toml, None, true)?;
    if let Some(ws) = ws_toml.get("workspace") {
        precheck_workspace_deps_table(ws_root, ws)?;
        precheck_workspace_member_lists(ws_root, ws)?;
    }
    Ok(())
}

fn precheck_workspace_deps_table(
    ws_root: &Path,
    ws: &toml::Value,
) -> Result<(), WorkspacePrepError> {
    let Some(ws_deps) = ws.get("dependencies").and_then(toml::Value::as_table) else {
        return Ok(());
    };
    for (name, spec) in ws_deps {
        if let Some(path_str) = spec.get("path").and_then(toml::Value::as_str) {
            let label = format!("workspace.dependencies.{name}");
            let dep_dir = validate_path_within_workspace(ws_root, path_str, ws_root, &label, true)?;
            validate_existing_file_inside(&dep_dir.join("Cargo.toml"), ws_root, &label)?;
        }
    }
    Ok(())
}

fn precheck_workspace_member_lists(
    ws_root: &Path,
    ws: &toml::Value,
) -> Result<(), WorkspacePrepError> {
    for (key, must_exist) in [
        ("members", true),
        ("default-members", true),
        ("exclude", false),
    ] {
        let Some(arr) = ws.get(key).and_then(toml::Value::as_array) else {
            continue;
        };
        for item in arr {
            let pat = item.as_str().ok_or_else(|| {
                let msg = format!("non-string entry in [workspace].{key}");
                WorkspacePrepError::resolution(None, msg.clone(), msg)
            })?;
            validate_member_pattern_within_workspace(ws_root, pat, key, must_exist)?;
        }
    }
    Ok(())
}

pub(super) fn precheck_patch_and_replace(
    manifest_dir: &Path,
    ws_root: &Path,
    parsed: &toml::Value,
    mut queue: Option<&mut VecDeque<(PathBuf, bool)>>,
    strict_dep: bool,
) -> Result<(), WorkspacePrepError> {
    precheck_patch_table(
        manifest_dir,
        ws_root,
        parsed,
        queue.as_deref_mut(),
        strict_dep,
    )?;
    precheck_replace_table(manifest_dir, ws_root, parsed, queue, strict_dep)
}

fn precheck_patch_table(
    manifest_dir: &Path,
    ws_root: &Path,
    parsed: &toml::Value,
    mut queue: Option<&mut VecDeque<(PathBuf, bool)>>,
    strict_dep: bool,
) -> Result<(), WorkspacePrepError> {
    let Some(patch_tbl) = parsed.get("patch").and_then(toml::Value::as_table) else {
        return Ok(());
    };
    for (source_key, entries) in patch_tbl {
        let Some(entries_tbl) = entries.as_table() else {
            continue;
        };
        for (pkg_name, spec) in entries_tbl {
            let label = format!("patch.{source_key}.{pkg_name}");
            precheck_patch_entry(
                manifest_dir,
                ws_root,
                spec,
                &label,
                queue.as_deref_mut(),
                strict_dep,
            )?;
        }
    }
    Ok(())
}

fn precheck_replace_table(
    manifest_dir: &Path,
    ws_root: &Path,
    parsed: &toml::Value,
    mut queue: Option<&mut VecDeque<(PathBuf, bool)>>,
    strict_dep: bool,
) -> Result<(), WorkspacePrepError> {
    let Some(replace_tbl) = parsed.get("replace").and_then(toml::Value::as_table) else {
        return Ok(());
    };
    for (spec_key, spec) in replace_tbl {
        let label = format!("replace.{spec_key}");
        precheck_patch_entry(
            manifest_dir,
            ws_root,
            spec,
            &label,
            queue.as_deref_mut(),
            strict_dep,
        )?;
    }
    Ok(())
}

pub(super) fn precheck_patch_entry(
    manifest_dir: &Path,
    ws_root: &Path,
    spec: &toml::Value,
    label: &str,
    queue: Option<&mut VecDeque<(PathBuf, bool)>>,
    strict_dep: bool,
) -> Result<(), WorkspacePrepError> {
    if spec.get("git").is_some() {
        let msg = format!("unsupported git override in `{label}` (offline-only policy)");
        return Err(WorkspacePrepError::unsupported_dep(
            Some(label.to_string()),
            msg.clone(),
            msg,
        ));
    }
    if let Some(path_str) = spec.get("path").and_then(toml::Value::as_str) {
        let dep_dir = validate_path_within_workspace(manifest_dir, path_str, ws_root, label, true)?;
        let dep_manifest =
            validate_existing_file_inside(&dep_dir.join("Cargo.toml"), ws_root, label)?;
        if let Some(q) = queue {
            q.push_back((dep_manifest, strict_dep));
        }
    }
    Ok(())
}
