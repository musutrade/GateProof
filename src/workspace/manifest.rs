use super::*;

pub(super) fn precheck_raw_manifest_entry_before_read(
    manifest_path: &Path,
) -> Result<PathBuf, WorkspacePrepError> {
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
    let lex_manifest = normalize_lexical(&abs_manifest).ok_or_else(|| {
        WorkspacePrepError::escape(
            manifest_path.display().to_string(),
            format!(
                "manifest path `{}` escapes filesystem root",
                manifest_path.display()
            ),
        )
    })?;
    let lex_parent = lex_manifest.parent().ok_or_else(|| {
        let msg = format!("manifest has no parent: {}", lex_manifest.display());
        WorkspacePrepError::resolution(Some(lex_manifest.display().to_string()), msg.clone(), msg)
    })?;
    check_manifest_ancestors_before_read(&lex_manifest, lex_parent)?;
    check_file_not_escaping_dir(&lex_manifest, lex_parent, "manifest path")?;
    let canon = fs::canonicalize(&lex_manifest).map_err(|e| {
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
    if let Ok(pm) = fs::symlink_metadata(lex_parent) {
        if pm.file_type().is_symlink() {
            let grand = lex_parent.parent().unwrap_or(lex_parent);
            let canon_grand = fs::canonicalize(grand).unwrap_or_else(|_| grand.to_path_buf());
            validate_symlink_stays_inside(lex_parent, &canon_grand, "manifest parent directory")?;
        }
    }
    let mut anc = lex_parent.parent();
    while let Some(dir) = anc {
        let cand = dir.join("Cargo.toml");
        if is_workspace_toml_candidate(&cand, dir)? {
            let canon_ws = fs::canonicalize(dir).map_err(|e| {
                let msg = format!("failed to canonicalize {}: {e}", dir.display());
                WorkspacePrepError::resolution(Some(dir.display().to_string()), msg.clone(), msg)
            })?;
            verify_no_escaping_symlinks_between_lex(dir, &canon_ws, lex_manifest)?;
            break;
        }
        anc = dir.parent();
    }
    Ok(())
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
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                check_file_not_escaping_dir(cand, dir, "enclosing workspace Cargo.toml")?;
            }
            if !meta.file_type().is_file() && !meta.file_type().is_symlink() {
                return Ok(false);
            }
            let parsed = read_toml_file(cand)?;
            Ok(parsed.get("workspace").is_some())
        }
    }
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
        match fs::symlink_metadata(&cur) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => {
                let msg = format!("failed to inspect {}: {e}", cur.display());
                return Err(WorkspacePrepError::resolution(
                    Some(cur.display().to_string()),
                    msg.clone(),
                    msg,
                ));
            }
            Ok(meta) if meta.file_type().is_symlink() => {
                validate_symlink_stays_inside(&cur, canon_root, "manifest path")?;
            }
            Ok(_) => {}
        }
    }
    Ok(())
}

pub(super) fn locate_workspace_and_target(
    manifest_path: &Path,
    package: Option<&str>,
) -> Result<LocatedWorkspace, WorkspacePrepError> {
    let canon_manifest = precheck_raw_manifest_entry_before_read(manifest_path)?;
    let (raw_bytes, parsed) = read_toml_file_with_bytes(&canon_manifest)?;
    let manifest_sha256 = sha256_bytes(&raw_bytes);
    let manifest_dir = canon_manifest
        .parent()
        .ok_or_else(|| {
            let msg = format!("manifest has no parent: {}", canon_manifest.display());
            WorkspacePrepError::resolution(
                Some(canon_manifest.display().to_string()),
                msg.clone(),
                msg,
            )
        })?
        .to_path_buf();

    let (ws_root, is_workspace, ws_parsed) =
        discover_workspace_root(&canon_manifest, &manifest_dir, &parsed)?;
    verify_no_escaping_symlinks_between(&ws_root, manifest_path)?;

    if let Some(ref ws_toml) = ws_parsed {
        precheck_workspace_root_toml(&ws_root, ws_toml)?;
    }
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
    if !manifest_dir.starts_with(&lex_ws) {
        return Err(WorkspacePrepError::escape(
            ws_rel,
            format!(
                "package.workspace `{ws_rel}` resolves to {} which does not enclose {}",
                lex_ws.display(),
                manifest_dir.display()
            ),
        ));
    }
    let raw_ws_manifest = lex_ws.join("Cargo.toml");
    check_file_not_escaping_dir(&raw_ws_manifest, &lex_ws, "package.workspace Cargo.toml")?;
    let canon_ws = fs::canonicalize(&lex_ws).map_err(|e| {
        let msg = format!("package.workspace `{ws_rel}` cannot be resolved: {e}");
        WorkspacePrepError::missing_dep(joined.display().to_string(), msg)
    })?;
    if !manifest_dir.starts_with(&canon_ws) {
        return Err(WorkspacePrepError::escape(
            ws_rel,
            format!(
                "package.workspace `{ws_rel}` resolves to {} which does not enclose {}",
                canon_ws.display(),
                manifest_dir.display()
            ),
        ));
    }
    let ws_manifest = canon_ws.join("Cargo.toml");
    let ws_toml = read_toml_file(&ws_manifest)?;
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
    Ok((canon_ws, true, Some(ws_toml)))
}

pub(super) fn find_enclosing_workspace_checked(
    manifest_dir: &Path,
    crate_parsed: &toml::Value,
) -> Result<Option<(PathBuf, toml::Value)>, WorkspacePrepError> {
    let mut cur = manifest_dir.parent();
    while let Some(dir) = cur {
        let candidate = dir.join("Cargo.toml");
        if is_workspace_toml_candidate(&candidate, dir)? {
            let parsed = read_toml_file(&candidate)?;
            let canon_ws = fs::canonicalize(dir).map_err(|e| {
                let msg = format!("failed to canonicalize {}: {e}", dir.display());
                WorkspacePrepError::resolution(Some(dir.display().to_string()), msg.clone(), msg)
            })?;
            if let Some(ws) = parsed.get("workspace") {
                if is_dir_in_workspace(&canon_ws, ws, manifest_dir, crate_parsed) {
                    return Ok(Some((canon_ws, parsed)));
                }
            }
            return Ok(None);
        }
        cur = dir.parent();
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
    if let Some(excludes) = ws_table.get("exclude").and_then(toml::Value::as_array) {
        for ex in excludes.iter().filter_map(toml::Value::as_str) {
            if glob_matches_rel(ex, &rel_str) {
                return false;
            }
        }
    }
    if let Some(members) = ws_table.get("members").and_then(toml::Value::as_array) {
        for m in members.iter().filter_map(toml::Value::as_str) {
            if glob_matches_rel(m, &rel_str) {
                return true;
            }
        }
    }
    manifest_uses_workspace_or_parent_dep(crate_parsed)
}

pub(super) fn manifest_uses_workspace_or_parent_dep(parsed: &toml::Value) -> bool {
    if let Some(pkg) = parsed.get("package").and_then(toml::Value::as_table) {
        if pkg
            .values()
            .any(|v| v.get("workspace").and_then(toml::Value::as_bool) == Some(true))
        {
            return true;
        }
    }
    for key in ALL_DEP_SECTIONS {
        if let Some(tbl) = parsed.get(key).and_then(toml::Value::as_table) {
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
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                validate_symlink_stays_inside(&lock_path, ws_root, "Cargo.lock")?;
            }
            let bytes = fs::read(&lock_path).map_err(|e| {
                let msg = format!("failed to read {}: {e}", lock_path.display());
                WorkspacePrepError::lockfile(
                    Some(lock_path.display().to_string()),
                    msg.clone(),
                    msg,
                )
            })?;
            Ok((true, Some(sha256_bytes(&bytes))))
        }
    }
}

pub(super) fn check_optional_root_files(ws_root: &Path) -> Result<(), WorkspacePrepError> {
    for rel in [
        "rust-toolchain.toml",
        "rust-toolchain",
        ".cargo",
        ".cargo/config.toml",
        ".cargo/config",
    ] {
        let p = ws_root.join(rel);
        match fs::symlink_metadata(&p) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                let msg = format!("failed to inspect {}: {e}", p.display());
                return Err(WorkspacePrepError::resolution(
                    Some(p.display().to_string()),
                    msg.clone(),
                    msg,
                ));
            }
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    validate_symlink_stays_inside(&p, ws_root, rel)?;
                }
            }
        }
    }
    Ok(())
}

pub(super) fn precheck_workspace_root_toml(
    ws_root: &Path,
    ws_toml: &toml::Value,
) -> Result<(), WorkspacePrepError> {
    precheck_patch_and_replace(ws_root, ws_root, ws_toml, None, true)?;
    if let Some(ws) = ws_toml.get("workspace") {
        if let Some(ws_deps) = ws.get("dependencies").and_then(toml::Value::as_table) {
            for (name, spec) in ws_deps {
                if let Some(path_str) = spec.get("path").and_then(toml::Value::as_str) {
                    let label = format!("workspace.dependencies.{name}");
                    let dep_dir =
                        validate_path_within_workspace(ws_root, path_str, ws_root, &label, true)?;
                    validate_existing_file_inside(&dep_dir.join("Cargo.toml"), ws_root, &label)?;
                }
            }
        }
        for (key, must_exist) in [
            ("members", true),
            ("default-members", true),
            ("exclude", false),
        ] {
            if let Some(arr) = ws.get(key).and_then(toml::Value::as_array) {
                for item in arr {
                    let pat = item.as_str().ok_or_else(|| {
                        let msg = format!("non-string entry in [workspace].{key}");
                        WorkspacePrepError::resolution(None, msg.clone(), msg)
                    })?;
                    validate_member_pattern_within_workspace(ws_root, pat, key, must_exist)?;
                }
            }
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
    if let Some(patch_tbl) = parsed.get("patch").and_then(toml::Value::as_table) {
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
    }
    if let Some(replace_tbl) = parsed.get("replace").and_then(toml::Value::as_table) {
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

pub(super) fn resolve_target_manifest_safe(
    ws_root: &Path,
    canon_manifest: &Path,
    parsed: &toml::Value,
    package: Option<&str>,
) -> Result<PathBuf, WorkspacePrepError> {
    if let Some(name) = parsed
        .get("package")
        .and_then(|p| p.get("name"))
        .and_then(toml::Value::as_str)
    {
        if package.is_none() || package == Some(name) {
            return Ok(canon_manifest.to_path_buf());
        }
        if parsed.get("workspace").is_none() {
            let wanted = package.unwrap_or_default();
            let msg =
                format!("manifest package `{name}` does not match requested package `{wanted}`");
            return Err(WorkspacePrepError::resolution(
                Some(canon_manifest.display().to_string()),
                msg.clone(),
                msg,
            ));
        }
    }
    let wanted = package.ok_or_else(|| {
        let msg = "workspace manifest requires `--package` / `crate.package`".to_string();
        WorkspacePrepError::resolution(Some(canon_manifest.display().to_string()), msg.clone(), msg)
    })?;
    let members = expand_workspace_members(ws_root, parsed)?;
    for member_dir in members {
        let cand = member_dir.join("Cargo.toml");
        let Some(safe_cand) =
            validate_member_manifest_if_present(&cand, ws_root, "workspace member Cargo.toml")?
        else {
            continue;
        };
        let m_toml = read_toml_file(&safe_cand)?;
        let pkg_name = m_toml
            .get("package")
            .and_then(|p| p.get("name"))
            .and_then(toml::Value::as_str);
        if pkg_name == Some(wanted) {
            return Ok(safe_cand);
        }
    }
    let msg = format!("package `{wanted}` not found in workspace members");
    Err(WorkspacePrepError::missing_dep(wanted, msg))
}

pub(super) fn validate_member_manifest_if_present(
    cand: &Path,
    ws_root: &Path,
    label: &str,
) -> Result<Option<PathBuf>, WorkspacePrepError> {
    match fs::symlink_metadata(cand) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => {
            let msg = format!("failed to inspect {}: {e}", cand.display());
            Err(WorkspacePrepError::resolution(
                Some(cand.display().to_string()),
                msg.clone(),
                msg,
            ))
        }
        Ok(meta) => {
            if meta.file_type().is_dir() {
                return Ok(None);
            }
            let canon = validate_existing_file_inside(cand, ws_root, label)?;
            Ok(Some(canon))
        }
    }
}

pub(super) fn expand_workspace_members(
    ws_root: &Path,
    ws_toml: &toml::Value,
) -> Result<Vec<PathBuf>, WorkspacePrepError> {
    let Some(members) = ws_toml
        .get("workspace")
        .and_then(|w| w.get("members"))
        .and_then(toml::Value::as_array)
    else {
        return Ok(Vec::new());
    };
    let mut excludes: Vec<&str> = Vec::new();
    if let Some(arr) = ws_toml
        .get("workspace")
        .and_then(|w| w.get("exclude"))
        .and_then(toml::Value::as_array)
    {
        for item in arr {
            let ex = item.as_str().ok_or_else(|| {
                let msg = "non-string entry in [workspace].exclude".to_string();
                WorkspacePrepError::resolution(None, msg.clone(), msg)
            })?;
            validate_member_pattern_within_workspace(ws_root, ex, "exclude", false)?;
            excludes.push(ex);
        }
    }
    let mut dirs = BTreeSet::new();
    for item in members {
        let pat = item.as_str().ok_or_else(|| {
            let msg = "non-string entry in [workspace].members".to_string();
            WorkspacePrepError::resolution(None, msg.clone(), msg)
        })?;
        expand_member_pattern(ws_root, pat, &excludes, &mut dirs)?;
    }
    Ok(dirs.into_iter().collect())
}

pub(super) fn validate_member_pattern_within_workspace(
    ws_root: &Path,
    pat: &str,
    field: &str,
    must_exist: bool,
) -> Result<(), WorkspacePrepError> {
    if pat.is_empty() || Path::new(pat).is_absolute() {
        return Err(WorkspacePrepError::escape(
            pat,
            format!("[workspace].{field} entry `{pat}` must be a workspace-relative path"),
        ));
    }
    for comp in Path::new(pat).components() {
        if matches!(
            comp,
            Component::ParentDir | Component::RootDir | Component::Prefix(_)
        ) {
            return Err(WorkspacePrepError::escape(
                pat,
                format!(
                    "[workspace].{field} entry `{pat}` escapes workspace root {}",
                    ws_root.display()
                ),
            ));
        }
    }
    let label = format!("workspace.{field}");
    if !pat.contains('*') && !pat.contains('?') {
        validate_path_within_workspace(ws_root, pat, ws_root, &label, must_exist)?;
    } else if let Some(prefix) = static_glob_prefix(pat) {
        validate_path_within_workspace(ws_root, &prefix, ws_root, &label, false)?;
    }
    Ok(())
}

pub(super) fn static_glob_prefix(pat: &str) -> Option<String> {
    let mut parts = Vec::new();
    for seg in pat.split('/') {
        if seg.contains('*') || seg.contains('?') {
            break;
        }
        if !seg.is_empty() {
            parts.push(seg);
        }
    }
    (!parts.is_empty()).then(|| parts.join("/"))
}

pub(super) fn expand_member_pattern(
    ws_root: &Path,
    pat: &str,
    excludes: &[&str],
    out: &mut BTreeSet<PathBuf>,
) -> Result<(), WorkspacePrepError> {
    validate_member_pattern_within_workspace(ws_root, pat, "members", true)?;
    if !pat.contains('*') && !pat.contains('?') {
        let dir = validate_path_within_workspace(ws_root, pat, ws_root, "workspace.members", true)?;
        let rel = rel_slash(ws_root, &dir);
        if !excludes.iter().any(|ex| glob_matches_rel(ex, &rel)) {
            out.insert(dir);
        }
        return Ok(());
    }
    let mut candidates = Vec::new();
    collect_dirs_matching_glob(ws_root, ws_root, pat, &mut candidates)?;
    for dir in candidates {
        let rel = rel_slash(ws_root, &dir);
        if excludes.iter().any(|ex| glob_matches_rel(ex, &rel)) {
            continue;
        }
        if validate_member_manifest_if_present(
            &dir.join("Cargo.toml"),
            ws_root,
            "workspace.members",
        )?
        .is_some()
        {
            out.insert(dir);
        }
    }
    Ok(())
}

pub(super) fn collect_dirs_matching_glob(
    ws_root: &Path,
    cur: &Path,
    pat: &str,
    out: &mut Vec<PathBuf>,
) -> Result<(), WorkspacePrepError> {
    let entries = fs::read_dir(cur).map_err(|e| {
        let msg = format!("failed to read directory {}: {e}", cur.display());
        WorkspacePrepError::resolution(Some(cur.display().to_string()), msg.clone(), msg)
    })?;
    for entry in entries {
        let entry = entry.map_err(|e| {
            let msg = format!("failed to read entry under {}: {e}", cur.display());
            WorkspacePrepError::resolution(Some(cur.display().to_string()), msg.clone(), msg)
        })?;
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if SKIP_DIRS.contains(&name_str.as_ref()) {
            continue;
        }
        let path = entry.path();
        let ft = entry.file_type().map_err(|e| {
            let msg = format!("failed to stat {}: {e}", path.display());
            WorkspacePrepError::resolution(Some(path.display().to_string()), msg.clone(), msg)
        })?;
        if ft.is_symlink() {
            validate_symlink_stays_inside(&path, ws_root, "workspace member glob")?;
            continue;
        }
        if ft.is_dir() {
            let rel = rel_slash(ws_root, &path);
            if glob_matches_rel(pat, &rel) {
                out.push(path.clone());
            }
            if glob_could_match_descendant(pat, &rel) {
                collect_dirs_matching_glob(ws_root, &path, pat, out)?;
            }
        }
    }
    Ok(())
}
