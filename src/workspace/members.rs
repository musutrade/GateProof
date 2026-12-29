use super::*;

pub(super) fn resolve_target_manifest_safe(
    ws_root: &Path,
    canon_manifest: &Path,
    parsed: &toml::Value,
    package: Option<&str>,
) -> Result<PathBuf, WorkspacePrepError> {
    if let Some(matched) = try_match_root_package(canon_manifest, parsed, package)? {
        return Ok(matched);
    }
    let wanted = package.ok_or_else(|| {
        let msg = "workspace manifest requires `--package` / `crate.package`".to_string();
        WorkspacePrepError::resolution(Some(canon_manifest.display().to_string()), msg.clone(), msg)
    })?;
    find_member_manifest_by_name(ws_root, parsed, wanted)
}

fn try_match_root_package(
    canon_manifest: &Path,
    parsed: &toml::Value,
    package: Option<&str>,
) -> Result<Option<PathBuf>, WorkspacePrepError> {
    let Some(name) = parsed
        .get("package")
        .and_then(|p| p.get("name"))
        .and_then(toml::Value::as_str)
    else {
        return Ok(None);
    };
    if package.is_none() || package == Some(name) {
        return Ok(Some(canon_manifest.to_path_buf()));
    }
    if parsed.get("workspace").is_none() {
        let wanted = package.unwrap_or_default();
        let msg = format!("manifest package `{name}` does not match requested package `{wanted}`");
        return Err(WorkspacePrepError::resolution(
            Some(canon_manifest.display().to_string()),
            msg.clone(),
            msg,
        ));
    }
    Ok(None)
}

fn find_member_manifest_by_name(
    ws_root: &Path,
    parsed: &toml::Value,
    wanted: &str,
) -> Result<PathBuf, WorkspacePrepError> {
    for member_dir in expand_workspace_members(ws_root, parsed)? {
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
    let excludes = collect_workspace_excludes(ws_root, ws_toml)?;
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

fn collect_workspace_excludes<'a>(
    ws_root: &Path,
    ws_toml: &'a toml::Value,
) -> Result<Vec<&'a str>, WorkspacePrepError> {
    let mut excludes = Vec::new();
    let Some(arr) = ws_toml
        .get("workspace")
        .and_then(|w| w.get("exclude"))
        .and_then(toml::Value::as_array)
    else {
        return Ok(excludes);
    };
    for item in arr {
        let ex = item.as_str().ok_or_else(|| {
            let msg = "non-string entry in [workspace].exclude".to_string();
            WorkspacePrepError::resolution(None, msg.clone(), msg)
        })?;
        validate_member_pattern_within_workspace(ws_root, ex, "exclude", false)?;
        excludes.push(ex);
    }
    Ok(excludes)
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
    check_pattern_components_safe(ws_root, pat, field)?;
    validate_member_pattern_target(ws_root, pat, field, must_exist)
}

fn check_pattern_components_safe(
    ws_root: &Path,
    pat: &str,
    field: &str,
) -> Result<(), WorkspacePrepError> {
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
    Ok(())
}

fn validate_member_pattern_target(
    ws_root: &Path,
    pat: &str,
    field: &str,
    must_exist: bool,
) -> Result<(), WorkspacePrepError> {
    let label = format!("workspace.{field}");
    if !is_glob_pattern(pat) {
        validate_path_within_workspace(ws_root, pat, ws_root, &label, must_exist)?;
    } else if let Some(prefix) = static_glob_prefix(pat) {
        validate_path_within_workspace(ws_root, &prefix, ws_root, &label, false)?;
    }
    Ok(())
}

fn is_glob_pattern(pat: &str) -> bool {
    pat.contains('*') || pat.contains('?')
}

pub(super) fn static_glob_prefix(pat: &str) -> Option<String> {
    let mut parts = Vec::new();
    for seg in pat.split('/') {
        if is_glob_pattern(seg) {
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
    if !is_glob_pattern(pat) {
        let dir = validate_path_within_workspace(ws_root, pat, ws_root, "workspace.members", true)?;
        let rel = rel_slash(ws_root, &dir);
        if !is_excluded_rel(excludes, &rel) {
            out.insert(dir);
        }
        return Ok(());
    }
    expand_glob_member_pattern(ws_root, pat, excludes, out)
}

fn expand_glob_member_pattern(
    ws_root: &Path,
    pat: &str,
    excludes: &[&str],
    out: &mut BTreeSet<PathBuf>,
) -> Result<(), WorkspacePrepError> {
    let mut candidates = Vec::new();
    collect_dirs_matching_glob(ws_root, ws_root, pat, &mut candidates)?;
    for dir in candidates {
        let rel = rel_slash(ws_root, &dir);
        if is_excluded_rel(excludes, &rel) {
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

fn is_excluded_rel(excludes: &[&str], rel: &str) -> bool {
    excludes.iter().any(|ex| glob_matches_rel(ex, rel))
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
        visit_glob_dir_entry(ws_root, &entry, pat, out)?;
    }
    Ok(())
}

fn visit_glob_dir_entry(
    ws_root: &Path,
    entry: &fs::DirEntry,
    pat: &str,
    out: &mut Vec<PathBuf>,
) -> Result<(), WorkspacePrepError> {
    let name = entry.file_name();
    let name_str = name.to_string_lossy();
    if SKIP_DIRS.contains(&name_str.as_ref()) {
        return Ok(());
    }
    let path = entry.path();
    let ft = entry.file_type().map_err(|e| {
        let msg = format!("failed to stat {}: {e}", path.display());
        WorkspacePrepError::resolution(Some(path.display().to_string()), msg.clone(), msg)
    })?;
    if ft.is_symlink() {
        validate_symlink_stays_inside(&path, ws_root, "workspace member glob")?;
        return Ok(());
    }
    if ft.is_dir() {
        collect_matching_subdir(ws_root, &path, pat, out)?;
    }
    Ok(())
}

fn collect_matching_subdir(
    ws_root: &Path,
    path: &Path,
    pat: &str,
    out: &mut Vec<PathBuf>,
) -> Result<(), WorkspacePrepError> {
    let rel = rel_slash(ws_root, path);
    if glob_matches_rel(pat, &rel) {
        out.push(path.to_path_buf());
    }
    if glob_could_match_descendant(pat, &rel) {
        collect_dirs_matching_glob(ws_root, path, pat, out)?;
    }
    Ok(())
}
