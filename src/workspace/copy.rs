use super::*;

pub(super) fn kahn_topo_sort(
    normal_dep_set: &BTreeSet<String>,
    pkg_map: &BTreeMap<&str, &MetadataPackage>,
    in_degree: &mut BTreeMap<String, usize>,
    dependents: &BTreeMap<String, Vec<String>>,
) -> Result<Vec<String>, WorkspacePrepError> {
    let mut ready: BTreeSet<(String, String)> = in_degree
        .iter()
        .filter(|&(_, &deg)| deg == 0)
        .map(|(id, _)| (pkg_map[id.as_str()].name.clone(), id.clone()))
        .collect();
    let mut ordered = Vec::with_capacity(normal_dep_set.len());
    while let Some((_, next)) = ready.pop_first() {
        ordered.push(next.clone());
        if let Some(children) = dependents.get(&next) {
            for child in children {
                if let Some(deg) = in_degree.get_mut(child) {
                    *deg = deg.saturating_sub(1);
                    if *deg == 0 {
                        ready.insert((pkg_map[child.as_str()].name.clone(), child.clone()));
                    }
                }
            }
        }
    }
    if ordered.len() != normal_dep_set.len() {
        let msg = "cyclic workspace dependency graph detected".to_string();
        return Err(WorkspacePrepError::resolution(None, msg.clone(), msg));
    }
    Ok(ordered)
}

pub(super) fn copy_closure_into_dest(
    located: &LocatedWorkspace,
    pkgs: &[MetadataPackage],
    extra_files_by_dir: &BTreeMap<PathBuf, BTreeSet<PathBuf>>,
    ws_dest: &Path,
) -> Result<(), WorkspacePrepError> {
    fs::create_dir_all(ws_dest).map_err(|e| {
        let msg = format!("failed to create isolated workspace root: {e}");
        WorkspacePrepError::resolution(None, msg.clone(), msg)
    })?;
    for pkg in pkgs {
        let dst = pkg_isolated_dir(ws_dest, &pkg.rel_dir);
        let extra = extra_files_by_dir.get(&pkg.crate_dir);
        copy_crate_dir_safe(
            &pkg.crate_dir,
            &pkg.crate_dir,
            &dst,
            &located.ws_root,
            extra,
        )?;
    }
    if located.is_workspace {
        copy_workspace_root_files(located, pkgs, ws_dest)?;
    }
    Ok(())
}

fn pkg_isolated_dir(ws_dest: &Path, rel_dir: &str) -> PathBuf {
    if rel_dir.is_empty() {
        ws_dest.to_path_buf()
    } else {
        ws_dest.join(rel_dir)
    }
}

fn copy_workspace_root_files(
    located: &LocatedWorkspace,
    pkgs: &[MetadataPackage],
    ws_dest: &Path,
) -> Result<(), WorkspacePrepError> {
    let mut member_rels: Vec<String> = pkgs
        .iter()
        .filter(|p| !p.rel_dir.is_empty())
        .map(|p| p.rel_dir.clone())
        .collect();
    member_rels.sort();
    member_rels.dedup();
    let kept_names: BTreeSet<String> = pkgs.iter().map(|p| p.name.clone()).collect();
    let no_default_names: BTreeSet<String> = pkgs
        .iter()
        .filter(|p| !p.resolved_features.iter().any(|f| f == "default"))
        .map(|p| p.name.clone())
        .collect();
    write_pruned_workspace_root_toml(
        located,
        &member_rels,
        &kept_names,
        &no_default_names,
        ws_dest,
    )?;
    copy_optional_workspace_root_files(&located.ws_root, ws_dest)
}

fn copy_optional_workspace_root_files(
    ws_root: &Path,
    ws_dest: &Path,
) -> Result<(), WorkspacePrepError> {
    for optional in ["Cargo.lock", "rust-toolchain.toml", "rust-toolchain"] {
        let src = ws_root.join(optional);
        if fs::symlink_metadata(&src).is_ok() {
            let safe_src = validate_existing_file_inside(&src, ws_root, optional)?;
            fs::copy(&safe_src, ws_dest.join(optional)).map_err(|e| {
                let msg = format!("failed to copy workspace file {optional}: {e}");
                WorkspacePrepError::resolution(Some(optional.to_string()), msg.clone(), msg)
            })?;
        }
    }
    Ok(())
}

pub(super) fn write_pruned_workspace_root_toml(
    located: &LocatedWorkspace,
    member_rels: &[String],
    kept_names: &BTreeSet<String>,
    no_default_names: &BTreeSet<String>,
    dest_root: &Path,
) -> Result<(), WorkspacePrepError> {
    let mut parsed = located.ws_parsed.clone().ok_or_else(|| {
        let msg = "workspace root Cargo.toml missing parsed value".to_string();
        WorkspacePrepError::resolution(None, msg.clone(), msg)
    })?;
    if let Some(ws) = parsed
        .get_mut("workspace")
        .and_then(toml::Value::as_table_mut)
    {
        ws.insert(
            "members".to_string(),
            toml::Value::Array(
                member_rels
                    .iter()
                    .cloned()
                    .map(toml::Value::String)
                    .collect(),
            ),
        );
        ws.remove("default-members");
        ws.remove("exclude");
        prune_workspace_dependencies(ws, kept_names, no_default_names);
    }
    let rendered = toml::to_string_pretty(&parsed).map_err(|e| {
        let msg = format!("failed to serialize isolated workspace Cargo.toml: {e}");
        WorkspacePrepError::resolution(None, msg.clone(), msg)
    })?;
    fs::write(dest_root.join("Cargo.toml"), rendered).map_err(|e| {
        let msg = format!("failed to write isolated workspace Cargo.toml: {e}");
        WorkspacePrepError::resolution(None, msg.clone(), msg)
    })
}

pub(super) fn prune_workspace_dependencies(
    ws: &mut toml::map::Map<String, toml::Value>,
    kept_names: &BTreeSet<String>,
    no_default_names: &BTreeSet<String>,
) {
    let Some(deps) = ws
        .get_mut("dependencies")
        .and_then(toml::Value::as_table_mut)
    else {
        return;
    };
    if !kept_names.is_empty() {
        deps.retain(|k, v| {
            let pkg_name = v.get("package").and_then(toml::Value::as_str).unwrap_or(k);
            kept_names.contains(pkg_name) || kept_names.contains(k)
        });
    }
    for (k, v) in deps.iter_mut() {
        let pkg_name = v
            .get("package")
            .and_then(toml::Value::as_str)
            .unwrap_or(k)
            .to_string();
        if no_default_names.contains(&pkg_name) {
            if let Some(tbl) = v.as_table_mut() {
                tbl.remove("default_features");
                tbl.insert("default-features".to_string(), toml::Value::Boolean(false));
            }
        }
    }
}

pub(super) fn build_package_copies(
    pkgs: &[MetadataPackage],
    extract_dep_ids: &[String],
    target_id: &str,
    ws_dest: &Path,
) -> Result<Vec<WorkspacePackageCopy>, WorkspacePrepError> {
    let extract_set: BTreeSet<&str> = extract_dep_ids.iter().map(String::as_str).collect();
    let mut out = Vec::with_capacity(pkgs.len());
    for pkg in pkgs {
        let isolated_dir = pkg_isolated_dir(ws_dest, &pkg.rel_dir);
        let has_default_feature = pkg.resolved_features.iter().any(|f| f == "default");
        out.push(WorkspacePackageCopy {
            package_id: pkg.id.clone(),
            package_name: pkg.name.clone(),
            crate_ident: pkg.crate_ident.clone(),
            rel_dir: pkg.rel_dir.clone(),
            source_dir: pkg.crate_dir.clone(),
            isolated_dir,
            resolved_features: pkg.resolved_features.clone(),
            has_default_feature,
            is_extract_dep: extract_set.contains(pkg.id.as_str()),
            is_target: pkg.id == target_id,
        });
    }
    Ok(out)
}

pub(super) fn apply_isolated_feature_activation(
    located: &LocatedWorkspace,
    pkgs: &[MetadataPackage],
    ws_dest: &Path,
    opts: &WorkspaceBuildOptions<'_>,
) -> Result<(), WorkspacePrepError> {
    let ws_deps = located
        .ws_parsed
        .as_ref()
        .and_then(|v| v.get("workspace"))
        .and_then(|w| w.get("dependencies"))
        .and_then(toml::Value::as_table);
    let by_name: BTreeMap<&str, &MetadataPackage> =
        pkgs.iter().map(|p| (p.name.as_str(), p)).collect();
    let _ = opts;

    for pkg in pkgs {
        rewrite_single_isolated_manifest(pkg, ws_dest, &by_name, ws_deps)?;
    }
    Ok(())
}

fn rewrite_single_isolated_manifest(
    pkg: &MetadataPackage,
    ws_dest: &Path,
    by_name: &BTreeMap<&str, &MetadataPackage>,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
) -> Result<(), WorkspacePrepError> {
    let iso_manifest = pkg_isolated_dir(ws_dest, &pkg.rel_dir).join("Cargo.toml");
    let mut parsed = read_toml_file(&iso_manifest)?;
    if rewrite_package_features_and_deps(&mut parsed, pkg, by_name, ws_deps)? {
        let rendered = toml::to_string_pretty(&parsed).map_err(|e| {
            let msg = format!(
                "failed to serialize isolated manifest for `{}`: {e}",
                pkg.name
            );
            WorkspacePrepError::resolution(Some(pkg.name.clone()), msg.clone(), msg)
        })?;
        fs::write(&iso_manifest, rendered).map_err(|e| {
            let msg = format!("failed to write isolated manifest for `{}`: {e}", pkg.name);
            WorkspacePrepError::resolution(Some(pkg.name.clone()), msg.clone(), msg)
        })?;
    }
    Ok(())
}

pub(super) fn rewrite_package_features_and_deps(
    parsed: &mut toml::Value,
    pkg: &MetadataPackage,
    by_name: &BTreeMap<&str, &MetadataPackage>,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
) -> Result<bool, WorkspacePrepError> {
    let has_default = pkg.resolved_features.iter().any(|f| f == "default");
    let non_default_feats: Vec<String> = pkg
        .resolved_features
        .iter()
        .filter(|f| f.as_str() != "default")
        .cloned()
        .collect();
    let had_optional = !collect_optional_dep_keys(parsed).is_empty();

    let mut changed = rewrite_features_table(parsed, has_default, &non_default_feats, had_optional);
    for section in NORMAL_AND_BUILD_DEP_SECTIONS {
        if let Some(tbl) = parsed.get_mut(section).and_then(toml::Value::as_table_mut) {
            if rewrite_dep_table_features(tbl, &pkg.resolved_dep_enables, by_name, ws_deps)? {
                changed = true;
            }
        }
    }
    Ok(changed)
}

pub(super) fn rewrite_features_table(
    parsed: &mut toml::Value,
    has_default: bool,
    non_default_feats: &[String],
    had_optional: bool,
) -> bool {
    let Some(root) = parsed.as_table_mut() else {
        return false;
    };
    let has_features_tbl = root
        .get("features")
        .and_then(toml::Value::as_table)
        .is_some();
    if !has_features_tbl && non_default_feats.is_empty() && !had_optional {
        return false;
    }
    let feats_tbl = root
        .entry("features".to_string())
        .or_insert_with(|| toml::Value::Table(toml::map::Map::new()));
    let Some(tbl) = feats_tbl.as_table_mut() else {
        return false;
    };
    normalize_features_entries(tbl, has_default, non_default_feats)
}

fn normalize_features_entries(
    tbl: &mut toml::map::Map<String, toml::Value>,
    has_default: bool,
    non_default_feats: &[String],
) -> bool {
    let before = tbl.clone();
    for (k, v) in tbl.iter_mut() {
        if k != "default" {
            *v = toml::Value::Array(Vec::new());
        }
    }
    for feat in non_default_feats {
        tbl.entry(feat.clone())
            .or_insert_with(|| toml::Value::Array(Vec::new()));
    }
    if has_default {
        let new_default = toml::Value::Array(
            non_default_feats
                .iter()
                .cloned()
                .map(toml::Value::String)
                .collect(),
        );
        tbl.insert("default".to_string(), new_default);
    } else {
        tbl.remove("default");
    }
    *tbl != before
}

pub(super) fn rewrite_dep_table_features(
    tbl: &mut toml::map::Map<String, toml::Value>,
    active_dep_enables: &BTreeSet<String>,
    by_name: &BTreeMap<&str, &MetadataPackage>,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
) -> Result<bool, WorkspacePrepError> {
    let mut changed = false;
    let mut remove_keys = Vec::new();
    for (dep_key, dep_val) in tbl.iter_mut() {
        match rewrite_single_dep_entry(dep_key, dep_val, active_dep_enables, by_name, ws_deps)? {
            DepRewriteOutcome::Remove => {
                remove_keys.push(dep_key.clone());
                changed = true;
            }
            DepRewriteOutcome::Changed => changed = true,
            DepRewriteOutcome::Unchanged => {}
        }
    }
    for key in remove_keys {
        tbl.remove(&key);
    }
    Ok(changed)
}

enum DepRewriteOutcome {
    Unchanged,
    Changed,
    Remove,
}

fn rewrite_single_dep_entry(
    dep_key: &str,
    dep_val: &mut toml::Value,
    active_dep_enables: &BTreeSet<String>,
    by_name: &BTreeMap<&str, &MetadataPackage>,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
) -> Result<DepRewriteOutcome, WorkspacePrepError> {
    let target_name = resolve_dep_real_pkg_name(dep_key, dep_val, ws_deps)?;
    let Some(dep_tbl) = dep_val.as_table_mut() else {
        return Ok(DepRewriteOutcome::Unchanged);
    };
    let mut changed = match rewrite_optional_dep_flag(
        dep_tbl,
        dep_key,
        &target_name,
        active_dep_enables,
        by_name,
    ) {
        Some(c) => c,
        None => return Ok(DepRewriteOutcome::Remove),
    };
    if let Some(dep_pkg) = by_name.get(target_name.as_str()) {
        if apply_dep_resolved_features(dep_tbl, dep_pkg) {
            changed = true;
        }
    }
    Ok(if changed {
        DepRewriteOutcome::Changed
    } else {
        DepRewriteOutcome::Unchanged
    })
}

fn rewrite_optional_dep_flag(
    dep_tbl: &mut toml::map::Map<String, toml::Value>,
    dep_key: &str,
    target_name: &str,
    active_dep_enables: &BTreeSet<String>,
    by_name: &BTreeMap<&str, &MetadataPackage>,
) -> Option<bool> {
    if dep_tbl.get("optional").and_then(toml::Value::as_bool) != Some(true) {
        return Some(false);
    }
    if active_dep_enables.contains(dep_key) && by_name.contains_key(target_name) {
        dep_tbl.insert("optional".to_string(), toml::Value::Boolean(false));
        Some(true)
    } else {
        None
    }
}

pub(super) fn apply_dep_resolved_features(
    dep_tbl: &mut toml::map::Map<String, toml::Value>,
    dep_pkg: &MetadataPackage,
) -> bool {
    let dep_has_default = dep_pkg.resolved_features.iter().any(|f| f == "default");
    let dep_non_default: Vec<toml::Value> = dep_pkg
        .resolved_features
        .iter()
        .filter(|f| f.as_str() != "default")
        .cloned()
        .map(toml::Value::String)
        .collect();
    let c1 = sync_dep_default_features_flag(dep_tbl, dep_has_default);
    let c2 = sync_dep_features_list(dep_tbl, dep_has_default, dep_non_default);
    c1 || c2
}

fn sync_dep_default_features_flag(
    dep_tbl: &mut toml::map::Map<String, toml::Value>,
    dep_has_default: bool,
) -> bool {
    let is_ws = dep_tbl.get("workspace").and_then(toml::Value::as_bool) == Some(true);
    if dep_has_default || is_ws {
        return false;
    }
    let mut changed = dep_tbl.remove("default_features").is_some();
    let df = toml::Value::Boolean(false);
    if dep_tbl.get("default-features") != Some(&df) {
        dep_tbl.insert("default-features".to_string(), df);
        changed = true;
    }
    changed
}

fn sync_dep_features_list(
    dep_tbl: &mut toml::map::Map<String, toml::Value>,
    dep_has_default: bool,
    dep_non_default: Vec<toml::Value>,
) -> bool {
    if !dep_non_default.is_empty() {
        let arr = toml::Value::Array(dep_non_default);
        if dep_tbl.get("features") != Some(&arr) {
            dep_tbl.insert("features".to_string(), arr);
            return true;
        }
        return false;
    }
    !dep_has_default && dep_tbl.remove("features").is_some()
}

pub(super) fn collect_closure_digests(
    located: &LocatedWorkspace,
    pkgs: &[MetadataPackage],
    extra_files_by_dir: &BTreeMap<PathBuf, BTreeSet<PathBuf>>,
    ws_dest: &Path,
) -> Result<BTreeMap<String, String>, WorkspacePrepError> {
    let _ = located;
    let mut map = BTreeMap::new();
    collect_all_regular_files_under(ws_dest, ws_dest, &mut map)?;
    for pkg in pkgs {
        verify_extra_files_present_in_digest(pkg, extra_files_by_dir, ws_dest, &map)?;
    }
    Ok(map)
}

pub(super) fn verify_extra_files_present_in_digest(
    pkg: &MetadataPackage,
    extra_files_by_dir: &BTreeMap<PathBuf, BTreeSet<PathBuf>>,
    ws_dest: &Path,
    digests: &BTreeMap<String, String>,
) -> Result<(), WorkspacePrepError> {
    let Some(extra_files) = extra_files_by_dir.get(&pkg.crate_dir) else {
        return Ok(());
    };
    let iso_dir = pkg_isolated_dir(ws_dest, &pkg.rel_dir);
    for orig_file in extra_files {
        let Ok(rel_in_crate) = orig_file.strip_prefix(&pkg.crate_dir) else {
            continue;
        };
        let iso_file = iso_dir.join(rel_in_crate);
        let rel_key = rel_slash(ws_dest, &iso_file);
        if !digests.contains_key(&rel_key) {
            let msg = format!(
                "build/module file `{rel_key}` missing from isolated workspace closure digest"
            );
            return Err(WorkspacePrepError::resolution(
                Some(iso_file.display().to_string()),
                msg.clone(),
                msg,
            ));
        }
    }
    Ok(())
}

pub(super) fn collect_all_regular_files_under(
    root: &Path,
    cur: &Path,
    out: &mut BTreeMap<String, String>,
) -> Result<(), WorkspacePrepError> {
    let entries = fs::read_dir(cur).map_err(|e| {
        let msg = format!(
            "failed to read directory {} for closure digest: {e}",
            cur.display()
        );
        WorkspacePrepError::resolution(Some(cur.display().to_string()), msg.clone(), msg)
    })?;
    for entry in entries {
        let entry = entry.map_err(|e| {
            let msg = format!(
                "failed to read directory entry under {} for closure digest: {e}",
                cur.display()
            );
            WorkspacePrepError::resolution(Some(cur.display().to_string()), msg.clone(), msg)
        })?;
        visit_digest_entry(root, &entry.path(), out)?;
    }
    Ok(())
}

fn visit_digest_entry(
    root: &Path,
    path: &Path,
    out: &mut BTreeMap<String, String>,
) -> Result<(), WorkspacePrepError> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        let msg = format!(
            "failed to inspect {} for closure digest: {e}",
            path.display()
        );
        WorkspacePrepError::resolution(Some(path.display().to_string()), msg.clone(), msg)
    })?;
    if meta.file_type().is_symlink() {
        let msg = format!(
            "unexpected symlink `{}` inside isolated extraction workspace",
            path.display()
        );
        return Err(WorkspacePrepError::escape(path.display().to_string(), msg));
    }
    if meta.file_type().is_dir() {
        return collect_all_regular_files_under(root, path, out);
    }
    if meta.file_type().is_file() {
        return record_regular_file_digest(root, path, out);
    }
    let msg = format!(
        "unsupported non-regular file `{}` inside isolated extraction workspace",
        path.display()
    );
    Err(WorkspacePrepError::resolution(
        Some(path.display().to_string()),
        msg.clone(),
        msg,
    ))
}

fn record_regular_file_digest(
    root: &Path,
    path: &Path,
    out: &mut BTreeMap<String, String>,
) -> Result<(), WorkspacePrepError> {
    let bytes = fs::read(path).map_err(|e| {
        let msg = format!(
            "failed to read isolated workspace input {} for closure digest: {e}",
            path.display()
        );
        WorkspacePrepError::resolution(Some(path.display().to_string()), msg.clone(), msg)
    })?;
    let rel = strict_rel_slash(root, path)?;
    if out.insert(rel.clone(), sha256_bytes(&bytes)).is_some() {
        let msg = format!("duplicate normalized file key `{rel}` in isolated workspace");
        return Err(WorkspacePrepError::resolution(
            Some(path.display().to_string()),
            msg.clone(),
            msg,
        ));
    }
    Ok(())
}
