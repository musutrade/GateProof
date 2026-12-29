use super::*;

struct PrecheckWorkState {
    queue: VecDeque<(PathBuf, bool)>,
    processed_state: BTreeMap<PathBuf, bool>,
    reachable_manifests: BTreeSet<PathBuf>,
    reachable_dirs: BTreeSet<PathBuf>,
    dep_edges: BTreeMap<PathBuf, BTreeSet<PathBuf>>,
    parsed_manifests: BTreeMap<PathBuf, toml::Value>,
    extra_files_by_dir: BTreeMap<PathBuf, BTreeSet<PathBuf>>,
    #[cfg(test)]
    reachable_scan_counts: BTreeMap<PathBuf, usize>,
}

pub(super) fn static_precheck_workspace(
    located: &LocatedWorkspace,
) -> Result<StaticPrecheckResult, WorkspacePrepError> {
    let ws_deps = located
        .ws_parsed
        .as_ref()
        .and_then(|v| v.get("workspace"))
        .and_then(|w| w.get("dependencies"))
        .and_then(toml::Value::as_table);

    let mut state = PrecheckWorkState {
        queue: VecDeque::new(),
        processed_state: BTreeMap::new(),
        reachable_manifests: BTreeSet::new(),
        reachable_dirs: BTreeSet::new(),
        dep_edges: BTreeMap::new(),
        parsed_manifests: BTreeMap::new(),
        extra_files_by_dir: BTreeMap::new(),
        #[cfg(test)]
        reachable_scan_counts: BTreeMap::new(),
    };
    seed_precheck_queue(located, &mut state.queue)?;

    while let Some((manifest, is_reachable)) = state.queue.pop_front() {
        process_precheck_queue_entry(located, ws_deps, manifest, is_reachable, &mut state)?;
    }

    detect_manifest_dep_cycle(&state.reachable_manifests, &state.dep_edges)?;

    Ok(StaticPrecheckResult {
        reachable_dirs: state.reachable_dirs,
        parsed_manifests: state.parsed_manifests,
        extra_files_by_dir: state.extra_files_by_dir,
        #[cfg(test)]
        reachable_scan_counts: state.reachable_scan_counts,
    })
}

fn process_precheck_queue_entry(
    located: &LocatedWorkspace,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
    manifest: PathBuf,
    is_reachable: bool,
    state: &mut PrecheckWorkState,
) -> Result<(), WorkspacePrepError> {
    let canon = validate_existing_file_inside(&manifest, &located.ws_root, "Cargo.toml")?;
    if !mark_manifest_processed(state, &canon, is_reachable) {
        return Ok(());
    }
    let crate_dir = manifest_parent_dir(&canon)?;
    let parsed = load_or_cache_manifest(&canon, &mut state.parsed_manifests)?;
    let mut precheck_ctx = ManifestPrecheckCtx {
        ws_root: &located.ws_root,
        canon_manifest: &canon,
        crate_dir: &crate_dir,
        ws_deps,
        queue: &mut state.queue,
        dep_edges: &mut state.dep_edges,
    };
    let extra = precheck_single_manifest(&mut precheck_ctx, &parsed, is_reachable)?;
    if is_reachable {
        scan_reachable_crate_files(located, canon, crate_dir, &parsed, extra, state)?;
    }
    Ok(())
}

fn mark_manifest_processed(
    state: &mut PrecheckWorkState,
    canon: &Path,
    is_reachable: bool,
) -> bool {
    if !should_process_manifest(&state.processed_state, canon, is_reachable) {
        return false;
    }
    state
        .processed_state
        .insert(canon.to_path_buf(), is_reachable);
    #[cfg(test)]
    if is_reachable {
        *state
            .reachable_scan_counts
            .entry(canon.to_path_buf())
            .or_insert(0) += 1;
    }
    true
}

fn load_or_cache_manifest(
    canon: &Path,
    parsed_manifests: &mut BTreeMap<PathBuf, toml::Value>,
) -> Result<toml::Value, WorkspacePrepError> {
    if let Some(existing) = parsed_manifests.get(canon) {
        return Ok(existing.clone());
    }
    let parsed = read_toml_file(canon)?;
    parsed_manifests.insert(canon.to_path_buf(), parsed.clone());
    Ok(parsed)
}

fn scan_reachable_crate_files(
    located: &LocatedWorkspace,
    canon: PathBuf,
    crate_dir: PathBuf,
    parsed: &toml::Value,
    mut crate_extra: BTreeSet<PathBuf>,
    state: &mut PrecheckWorkState,
) -> Result<(), WorkspacePrepError> {
    state.reachable_manifests.insert(canon);
    state.reachable_dirs.insert(crate_dir.clone());
    precheck_dir_tree_symlinks(&crate_dir, &located.ws_root)?;
    precheck_crate_rust_path_attrs(&crate_dir, &located.ws_root, parsed, &mut crate_extra)?;
    if !crate_extra.is_empty() {
        state
            .extra_files_by_dir
            .entry(crate_dir)
            .or_default()
            .extend(crate_extra);
    }
    Ok(())
}

#[cfg(test)]
pub(crate) fn precheck_workspace_reachable_scan_counts(
    manifest_path: &Path,
    package: Option<&str>,
) -> Result<BTreeMap<PathBuf, usize>, WorkspacePrepError> {
    let located = locate_workspace_and_target(manifest_path, package)?;
    let res = static_precheck_workspace(&located)?;
    Ok(res.reachable_scan_counts)
}

pub(super) fn should_process_manifest(
    processed_state: &BTreeMap<PathBuf, bool>,
    canon: &Path,
    is_reachable: bool,
) -> bool {
    match processed_state.get(canon) {
        Some(&true) => false,
        Some(&false) => is_reachable,
        None => true,
    }
}

pub(super) fn manifest_parent_dir(canon: &Path) -> Result<PathBuf, WorkspacePrepError> {
    canon.parent().map(Path::to_path_buf).ok_or_else(|| {
        let msg = format!("manifest has no parent: {}", canon.display());
        WorkspacePrepError::resolution(Some(canon.display().to_string()), msg.clone(), msg)
    })
}

pub(super) fn seed_precheck_queue(
    located: &LocatedWorkspace,
    queue: &mut VecDeque<(PathBuf, bool)>,
) -> Result<(), WorkspacePrepError> {
    queue.push_back((located.target_manifest.clone(), true));
    let Some(ref ws_toml) = located.ws_parsed else {
        return Ok(());
    };
    if !located.is_workspace {
        return Ok(());
    }
    if ws_toml.get("package").is_some() {
        queue.push_back((located.ws_root.join("Cargo.toml"), false));
    }
    precheck_patch_and_replace(
        &located.ws_root,
        &located.ws_root,
        ws_toml,
        Some(queue),
        true,
    )?;
    seed_workspace_deps_queue(&located.ws_root, ws_toml, queue)?;
    seed_workspace_members_queue(&located.ws_root, ws_toml, queue)
}

fn seed_workspace_deps_queue(
    ws_root: &Path,
    ws_toml: &toml::Value,
    queue: &mut VecDeque<(PathBuf, bool)>,
) -> Result<(), WorkspacePrepError> {
    let Some(ws_deps) = ws_toml
        .get("workspace")
        .and_then(|w| w.get("dependencies"))
        .and_then(toml::Value::as_table)
    else {
        return Ok(());
    };
    for (name, spec) in ws_deps {
        if let Some(path_str) = spec.get("path").and_then(toml::Value::as_str) {
            let label = format!("workspace.dependencies.{name}");
            let dep_dir = validate_path_within_workspace(ws_root, path_str, ws_root, &label, true)?;
            let dep_m =
                validate_existing_file_inside(&dep_dir.join("Cargo.toml"), ws_root, &label)?;
            queue.push_back((dep_m, false));
        }
    }
    Ok(())
}

fn seed_workspace_members_queue(
    ws_root: &Path,
    ws_toml: &toml::Value,
    queue: &mut VecDeque<(PathBuf, bool)>,
) -> Result<(), WorkspacePrepError> {
    for member_dir in expand_workspace_members(ws_root, ws_toml)? {
        let m = member_dir.join("Cargo.toml");
        if let Some(safe_m) =
            validate_member_manifest_if_present(&m, ws_root, "workspace member Cargo.toml")?
        {
            queue.push_back((safe_m, false));
        }
    }
    Ok(())
}

pub(super) struct ManifestPrecheckCtx<'a> {
    pub(super) ws_root: &'a Path,
    pub(super) canon_manifest: &'a Path,
    pub(super) crate_dir: &'a Path,
    pub(super) ws_deps: Option<&'a toml::map::Map<String, toml::Value>>,
    pub(super) queue: &'a mut VecDeque<(PathBuf, bool)>,
    pub(super) dep_edges: &'a mut BTreeMap<PathBuf, BTreeSet<PathBuf>>,
}

pub(super) fn precheck_single_manifest(
    ctx: &mut ManifestPrecheckCtx<'_>,
    parsed: &toml::Value,
    is_reachable: bool,
) -> Result<BTreeSet<PathBuf>, WorkspacePrepError> {
    precheck_patch_and_replace(
        ctx.crate_dir,
        ctx.ws_root,
        parsed,
        Some(ctx.queue),
        is_reachable,
    )?;
    let extra_files = precheck_package_file_paths(ctx.ws_root, ctx.crate_dir, parsed)?;
    precheck_manifest_dep_sections(ctx, parsed, is_reachable, "")?;
    if let Some(targets) = parsed.get("target").and_then(toml::Value::as_table) {
        for (cfg_key, tgt_val) in targets {
            let prefix = format!("target.{cfg_key}.");
            precheck_manifest_dep_sections(ctx, tgt_val, is_reachable, &prefix)?;
        }
    }
    Ok(extra_files)
}

pub(super) fn reject_duplicate_legacy_dep_sections(
    table_owner: &toml::Value,
    prefix: &str,
) -> Result<(), WorkspacePrepError> {
    let scope = if prefix.is_empty() {
        "manifest root"
    } else {
        prefix.trim_end_matches('.')
    };
    for (kebab, snake) in [
        ("build-dependencies", "build_dependencies"),
        ("dev-dependencies", "dev_dependencies"),
    ] {
        if table_owner.get(kebab).is_some() && table_owner.get(snake).is_some() {
            let msg = format!("`{scope}` declares both `{kebab}` and legacy `{snake}`");
            return Err(WorkspacePrepError::resolution(None, msg.clone(), msg));
        }
    }
    Ok(())
}

pub(super) fn precheck_manifest_dep_sections(
    ctx: &mut ManifestPrecheckCtx<'_>,
    table_owner: &toml::Value,
    is_reachable: bool,
    prefix: &str,
) -> Result<(), WorkspacePrepError> {
    reject_duplicate_legacy_dep_sections(table_owner, prefix)?;
    for (section, strict_dep, track_cycle) in [
        ("dependencies", is_reachable, true),
        ("build-dependencies", is_reachable, true),
        ("build_dependencies", is_reachable, true),
        ("dev-dependencies", false, false),
        ("dev_dependencies", false, false),
    ] {
        if let Some(tbl) = table_owner.get(section).and_then(toml::Value::as_table) {
            let lbl = format!("{prefix}{section}");
            precheck_dep_table(ctx, tbl, strict_dep, track_cycle, &lbl)?;
        }
    }
    Ok(())
}

pub(super) fn precheck_package_file_paths(
    ws_root: &Path,
    crate_dir: &Path,
    parsed: &toml::Value,
) -> Result<BTreeSet<PathBuf>, WorkspacePrepError> {
    let mut extra_files = BTreeSet::new();
    extra_files.extend(precheck_package_build_path(ws_root, crate_dir, parsed)?);
    extra_files.extend(precheck_default_build_rs(ws_root, crate_dir)?);
    extra_files.extend(precheck_lib_target_path(ws_root, crate_dir, parsed)?);
    precheck_target_array_paths(ws_root, crate_dir, parsed, &mut extra_files)?;
    Ok(extra_files)
}

fn precheck_package_build_path(
    ws_root: &Path,
    crate_dir: &Path,
    parsed: &toml::Value,
) -> Result<Option<PathBuf>, WorkspacePrepError> {
    let Some(pkg) = parsed.get("package") else {
        return Ok(None);
    };
    precheck_package_section_paths(ws_root, crate_dir, pkg)
}

fn precheck_default_build_rs(
    ws_root: &Path,
    crate_dir: &Path,
) -> Result<Option<PathBuf>, WorkspacePrepError> {
    let default_build = crate_dir.join("build.rs");
    match fs::symlink_metadata(&default_build) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => {
            let msg = format!("failed to inspect {}: {e}", default_build.display());
            Err(WorkspacePrepError::resolution(
                Some(default_build.display().to_string()),
                msg.clone(),
                msg,
            ))
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                let target = validate_symlink_stays_inside(&default_build, ws_root, "build.rs")?;
                return Ok(Some(target));
            }
            Ok(meta.file_type().is_file().then_some(default_build))
        }
    }
}

fn precheck_lib_target_path(
    ws_root: &Path,
    crate_dir: &Path,
    parsed: &toml::Value,
) -> Result<Option<PathBuf>, WorkspacePrepError> {
    let Some(lib_path) = parsed
        .get("lib")
        .and_then(|l| l.get("path"))
        .and_then(toml::Value::as_str)
    else {
        return Ok(None);
    };
    let lib_canon = validate_path_within_workspace(crate_dir, lib_path, ws_root, "lib.path", true)?;
    reject_excluded_dir_file(crate_dir, &lib_canon, "lib.path")?;
    Ok(Some(lib_canon))
}

pub(super) fn precheck_package_section_paths(
    ws_root: &Path,
    crate_dir: &Path,
    pkg: &toml::Value,
) -> Result<Option<PathBuf>, WorkspacePrepError> {
    let mut build_file = None;
    if let Some(build_str) = pkg.get("build").and_then(toml::Value::as_str) {
        let canon =
            validate_path_within_workspace(crate_dir, build_str, ws_root, "package.build", true)?;
        reject_excluded_dir_file(crate_dir, &canon, "package.build")?;
        build_file = Some(canon);
    }
    if let Some(ws_str) = pkg.get("workspace").and_then(toml::Value::as_str) {
        let resolved = normalize_lexical(&crate_dir.join(ws_str));
        if resolved.as_deref() != Some(ws_root) {
            return Err(WorkspacePrepError::escape(
                ws_str,
                format!("package.workspace `{ws_str}` escapes workspace root"),
            ));
        }
    }
    Ok(build_file)
}

pub(super) fn precheck_target_array_paths(
    ws_root: &Path,
    crate_dir: &Path,
    parsed: &toml::Value,
    extra_files: &mut BTreeSet<PathBuf>,
) -> Result<(), WorkspacePrepError> {
    for arr_key in ["bin", "example", "test", "bench"] {
        precheck_target_array_key(ws_root, crate_dir, parsed, arr_key, extra_files)?;
    }
    Ok(())
}

fn precheck_target_array_key(
    ws_root: &Path,
    crate_dir: &Path,
    parsed: &toml::Value,
    arr_key: &str,
    extra_files: &mut BTreeSet<PathBuf>,
) -> Result<(), WorkspacePrepError> {
    let Some(items) = parsed.get(arr_key).and_then(toml::Value::as_array) else {
        return Ok(());
    };
    for item in items {
        if let Some(p) = item.get("path").and_then(toml::Value::as_str) {
            let target = validate_path_within_workspace(crate_dir, p, ws_root, arr_key, false)?;
            reject_excluded_dir_file(crate_dir, &target, arr_key)?;
            if target.is_file() {
                extra_files.insert(target);
            }
        }
    }
    Ok(())
}

pub(super) fn reject_excluded_dir_file(
    crate_dir: &Path,
    file_path: &Path,
    label: &str,
) -> Result<(), WorkspacePrepError> {
    reject_excluded_dir_path(crate_dir, file_path, label, false)
}

pub(super) fn reject_excluded_dir_path(
    crate_dir: &Path,
    target_path: &Path,
    label: &str,
    include_leaf: bool,
) -> Result<(), WorkspacePrepError> {
    let Ok(rel) = target_path.strip_prefix(crate_dir) else {
        return Ok(());
    };
    let mut cur = crate_dir.to_path_buf();
    let comps: Vec<_> = rel.components().collect();
    let check_len = if include_leaf {
        comps.len()
    } else {
        comps.len().saturating_sub(1)
    };
    for comp in comps.iter().take(check_len) {
        cur.push(comp);
        let seg = comp.as_os_str().to_string_lossy();
        if should_skip_dir(&seg, &cur) {
            return Err(WorkspacePrepError::escape(
                target_path.display().to_string(),
                format!(
                    "`{label}` path `{}` resides inside excluded directory `{}`",
                    rel.display(),
                    cur.display()
                ),
            ));
        }
    }
    Ok(())
}

pub(super) fn precheck_dep_table(
    ctx: &mut ManifestPrecheckCtx<'_>,
    tbl: &toml::map::Map<String, toml::Value>,
    strict_dep: bool,
    track_cycle: bool,
    section: &str,
) -> Result<(), WorkspacePrepError> {
    for (dep_key, dep_val) in tbl {
        let label = format!("{section}.{dep_key}");
        precheck_single_dep_entry(ctx, dep_key, dep_val, strict_dep, track_cycle, &label)?;
    }
    Ok(())
}

fn precheck_single_dep_entry(
    ctx: &mut ManifestPrecheckCtx<'_>,
    dep_key: &str,
    dep_val: &toml::Value,
    strict_dep: bool,
    track_cycle: bool,
    label: &str,
) -> Result<(), WorkspacePrepError> {
    if dep_val.get("git").is_some() && strict_dep {
        let msg = format!("unsupported git dependency `{label}` (offline workspace policy)");
        return Err(WorkspacePrepError::unsupported_dep(
            Some(label.to_string()),
            msg.clone(),
            msg,
        ));
    }
    if let Some(path_str) = dep_val.get("path").and_then(toml::Value::as_str) {
        return record_and_enqueue_path_dep(
            ctx,
            ctx.crate_dir,
            path_str,
            strict_dep,
            track_cycle,
            label,
        );
    }
    if dep_val.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
        precheck_workspace_inherited_dep(ctx, dep_key, dep_val, strict_dep, track_cycle, label)?;
    }
    Ok(())
}

fn record_and_enqueue_path_dep(
    ctx: &mut ManifestPrecheckCtx<'_>,
    base_dir: &Path,
    path_str: &str,
    strict_dep: bool,
    track_cycle: bool,
    label: &str,
) -> Result<(), WorkspacePrepError> {
    let dep_dir = validate_path_within_workspace(base_dir, path_str, ctx.ws_root, label, true)?;
    let dep_manifest =
        validate_existing_file_inside(&dep_dir.join("Cargo.toml"), ctx.ws_root, label)?;
    if track_cycle {
        ctx.dep_edges
            .entry(ctx.canon_manifest.to_path_buf())
            .or_default()
            .insert(dep_manifest.clone());
    }
    ctx.queue.push_back((dep_manifest, strict_dep));
    Ok(())
}

pub(super) fn precheck_workspace_inherited_dep(
    ctx: &mut ManifestPrecheckCtx<'_>,
    dep_key: &str,
    dep_val: &toml::Value,
    strict_dep: bool,
    track_cycle: bool,
    label: &str,
) -> Result<(), WorkspacePrepError> {
    let lookup = dep_val
        .get("package")
        .and_then(toml::Value::as_str)
        .unwrap_or(dep_key);
    let Some(ws_spec) = ctx.ws_deps.and_then(|m| m.get(lookup)) else {
        let msg = format!(
            "dependency `{label}` specifies `workspace = true`, but `{lookup}` is missing from [workspace.dependencies]"
        );
        return Err(WorkspacePrepError::missing_dep(label, msg));
    };
    if ws_spec.get("git").is_some() && strict_dep {
        let msg = format!("unsupported workspace git dependency `{label}`");
        return Err(WorkspacePrepError::unsupported_dep(
            Some(label.to_string()),
            msg.clone(),
            msg,
        ));
    }
    if let Some(path_str) = ws_spec.get("path").and_then(toml::Value::as_str) {
        record_and_enqueue_path_dep(ctx, ctx.ws_root, path_str, strict_dep, track_cycle, label)?;
    }
    Ok(())
}

pub(super) fn detect_manifest_dep_cycle(
    reachable_manifests: &BTreeSet<PathBuf>,
    dep_edges: &BTreeMap<PathBuf, BTreeSet<PathBuf>>,
) -> Result<(), WorkspacePrepError> {
    let mut color: BTreeMap<&Path, u8> = BTreeMap::new();
    let mut stack: Vec<&Path> = Vec::new();
    for node in reachable_manifests {
        if color.get(node.as_path()).copied().unwrap_or(0) == 0 {
            dfs_manifest_cycle(node.as_path(), dep_edges, &mut color, &mut stack)?;
        }
    }
    Ok(())
}

pub(super) fn dfs_manifest_cycle<'a>(
    node: &'a Path,
    dep_edges: &'a BTreeMap<PathBuf, BTreeSet<PathBuf>>,
    color: &mut BTreeMap<&'a Path, u8>,
    stack: &mut Vec<&'a Path>,
) -> Result<(), WorkspacePrepError> {
    color.insert(node, 1);
    stack.push(node);
    if let Some(neighbors) = dep_edges.get(node) {
        for next in neighbors {
            let st = color.get(next.as_path()).copied().unwrap_or(0);
            if st == 1 {
                let chain = format_cycle_chain(stack, next.as_path());
                let msg = format!("cyclic workspace path dependency detected: {chain}");
                return Err(WorkspacePrepError::resolution(
                    Some(next.display().to_string()),
                    msg.clone(),
                    msg,
                ));
            }
            if st == 0 {
                dfs_manifest_cycle(next.as_path(), dep_edges, color, stack)?;
            }
        }
    }
    stack.pop();
    color.insert(node, 2);
    Ok(())
}

pub(super) fn format_cycle_chain(stack: &[&Path], target: &Path) -> String {
    let start = stack.iter().position(|&p| p == target).unwrap_or(0);
    let mut parts: Vec<String> = stack[start..]
        .iter()
        .map(|p| p.display().to_string())
        .collect();
    parts.push(target.display().to_string());
    parts.join(" -> ")
}

pub(super) fn precheck_crate_rust_path_attrs(
    crate_dir: &Path,
    ws_root: &Path,
    parsed: &toml::Value,
    extra_files: &mut BTreeSet<PathBuf>,
) -> Result<(), WorkspacePrepError> {
    let explicit_roots: BTreeSet<PathBuf> = extra_files
        .iter()
        .filter(|f| f.is_file())
        .cloned()
        .collect();
    let mut rs_files = BTreeSet::new();
    collect_crate_rs_paths(crate_dir, crate_dir, &mut rs_files)?;
    let mut pending: BTreeSet<(PathBuf, bool)> = BTreeSet::new();
    for f in &explicit_roots {
        pending.insert((f.clone(), true));
    }
    for f in rs_files {
        let is_mod_rs =
            explicit_roots.contains(&f) || is_statically_possible_root_file(crate_dir, &f, parsed);
        pending.insert((f, is_mod_rs));
    }
    run_mod_path_worklist(crate_dir, ws_root, pending, extra_files)
}

pub(super) fn refine_extra_files_with_metadata_targets(
    located: &LocatedWorkspace,
    pkgs: &[MetadataPackage],
    extra_files_by_dir: &mut BTreeMap<PathBuf, BTreeSet<PathBuf>>,
) -> Result<(), WorkspacePrepError> {
    for pkg in pkgs {
        let pending = build_pkg_pending_rs_set(pkg)?;
        let extra = extra_files_by_dir.entry(pkg.crate_dir.clone()).or_default();
        run_mod_path_worklist(&pkg.crate_dir, &located.ws_root, pending, extra)?;
    }
    Ok(())
}

fn build_pkg_pending_rs_set(
    pkg: &MetadataPackage,
) -> Result<BTreeSet<(PathBuf, bool)>, WorkspacePrepError> {
    let mut rs_files = BTreeSet::new();
    collect_crate_rs_paths(&pkg.crate_dir, &pkg.crate_dir, &mut rs_files)?;
    let mut pending: BTreeSet<(PathBuf, bool)> = BTreeSet::new();
    for t in &pkg.target_src_paths {
        if t.is_file() {
            pending.insert((t.clone(), true));
        }
    }
    for f in rs_files {
        if f.file_name().and_then(|n| n.to_str()) == Some("mod.rs") {
            pending.insert((f, true));
        } else if !pkg.target_src_paths.contains(&f) {
            pending.insert((f, false));
        }
    }
    Ok(pending)
}
