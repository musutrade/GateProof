use super::*;

const LOCKFILE_ERR_PATTERNS: &[&str] = &[
    "cargo.lock",
    "needs to be updated",
    "--locked",
    "failed to parse lock file",
];

const FEATURE_ERR_PATTERNS: &[&str] = &[
    "does not have feature",
    "does not have these features",
    "does not contain this feature",
    "contains this feature",
    "contains these features",
    "unknown feature",
    "cannot specify",
];

const OFFLINE_DEP_ERR_PATTERNS: &[&str] = &[
    "no matching package named",
    "failed to select a version",
    "offline",
    "failed to load source for dependency",
    "attempting to make an http request",
];

pub(super) struct OfflineMetadataRequest<'a> {
    pub(super) located: &'a LocatedWorkspace,
    pub(super) static_crates: &'a BTreeSet<PathBuf>,
    pub(super) opts: &'a WorkspaceBuildOptions<'a>,
    pub(super) cargo_bin: &'a Path,
    pub(super) base_env: &'a BTreeMap<String, String>,
    pub(super) temp_root: &'a Path,
    pub(super) target_dir: &'a Path,
}

pub(super) fn run_offline_metadata(
    req: &OfflineMetadataRequest<'_>,
) -> Result<(Value, PathBuf), WorkspacePrepError> {
    let (meta_manifest, meta_base_root) =
        resolve_metadata_target_root(req.located, req.static_crates, req.temp_root)?;
    let args = build_metadata_args(&meta_manifest, req.located.has_lockfile, req.opts);
    let env = build_isolated_cargo_env(req.base_env, req.temp_root, req.target_dir, &[]).map_err(
        |e| {
            let msg = format!("failed to prepare isolated metadata env: {e}");
            WorkspacePrepError::resolution(None, msg.clone(), msg)
        },
    )?;
    let out = run_with_clean_env_timeout(
        req.cargo_bin,
        &args,
        Some(&meta_base_root),
        &env,
        METADATA_TIMEOUT_SECS,
    )
    .map_err(|e| {
        let msg = format!("failed to invoke `cargo metadata`: {e}");
        WorkspacePrepError::resolution(None, msg.clone(), msg)
    })?;
    if out.timed_out || out.exit_code != 0 {
        return Err(classify_cargo_metadata_failure(
            &out.combined(),
            out.exit_code,
            req.located.has_lockfile,
        ));
    }
    let parsed: Value = serde_json::from_str(&out.stdout).map_err(|e| {
        let msg = format!("malformed JSON from `cargo metadata`: {e}");
        WorkspacePrepError::resolution(None, msg.clone(), out.combined())
    })?;
    Ok((parsed, meta_base_root))
}

fn resolve_metadata_target_root(
    located: &LocatedWorkspace,
    static_crates: &BTreeSet<PathBuf>,
    temp_root: &Path,
) -> Result<(PathBuf, PathBuf), WorkspacePrepError> {
    if located.has_lockfile {
        return Ok((located.target_manifest.clone(), located.ws_root.clone()));
    }
    let stage_root = temp_root.join("_meta_stage");
    stage_lockless_workspace(located, static_crates, &stage_root)?;
    let rel_target = located
        .target_manifest
        .strip_prefix(&located.ws_root)
        .map_err(|_| {
            let msg = "target manifest outside workspace root".to_string();
            WorkspacePrepError::escape(located.target_manifest.display().to_string(), msg)
        })?;
    Ok((stage_root.join(rel_target), stage_root))
}

fn build_metadata_args(
    meta_manifest: &Path,
    has_lockfile: bool,
    opts: &WorkspaceBuildOptions<'_>,
) -> Vec<String> {
    let mut args = vec![
        "metadata".to_string(),
        "--format-version".to_string(),
        "1".to_string(),
        "--offline".to_string(),
        "--manifest-path".to_string(),
        meta_manifest.to_string_lossy().into_owned(),
    ];
    if has_lockfile {
        args.push("--locked".to_string());
    }
    if opts.no_default_features {
        args.push("--no-default-features".to_string());
    }
    if !opts.features.is_empty() {
        args.push("--features".to_string());
        args.push(opts.features.join(","));
    }
    args
}

pub(super) fn stage_lockless_workspace(
    located: &LocatedWorkspace,
    static_crates: &BTreeSet<PathBuf>,
    stage_root: &Path,
) -> Result<(), WorkspacePrepError> {
    fs::create_dir_all(stage_root).map_err(|e| {
        let msg = format!("failed to create metadata stage dir: {e}");
        WorkspacePrepError::resolution(None, msg.clone(), msg)
    })?;
    let mut member_rels = Vec::new();
    for dir in static_crates {
        if let Some(rel_s) = stage_single_crate_dir(located, dir, stage_root)? {
            member_rels.push(rel_s);
        }
    }
    if located.is_workspace {
        member_rels.sort();
        member_rels.dedup();
        write_pruned_workspace_root_toml(
            located,
            &member_rels,
            &BTreeSet::new(),
            &BTreeSet::new(),
            stage_root,
        )?;
    }
    Ok(())
}

fn stage_single_crate_dir(
    located: &LocatedWorkspace,
    dir: &Path,
    stage_root: &Path,
) -> Result<Option<String>, WorkspacePrepError> {
    let rel = dir.strip_prefix(&located.ws_root).map_err(|_| {
        WorkspacePrepError::escape(dir.display().to_string(), "crate escapes workspace root")
    })?;
    let dst = stage_root.join(rel);
    copy_crate_dir_safe(dir, dir, &dst, &located.ws_root, None)?;
    let rel_s = rel.to_string_lossy().replace('\\', "/");
    Ok((!rel_s.is_empty()).then_some(rel_s))
}

fn contains_any_pattern(haystack: &str, patterns: &[&str]) -> bool {
    for &pat in patterns {
        if haystack.contains(pat) {
            return true;
        }
    }
    false
}

pub(super) fn classify_cargo_metadata_failure(
    combined: &str,
    exit_code: i32,
    has_lockfile: bool,
) -> WorkspacePrepError {
    let lower = combined.to_ascii_lowercase();
    if has_lockfile && contains_any_pattern(&lower, LOCKFILE_ERR_PATTERNS) {
        return WorkspacePrepError::lockfile(
            Some("Cargo.lock".to_string()),
            format!(
                "Cargo.lock consistency check failed under `--locked --offline` (exit {exit_code})"
            ),
            combined.to_string(),
        )
        .with_exit_code(Some(exit_code));
    }
    if contains_any_pattern(&lower, FEATURE_ERR_PATTERNS) {
        return WorkspacePrepError::unsupported_flag(
            format!("invalid or unsupported Cargo feature selection (exit {exit_code})"),
            combined.to_string(),
        )
        .with_exit_code(Some(exit_code));
    }
    if contains_any_pattern(&lower, OFFLINE_DEP_ERR_PATTERNS) {
        return WorkspacePrepError::unsupported_dep(
            None,
            format!("unsupported or offline-unavailable dependency rejected by `cargo metadata --offline` (exit {exit_code})"),
            combined.to_string(),
        )
        .with_exit_code(Some(exit_code));
    }
    WorkspacePrepError::resolution(
        None,
        format!("`cargo metadata --offline` failed (exit {exit_code})"),
        combined.to_string(),
    )
    .with_exit_code(Some(exit_code))
}

pub(super) fn resolve_metadata_closure(
    located: &LocatedWorkspace,
    meta_pair: &(Value, PathBuf),
    parsed_manifests: &BTreeMap<PathBuf, toml::Value>,
    opts: &WorkspaceBuildOptions<'_>,
) -> Result<(Vec<MetadataPackage>, Vec<String>, String), WorkspacePrepError> {
    let (meta, meta_base_root) = meta_pair;
    let (packages_arr, pkg_by_id, node_by_id) = extract_metadata_tables(meta)?;
    let expected_meta_manifest = resolve_expected_meta_manifest(located, meta_base_root)?;
    let target_id = find_target_package_id(packages_arr, &expected_meta_manifest)?;

    let (all_ids, mut normal_edges, build_edges) = traverse_closure_graph(&target_id, &node_by_id)?;
    let mut resolved_pkgs =
        collect_resolved_packages(located, meta_base_root, &all_ids, &pkg_by_id, &node_by_id)?;

    verify_and_refine_closure_features(
        located,
        &target_id,
        &mut resolved_pkgs,
        &mut normal_edges,
        &build_edges,
        parsed_manifests,
        opts,
    )?;

    let extract_dep_ids = topo_sort_normal_deps(&target_id, &normal_edges, &resolved_pkgs)?;
    Ok((resolved_pkgs, extract_dep_ids, target_id))
}

type MetadataTables<'a> = (
    &'a [Value],
    BTreeMap<String, &'a Value>,
    BTreeMap<String, &'a Value>,
);

pub(super) fn extract_metadata_tables(
    meta: &Value,
) -> Result<MetadataTables<'_>, WorkspacePrepError> {
    let packages_arr = meta
        .get("packages")
        .and_then(Value::as_array)
        .ok_or_else(|| {
            let msg = "`cargo metadata` missing `packages` array".to_string();
            WorkspacePrepError::resolution(None, msg.clone(), msg)
        })?;
    let nodes_arr = meta
        .get("resolve")
        .and_then(|r| r.get("nodes"))
        .and_then(Value::as_array)
        .ok_or_else(|| {
            let msg = "`cargo metadata` missing `resolve.nodes` array".to_string();
            WorkspacePrepError::resolution(None, msg.clone(), msg)
        })?;
    let pkg_by_id = index_metadata_values_by_id(packages_arr);
    let node_by_id = index_metadata_values_by_id(nodes_arr);
    Ok((packages_arr, pkg_by_id, node_by_id))
}

fn index_metadata_values_by_id(items: &[Value]) -> BTreeMap<String, &Value> {
    items
        .iter()
        .filter_map(|v| Some((v.get("id")?.as_str()?.to_string(), v)))
        .collect()
}

fn resolve_expected_meta_manifest(
    located: &LocatedWorkspace,
    meta_base_root: &Path,
) -> Result<PathBuf, WorkspacePrepError> {
    let target_rel = located
        .target_manifest
        .strip_prefix(&located.ws_root)
        .map_err(|_| {
            WorkspacePrepError::escape(
                located.target_manifest.display().to_string(),
                "target manifest outside workspace root",
            )
        })?;
    fs::canonicalize(meta_base_root.join(target_rel)).map_err(|e| {
        let msg = format!("failed to resolve metadata target manifest: {e}");
        WorkspacePrepError::resolution(None, msg.clone(), msg)
    })
}

fn collect_resolved_packages(
    located: &LocatedWorkspace,
    meta_base_root: &Path,
    all_ids: &BTreeSet<String>,
    pkg_by_id: &BTreeMap<String, &Value>,
    node_by_id: &BTreeMap<String, &Value>,
) -> Result<Vec<MetadataPackage>, WorkspacePrepError> {
    let mut resolved_pkgs = Vec::with_capacity(all_ids.len());
    for id in all_ids {
        let pkg_val = pkg_by_id.get(id).ok_or_else(|| {
            let msg = format!("resolved package `{id}` missing from metadata `packages`");
            WorkspacePrepError::resolution(None, msg.clone(), msg)
        })?;
        let node_val = node_by_id.get(id).ok_or_else(|| {
            let msg = format!("resolved package `{id}` missing from metadata `resolve.nodes`");
            WorkspacePrepError::resolution(None, msg.clone(), msg)
        })?;
        resolved_pkgs.push(parse_metadata_package(
            located,
            meta_base_root,
            pkg_val,
            node_val,
        )?);
    }
    Ok(resolved_pkgs)
}

pub(super) fn find_target_package_id(
    packages_arr: &[Value],
    expected_manifest: &Path,
) -> Result<String, WorkspacePrepError> {
    for pkg in packages_arr {
        let Some(mp) = pkg.get("manifest_path").and_then(Value::as_str) else {
            continue;
        };
        if let Ok(canon) = fs::canonicalize(mp) {
            if canon == expected_manifest {
                if let Some(id) = pkg.get("id").and_then(Value::as_str) {
                    return Ok(id.to_string());
                }
            }
        }
    }
    let msg = format!(
        "target manifest {} not found in `cargo metadata` packages",
        expected_manifest.display()
    );
    Err(WorkspacePrepError::resolution(
        Some(expected_manifest.display().to_string()),
        msg.clone(),
        msg,
    ))
}

pub(super) fn traverse_closure_graph(
    target_id: &str,
    node_by_id: &BTreeMap<String, &Value>,
) -> Result<ClosureGraph, WorkspacePrepError> {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    let mut normal_edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut build_edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    visited.insert(target_id.to_string());
    queue.push_back(target_id.to_string());

    while let Some(cur_id) = queue.pop_front() {
        let node = node_by_id.get(&cur_id).ok_or_else(|| {
            let msg = format!("dependency node `{cur_id}` missing from resolve graph");
            WorkspacePrepError::resolution(None, msg.clone(), msg)
        })?;
        let (normal, build) = extract_node_dep_ids(node);
        for dep_id in normal.iter().chain(build.iter()) {
            if visited.insert(dep_id.clone()) {
                queue.push_back(dep_id.clone());
            }
        }
        normal_edges.insert(cur_id.clone(), normal);
        build_edges.insert(cur_id, build);
    }
    Ok((visited, normal_edges, build_edges))
}

pub(super) fn verify_and_refine_closure_features(
    located: &LocatedWorkspace,
    target_id: &str,
    pkgs: &mut Vec<MetadataPackage>,
    normal_edges: &mut BTreeMap<String, Vec<String>>,
    build_edges: &BTreeMap<String, Vec<String>>,
    parsed_manifests: &BTreeMap<PathBuf, toml::Value>,
    opts: &WorkspaceBuildOptions<'_>,
) -> Result<(), WorkspacePrepError> {
    let ws_parsed = located.ws_parsed.as_ref();
    let ws_deps = ws_parsed
        .and_then(|v| v.get("workspace"))
        .and_then(|w| w.get("dependencies"))
        .and_then(toml::Value::as_table);
    let pkg_by_id: BTreeMap<String, String> = pkgs
        .iter()
        .map(|p| (p.id.clone(), p.name.clone()))
        .collect();
    let pkg_id_by_name: BTreeMap<String, String> = pkgs
        .iter()
        .map(|p| (p.name.clone(), p.id.clone()))
        .collect();

    let manifests = load_closure_manifests(pkgs, parsed_manifests)?;
    let normal = compute_normal_graph_features(
        target_id,
        opts,
        &pkg_id_by_name,
        &manifests,
        ws_deps,
        ws_parsed,
    )?;
    let active_normal_ids: BTreeSet<String> = normal.feats.keys().cloned().collect();
    let build =
        compute_build_graph_features(&normal, &pkg_id_by_name, &manifests, ws_deps, ws_parsed)?;
    let active_build_ids: BTreeSet<String> = build.feats.keys().cloned().collect();

    audit_closure_feature_edges(
        &active_normal_ids,
        &active_build_ids,
        normal_edges,
        build_edges,
        &normal,
        &build,
        &EdgeAuditCtx {
            manifests: &manifests,
            pkg_by_id: &pkg_by_id,
            ws_deps,
        },
    )?;
    reject_divergent_shared_features(
        &active_normal_ids,
        &active_build_ids,
        &normal,
        &build,
        &pkg_by_id,
    )?;
    apply_refined_closure_features(
        pkgs,
        normal_edges,
        &active_normal_ids,
        &active_build_ids,
        &normal,
        &build,
    );
    Ok(())
}

fn audit_closure_feature_edges(
    active_normal_ids: &BTreeSet<String>,
    active_build_ids: &BTreeSet<String>,
    normal_edges: &BTreeMap<String, Vec<String>>,
    build_edges: &BTreeMap<String, Vec<String>>,
    normal: &GraphFeatures,
    build: &GraphFeatures,
    ctx: &EdgeAuditCtx<'_>,
) -> Result<(), WorkspacePrepError> {
    reject_reachable_target_cfg_deps(active_normal_ids, ctx.manifests, ctx.pkg_by_id)?;
    verify_unvisited_normal_edges_are_inactive_optional(
        active_normal_ids,
        normal_edges,
        &normal.enables,
        ctx.manifests,
        ctx.pkg_by_id,
        ctx.ws_deps,
    )?;
    reject_reachable_target_cfg_deps(active_build_ids, ctx.manifests, ctx.pkg_by_id)?;
    verify_unvisited_build_edges_are_inactive_optional(
        active_normal_ids,
        active_build_ids,
        normal_edges,
        build_edges,
        &normal.enables,
        &build.enables,
        ctx,
    )
}

fn reject_divergent_shared_features(
    active_normal_ids: &BTreeSet<String>,
    active_build_ids: &BTreeSet<String>,
    normal: &GraphFeatures,
    build: &GraphFeatures,
    pkg_by_id: &BTreeMap<String, String>,
) -> Result<(), WorkspacePrepError> {
    for pid in active_normal_ids.intersection(active_build_ids) {
        let n_set = &normal.feats[pid];
        let b_set = &build.feats[pid];
        if n_set != b_set {
            let pkg_name = pkg_by_id.get(pid).map(String::as_str).unwrap_or(pid);
            let n_list: Vec<&str> = n_set.iter().map(String::as_str).collect();
            let b_list: Vec<&str> = b_set.iter().map(String::as_str).collect();
            let msg = format!(
                "divergent features on shared normal/build dependency `{pkg_name}` (normal={n_list:?}, build={b_list:?}); single-model extraction rejects mixed normal/build feature sets to prevent model pollution"
            );
            return Err(WorkspacePrepError::unsupported_flag(msg.clone(), msg));
        }
    }
    Ok(())
}

fn apply_refined_closure_features(
    pkgs: &mut Vec<MetadataPackage>,
    normal_edges: &mut BTreeMap<String, Vec<String>>,
    active_normal_ids: &BTreeSet<String>,
    active_build_ids: &BTreeSet<String>,
    normal: &GraphFeatures,
    build: &GraphFeatures,
) {
    pkgs.retain(|p| active_normal_ids.contains(&p.id) || active_build_ids.contains(&p.id));
    normal_edges.retain(|k, _| active_normal_ids.contains(k));
    for deps in normal_edges.values_mut() {
        deps.retain(|d| active_normal_ids.contains(d));
    }
    for pkg in pkgs.iter_mut() {
        let (exact, enables) = if active_normal_ids.contains(&pkg.id) {
            (&normal.feats[&pkg.id], normal.enables.get(&pkg.id))
        } else {
            (&build.feats[&pkg.id], build.enables.get(&pkg.id))
        };
        pkg.resolved_features = exact.iter().cloned().collect();
        pkg.resolved_dep_enables = enables.cloned().unwrap_or_default();
    }
}

pub(super) struct EdgeAuditCtx<'a> {
    pub(super) manifests: &'a BTreeMap<String, toml::Value>,
    pub(super) pkg_by_id: &'a BTreeMap<String, String>,
    pub(super) ws_deps: Option<&'a toml::map::Map<String, toml::Value>>,
}

pub(super) struct SectionEdgeAudit<'a> {
    pub(super) src_ids: &'a BTreeSet<String>,
    pub(super) active_dst_ids: &'a BTreeSet<String>,
    pub(super) edges: &'a BTreeMap<String, Vec<String>>,
    pub(super) src_enables: &'a BTreeMap<String, BTreeSet<String>>,
    pub(super) sections: &'a [&'a str],
    pub(super) graph_kind: &'a str,
}

pub(super) fn verify_unvisited_normal_edges_are_inactive_optional(
    active_normal_ids: &BTreeSet<String>,
    normal_edges: &BTreeMap<String, Vec<String>>,
    normal_enables: &BTreeMap<String, BTreeSet<String>>,
    manifests: &BTreeMap<String, toml::Value>,
    pkg_by_id: &BTreeMap<String, String>,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
) -> Result<(), WorkspacePrepError> {
    let ctx = EdgeAuditCtx {
        manifests,
        pkg_by_id,
        ws_deps,
    };
    verify_unvisited_edges_for_section(
        &SectionEdgeAudit {
            src_ids: active_normal_ids,
            active_dst_ids: active_normal_ids,
            edges: normal_edges,
            src_enables: normal_enables,
            sections: &["dependencies"],
            graph_kind: "normal",
        },
        &ctx,
    )
}

pub(super) fn verify_unvisited_build_edges_are_inactive_optional(
    active_normal_ids: &BTreeSet<String>,
    active_build_ids: &BTreeSet<String>,
    normal_edges: &BTreeMap<String, Vec<String>>,
    build_edges: &BTreeMap<String, Vec<String>>,
    normal_enables: &BTreeMap<String, BTreeSet<String>>,
    build_enables: &BTreeMap<String, BTreeSet<String>>,
    ctx: &EdgeAuditCtx<'_>,
) -> Result<(), WorkspacePrepError> {
    verify_unvisited_edges_for_section(
        &SectionEdgeAudit {
            src_ids: active_normal_ids,
            active_dst_ids: active_build_ids,
            edges: build_edges,
            src_enables: normal_enables,
            sections: BUILD_DEP_SECTIONS,
            graph_kind: "build",
        },
        ctx,
    )?;
    verify_unvisited_edges_for_section(
        &SectionEdgeAudit {
            src_ids: active_build_ids,
            active_dst_ids: active_build_ids,
            edges: normal_edges,
            src_enables: build_enables,
            sections: &["dependencies"],
            graph_kind: "build",
        },
        ctx,
    )?;
    verify_unvisited_edges_for_section(
        &SectionEdgeAudit {
            src_ids: active_build_ids,
            active_dst_ids: active_build_ids,
            edges: build_edges,
            src_enables: build_enables,
            sections: BUILD_DEP_SECTIONS,
            graph_kind: "build",
        },
        ctx,
    )
}

pub(super) fn verify_unvisited_edges_for_section(
    audit: &SectionEdgeAudit<'_>,
    ctx: &EdgeAuditCtx<'_>,
) -> Result<(), WorkspacePrepError> {
    let &SectionEdgeAudit {
        src_ids,
        active_dst_ids,
        edges,
        src_enables,
        sections,
        graph_kind,
    } = audit;
    let &EdgeAuditCtx {
        manifests,
        pkg_by_id,
        ws_deps,
    } = ctx;
    let empty_enables = BTreeSet::new();
    for src_id in src_ids {
        let Some(dsts) = edges.get(src_id) else {
            continue;
        };
        let manifest = manifests.get(src_id);
        let enables = src_enables.get(src_id).unwrap_or(&empty_enables);
        for dst_id in dsts {
            if active_dst_ids.contains(dst_id) {
                continue;
            }
            let dst_name = pkg_by_id.get(dst_id).map(String::as_str).unwrap_or(dst_id);
            if !is_only_inactive_optional_dep(manifest, sections, dst_name, enables, ws_deps)? {
                let msg = format!(
                    "cannot reliably reconstruct {graph_kind}-dependency feature set for package `{dst_name}` (for example via target-conditional or unsupported dependency redirection); failing closed instead of falling back to merged metadata features"
                );
                return Err(WorkspacePrepError::unsupported_flag(msg.clone(), msg));
            }
        }
    }
    Ok(())
}

pub(super) fn is_only_inactive_optional_dep(
    manifest: Option<&toml::Value>,
    sections: &[&str],
    dst_pkg_name: &str,
    enables: &BTreeSet<String>,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
) -> Result<bool, WorkspacePrepError> {
    let Some(m) = manifest else {
        return Ok(false);
    };
    let mut found_inactive_opt = false;
    for &section in sections {
        let Some(tbl) = m.get(section).and_then(toml::Value::as_table) else {
            continue;
        };
        match check_table_inactive_optional_dep(tbl, dst_pkg_name, enables, ws_deps)? {
            TableOptionalStatus::ActiveOrRequired => return Ok(false),
            TableOptionalStatus::InactiveOptional => found_inactive_opt = true,
            TableOptionalStatus::NotFound => {}
        }
    }
    Ok(found_inactive_opt)
}

enum TableOptionalStatus {
    NotFound,
    InactiveOptional,
    ActiveOrRequired,
}

fn check_table_inactive_optional_dep(
    tbl: &toml::map::Map<String, toml::Value>,
    dst_pkg_name: &str,
    enables: &BTreeSet<String>,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
) -> Result<TableOptionalStatus, WorkspacePrepError> {
    let mut found = false;
    for (dep_key, dep_val) in tbl {
        if resolve_dep_real_pkg_name(dep_key, dep_val, ws_deps)? != dst_pkg_name {
            continue;
        }
        let is_opt = dep_val.get("optional").and_then(toml::Value::as_bool) == Some(true);
        if !is_opt || enables.contains(dep_key) {
            return Ok(TableOptionalStatus::ActiveOrRequired);
        }
        found = true;
    }
    Ok(if found {
        TableOptionalStatus::InactiveOptional
    } else {
        TableOptionalStatus::NotFound
    })
}

pub(super) fn load_closure_manifests(
    pkgs: &[MetadataPackage],
    cached: &BTreeMap<PathBuf, toml::Value>,
) -> Result<BTreeMap<String, toml::Value>, WorkspacePrepError> {
    let mut out = BTreeMap::new();
    for pkg in pkgs {
        let parsed = match cached.get(&pkg.manifest_path) {
            Some(v) => v.clone(),
            None => read_toml_file(&pkg.manifest_path)?,
        };
        out.insert(pkg.id.clone(), parsed);
    }
    Ok(out)
}

pub(super) fn resolve_dep_real_pkg_name(
    dep_key: &str,
    dep_val: &toml::Value,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
) -> Result<String, WorkspacePrepError> {
    if dep_val.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
        let ws_key = dep_val
            .get("package")
            .and_then(toml::Value::as_str)
            .unwrap_or(dep_key);
        let Some(ws_spec) = ws_deps.and_then(|m| m.get(ws_key)) else {
            let msg = format!(
                "workspace dependency `{dep_key}` (`{ws_key}`) is missing from [workspace.dependencies]"
            );
            return Err(WorkspacePrepError::missing_dep(dep_key, msg));
        };
        return Ok(ws_spec
            .get("package")
            .and_then(toml::Value::as_str)
            .unwrap_or(ws_key)
            .to_string());
    }
    Ok(dep_val
        .get("package")
        .and_then(toml::Value::as_str)
        .unwrap_or(dep_key)
        .to_string())
}

pub(super) fn reject_reachable_target_cfg_deps(
    active_ids: &BTreeSet<String>,
    manifests: &BTreeMap<String, toml::Value>,
    pkg_by_id: &BTreeMap<String, String>,
) -> Result<(), WorkspacePrepError> {
    for pid in active_ids {
        let Some(targets) = manifests
            .get(pid)
            .and_then(|m| m.get("target"))
            .and_then(toml::Value::as_table)
        else {
            continue;
        };
        let pkg_name = pkg_by_id.get(pid).map(String::as_str).unwrap_or(pid);
        for (cfg_expr, tgt_val) in targets {
            check_target_table_nonempty_deps(pkg_name, cfg_expr, tgt_val)?;
        }
    }
    Ok(())
}

pub(super) fn check_target_table_nonempty_deps(
    pkg_name: &str,
    cfg_expr: &str,
    tgt_val: &toml::Value,
) -> Result<(), WorkspacePrepError> {
    for sec in NORMAL_AND_BUILD_DEP_SECTIONS {
        let Some(tbl) = tgt_val.get(sec).and_then(toml::Value::as_table) else {
            continue;
        };
        if let Some(first_dep) = tbl.keys().next() {
            let msg = format!(
                "package `{pkg_name}` declares target-conditional `[target.{cfg_expr}.{sec}]` dependency `{first_dep}`; single-model extraction rejects target-conditional normal/build dependency edges (`unsupported_feature_or_cfg`) to prevent silent feature or dependency mismatch"
            );
            return Err(WorkspacePrepError::unsupported_flag(msg.clone(), msg));
        }
    }
    Ok(())
}
