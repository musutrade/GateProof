use super::*;

pub(super) struct GraphFeatures {
    pub(super) feats: BTreeMap<String, BTreeSet<String>>,
    pub(super) enables: BTreeMap<String, BTreeSet<String>>,
    pub(super) dep_reqs: BTreeMap<String, BTreeMap<String, BTreeSet<String>>>,
}

pub(super) fn compute_normal_graph_features(
    target_id: &str,
    opts: &WorkspaceBuildOptions<'_>,
    pkg_id_by_name: &BTreeMap<String, String>,
    manifests: &BTreeMap<String, toml::Value>,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
    ws_parsed: Option<&toml::Value>,
) -> Result<GraphFeatures, WorkspacePrepError> {
    let mut feats: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut enables: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_dep_reqs: BTreeMap<String, BTreeMap<String, BTreeSet<String>>> = BTreeMap::new();
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    let target_entry = feats.entry(target_id.to_string()).or_default();
    if !opts.no_default_features && manifest_has_default_feature(manifests.get(target_id)) {
        target_entry.insert("default".to_string());
    }
    for f in opts.features {
        target_entry.insert(f.clone());
    }
    visited.insert(target_id.to_string());
    queue.push_back(target_id.to_string());

    let mut state = FeaturePropagationState {
        queue: &mut queue,
        visited: &mut visited,
        feats: &mut feats,
        enables: &mut enables,
        all_dep_reqs: &mut all_dep_reqs,
    };
    let graph_ctx = FeatureGraphCtx {
        pkg_id_by_name,
        manifests,
        ws_deps,
        ws_parsed,
    };

    propagate_dep_sections_features(&mut state, &["dependencies"], &graph_ctx)?;
    Ok(GraphFeatures {
        feats,
        enables,
        dep_reqs: all_dep_reqs,
    })
}

pub(super) fn compute_build_graph_features(
    normal: &GraphFeatures,
    pkg_id_by_name: &BTreeMap<String, String>,
    manifests: &BTreeMap<String, toml::Value>,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
    ws_parsed: Option<&toml::Value>,
) -> Result<GraphFeatures, WorkspacePrepError> {
    let mut feats: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut enables: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_dep_reqs: BTreeMap<String, BTreeMap<String, BTreeSet<String>>> = BTreeMap::new();
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    let empty_enables = BTreeSet::new();
    let empty_reqs = BTreeMap::new();
    let graph_ctx = FeatureGraphCtx {
        pkg_id_by_name,
        manifests,
        ws_deps,
        ws_parsed,
    };
    let mut state = FeaturePropagationState {
        queue: &mut queue,
        visited: &mut visited,
        feats: &mut feats,
        enables: &mut enables,
        all_dep_reqs: &mut all_dep_reqs,
    };
    for pkg_id in normal.feats.keys() {
        let Some(manifest) = manifests.get(pkg_id) else {
            continue;
        };
        let dep_enables = normal.enables.get(pkg_id).unwrap_or(&empty_enables);
        let dep_reqs = normal.dep_reqs.get(pkg_id).unwrap_or(&empty_reqs);
        for &section in BUILD_DEP_SECTIONS {
            apply_section_dep_edges(
                manifest,
                section,
                dep_enables,
                dep_reqs,
                &graph_ctx,
                &mut state,
            )?;
        }
    }
    propagate_dep_sections_features(&mut state, NORMAL_AND_BUILD_DEP_SECTIONS, &graph_ctx)?;
    Ok(GraphFeatures {
        feats,
        enables,
        dep_reqs: all_dep_reqs,
    })
}

pub(super) struct FeatureGraphCtx<'a> {
    pub(super) pkg_id_by_name: &'a BTreeMap<String, String>,
    pub(super) manifests: &'a BTreeMap<String, toml::Value>,
    pub(super) ws_deps: Option<&'a toml::map::Map<String, toml::Value>>,
    pub(super) ws_parsed: Option<&'a toml::Value>,
}

pub(super) struct FeaturePropagationState<'a> {
    pub(super) queue: &'a mut VecDeque<String>,
    pub(super) visited: &'a mut BTreeSet<String>,
    pub(super) feats: &'a mut BTreeMap<String, BTreeSet<String>>,
    pub(super) enables: &'a mut BTreeMap<String, BTreeSet<String>>,
    pub(super) all_dep_reqs: &'a mut BTreeMap<String, BTreeMap<String, BTreeSet<String>>>,
}

pub(super) fn propagate_dep_sections_features(
    state: &mut FeaturePropagationState<'_>,
    sections: &[&str],
    ctx: &FeatureGraphCtx<'_>,
) -> Result<(), WorkspacePrepError> {
    while let Some(cur_id) = state.queue.pop_front() {
        let Some(manifest) = ctx.manifests.get(&cur_id) else {
            continue;
        };
        let initial = state.feats.get(&cur_id).cloned().unwrap_or_default();
        let (expanded, dep_enables, dep_reqs) = expand_pkg_features(manifest, &initial);
        state.feats.insert(cur_id.clone(), expanded);
        let pkg_enables = state.enables.entry(cur_id.clone()).or_default();
        pkg_enables.extend(dep_enables);
        let pkg_enables_snapshot = pkg_enables.clone();
        let pkg_reqs = state.all_dep_reqs.entry(cur_id.clone()).or_default();
        for (dep_k, sub_feats) in dep_reqs {
            pkg_reqs.entry(dep_k).or_default().extend(sub_feats);
        }
        let pkg_reqs_snapshot = pkg_reqs.clone();
        for &section in sections {
            apply_section_dep_edges(
                manifest,
                section,
                &pkg_enables_snapshot,
                &pkg_reqs_snapshot,
                ctx,
                state,
            )?;
        }
    }
    Ok(())
}

pub(super) fn apply_section_dep_edges(
    manifest: &toml::Value,
    section: &str,
    dep_enables: &BTreeSet<String>,
    dep_reqs: &BTreeMap<String, BTreeSet<String>>,
    ctx: &FeatureGraphCtx<'_>,
    state: &mut FeaturePropagationState<'_>,
) -> Result<(), WorkspacePrepError> {
    let Some(tbl) = manifest.get(section).and_then(toml::Value::as_table) else {
        return Ok(());
    };
    let edition_year = resolve_pkg_edition_year(manifest, ctx.ws_parsed)?;
    for (dep_key, dep_val) in tbl {
        apply_single_dep_edge(
            dep_key,
            dep_val,
            edition_year,
            dep_enables,
            dep_reqs,
            ctx,
            state,
        )?;
    }
    Ok(())
}

fn apply_single_dep_edge(
    dep_key: &str,
    dep_val: &toml::Value,
    edition_year: u32,
    dep_enables: &BTreeSet<String>,
    dep_reqs: &BTreeMap<String, BTreeSet<String>>,
    ctx: &FeatureGraphCtx<'_>,
    state: &mut FeaturePropagationState<'_>,
) -> Result<(), WorkspacePrepError> {
    let is_optional = dep_val.get("optional").and_then(toml::Value::as_bool) == Some(true);
    if is_optional && !dep_enables.contains(dep_key) {
        return Ok(());
    }
    let target_name = resolve_dep_real_pkg_name(dep_key, dep_val, ctx.ws_deps)?;
    let Some(dep_id) = ctx.pkg_id_by_name.get(&target_name) else {
        return Ok(());
    };
    let (use_default, mut edge_feats) =
        resolve_dep_edge_features(dep_key, dep_val, ctx.ws_deps, edition_year)?;
    if let Some(extra) = dep_reqs.get(dep_key) {
        edge_feats.extend(extra.iter().cloned());
    }
    enqueue_dep_features(dep_id, use_default, edge_feats, ctx.manifests, state);
    Ok(())
}

fn enqueue_dep_features(
    dep_id: &str,
    use_default: bool,
    edge_feats: BTreeSet<String>,
    manifests: &BTreeMap<String, toml::Value>,
    state: &mut FeaturePropagationState<'_>,
) {
    let dep_manifest = manifests.get(dep_id);
    let entry = state.feats.entry(dep_id.to_string()).or_default();
    let before_len = entry.len();
    if use_default && manifest_has_default_feature(dep_manifest) {
        entry.insert("default".to_string());
    }
    entry.extend(edge_feats);
    let is_new = state.visited.insert(dep_id.to_string());
    if is_new || entry.len() > before_len {
        state.queue.push_back(dep_id.to_string());
    }
}

pub(super) fn resolve_pkg_edition_year(
    manifest: &toml::Value,
    ws_parsed: Option<&toml::Value>,
) -> Result<u32, WorkspacePrepError> {
    let Some(ed_val) = manifest.get("package").and_then(|p| p.get("edition")) else {
        return Ok(2015);
    };
    if let Some(s) = ed_val.as_str() {
        return parse_edition_year(s);
    }
    if ed_val.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
        let ws_ed = ws_parsed
            .and_then(|w| w.get("workspace"))
            .and_then(|w| w.get("package"))
            .and_then(|p| p.get("edition"))
            .and_then(toml::Value::as_str)
            .ok_or_else(|| {
                let msg = "package sets `edition.workspace = true`, but `[workspace.package].edition` is missing or invalid".to_string();
                WorkspacePrepError::resolution(None, msg.clone(), msg)
            })?;
        return parse_edition_year(ws_ed);
    }
    let msg = "unsupported `package.edition` value in Cargo.toml".to_string();
    Err(WorkspacePrepError::resolution(None, msg.clone(), msg))
}

pub(super) fn parse_edition_year(raw: &str) -> Result<u32, WorkspacePrepError> {
    let year = raw.parse::<u32>().map_err(|_| {
        let msg = format!("unsupported Cargo edition `{raw}`");
        WorkspacePrepError::resolution(None, msg.clone(), msg)
    })?;
    if year < 2015 {
        let msg = format!("unsupported Cargo edition `{raw}`");
        return Err(WorkspacePrepError::resolution(None, msg.clone(), msg));
    }
    Ok(year)
}

pub(super) fn get_default_features_flag(
    val: &toml::Value,
) -> Result<Option<bool>, WorkspacePrepError> {
    let kebab = val.get("default-features");
    let snake = val.get("default_features");
    if kebab.is_some() && snake.is_some() {
        let msg = "dependency specifies both `default-features` and `default_features`".to_string();
        return Err(WorkspacePrepError::resolution(None, msg.clone(), msg));
    }
    let Some(raw) = kebab.or(snake) else {
        return Ok(None);
    };
    let Some(b) = raw.as_bool() else {
        let msg = "non-boolean `default-features` value in dependency specification".to_string();
        return Err(WorkspacePrepError::resolution(None, msg.clone(), msg));
    };
    Ok(Some(b))
}

pub(super) fn resolve_dep_edge_features(
    dep_key: &str,
    dep_val: &toml::Value,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
    edition_year: u32,
) -> Result<(bool, BTreeSet<String>), WorkspacePrepError> {
    let mut feats = BTreeSet::new();
    let is_ws = dep_val.get("workspace").and_then(toml::Value::as_bool) == Some(true);
    let member_df = get_default_features_flag(dep_val)?;
    let use_default = if is_ws {
        resolve_ws_dep_default_features(
            dep_key,
            dep_val,
            ws_deps,
            edition_year,
            member_df,
            &mut feats,
        )?
    } else {
        member_df.unwrap_or(true)
    };
    collect_str_features(dep_val.get("features"), &mut feats);
    Ok((use_default, feats))
}

fn resolve_ws_dep_default_features(
    dep_key: &str,
    dep_val: &toml::Value,
    ws_deps: Option<&toml::map::Map<String, toml::Value>>,
    edition_year: u32,
    member_df: Option<bool>,
    feats: &mut BTreeSet<String>,
) -> Result<bool, WorkspacePrepError> {
    let lookup = dep_val
        .get("package")
        .and_then(toml::Value::as_str)
        .unwrap_or(dep_key);
    let ws_spec = ws_deps.and_then(|m| m.get(lookup));
    let ws_df = match ws_spec {
        Some(spec) => get_default_features_flag(spec)?.unwrap_or(true),
        None => true,
    };
    collect_str_features(ws_spec.and_then(|s| s.get("features")), feats);
    Ok(match member_df {
        Some(true) => true,
        Some(false) => edition_year < 2024 && ws_df,
        None => ws_df,
    })
}

pub(super) fn collect_str_features(val: Option<&toml::Value>, out: &mut BTreeSet<String>) {
    if let Some(arr) = val.and_then(toml::Value::as_array) {
        out.extend(
            arr.iter()
                .filter_map(toml::Value::as_str)
                .map(str::to_string),
        );
    }
}

pub(super) fn manifest_has_default_feature(manifest: Option<&toml::Value>) -> bool {
    manifest
        .and_then(|m| m.get("features"))
        .and_then(toml::Value::as_table)
        .is_some_and(|t| t.contains_key("default"))
}

pub(super) type ExpandedFeatures = (
    BTreeSet<String>,
    BTreeSet<String>,
    BTreeMap<String, BTreeSet<String>>,
);

pub(super) struct FeatureExpandMeta {
    pub(super) optional_deps: BTreeSet<String>,
    pub(super) dep_suppressed: BTreeSet<String>,
    pub(super) explicit_feats: BTreeSet<String>,
}

pub(super) fn build_feature_expand_meta(manifest: &toml::Value) -> FeatureExpandMeta {
    let optional_deps = collect_optional_dep_keys(manifest);
    let mut dep_suppressed = BTreeSet::new();
    let mut explicit_feats = BTreeSet::new();
    if let Some(tbl) = manifest.get("features").and_then(toml::Value::as_table) {
        for (k, v) in tbl {
            explicit_feats.insert(k.clone());
            if let Some(arr) = v.as_array() {
                for item in arr.iter().filter_map(toml::Value::as_str) {
                    if let Some(dep_name) = item.strip_prefix("dep:") {
                        dep_suppressed.insert(dep_name.to_string());
                    }
                }
            }
        }
    }
    FeatureExpandMeta {
        optional_deps,
        dep_suppressed,
        explicit_feats,
    }
}

struct FeatureExpandState {
    active: BTreeSet<String>,
    dep_enables: BTreeSet<String>,
    dep_reqs: BTreeMap<String, BTreeSet<String>>,
    queue: VecDeque<String>,
}

pub(super) fn expand_pkg_features(
    manifest: &toml::Value,
    initial: &BTreeSet<String>,
) -> ExpandedFeatures {
    let feats_tbl = manifest.get("features").and_then(toml::Value::as_table);
    let meta = build_feature_expand_meta(manifest);
    let mut state = FeatureExpandState {
        active: BTreeSet::new(),
        dep_enables: BTreeSet::new(),
        dep_reqs: BTreeMap::new(),
        queue: VecDeque::new(),
    };
    for f in initial {
        record_feature_spec(f, &meta, &mut state);
    }
    while let Some(cur) = state.queue.pop_front() {
        let Some(entries) = feats_tbl
            .and_then(|t| t.get(&cur))
            .and_then(toml::Value::as_array)
        else {
            continue;
        };
        for item in entries.iter().filter_map(toml::Value::as_str) {
            record_feature_spec(item, &meta, &mut state);
        }
    }
    (state.active, state.dep_enables, state.dep_reqs)
}

fn record_feature_spec(spec: &str, meta: &FeatureExpandMeta, state: &mut FeatureExpandState) {
    if let Some(dep_name) = spec.strip_prefix("dep:") {
        state.dep_enables.insert(dep_name.to_string());
        return;
    }
    if let Some((dep, sub, weak)) = split_dep_feature_spec(spec) {
        record_dep_feature_spec(dep, sub, weak, meta, state);
        return;
    }
    if meta.optional_deps.contains(spec) {
        state.dep_enables.insert(spec.to_string());
    }
    if state.active.insert(spec.to_string()) {
        state.queue.push_back(spec.to_string());
    }
}

fn record_dep_feature_spec(
    dep: &str,
    sub: &str,
    weak: bool,
    meta: &FeatureExpandMeta,
    state: &mut FeatureExpandState,
) {
    state
        .dep_reqs
        .entry(dep.to_string())
        .or_default()
        .insert(sub.to_string());
    if weak {
        return;
    }
    state.dep_enables.insert(dep.to_string());
    if dep_exposes_implicit_or_explicit_feature(meta, dep) && state.active.insert(dep.to_string()) {
        state.queue.push_back(dep.to_string());
    }
}

fn dep_exposes_implicit_or_explicit_feature(meta: &FeatureExpandMeta, dep: &str) -> bool {
    meta.explicit_feats.contains(dep)
        || (meta.optional_deps.contains(dep) && !meta.dep_suppressed.contains(dep))
}

pub(super) fn collect_optional_dep_keys(manifest: &toml::Value) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for sec in NORMAL_AND_BUILD_DEP_SECTIONS {
        if let Some(tbl) = manifest.get(sec).and_then(toml::Value::as_table) {
            for (k, v) in tbl {
                if v.get("optional").and_then(toml::Value::as_bool) == Some(true) {
                    out.insert(k.clone());
                }
            }
        }
    }
    out
}

pub(super) fn split_dep_feature_spec(spec: &str) -> Option<(&str, &str, bool)> {
    let (left, right) = spec.split_once('/')?;
    if let Some(dep) = left.strip_suffix('?') {
        Some((dep, right, true))
    } else {
        Some((left, right, false))
    }
}

pub(super) fn extract_node_dep_ids(node: &Value) -> (Vec<String>, Vec<String>) {
    let mut normal = Vec::new();
    let mut build = Vec::new();
    let Some(deps) = node.get("deps").and_then(Value::as_array) else {
        return (normal, build);
    };
    for dep in deps {
        let Some(pkg_id) = dep.get("pkg").and_then(Value::as_str) else {
            continue;
        };
        let kinds = dep.get("dep_kinds").and_then(Value::as_array);
        let (is_normal, is_build) = classify_dep_kinds(kinds);
        if is_normal {
            normal.push(pkg_id.to_string());
        }
        if is_build {
            build.push(pkg_id.to_string());
        }
    }
    (normal, build)
}

pub(super) fn classify_dep_kinds(kinds: Option<&Vec<Value>>) -> (bool, bool) {
    let Some(arr) = kinds else {
        return (true, false);
    };
    if arr.is_empty() {
        return (true, false);
    }
    let mut is_normal = false;
    let mut is_build = false;
    for dk in arr {
        match dk.get("kind").and_then(Value::as_str) {
            None => is_normal = true,
            Some("build") => is_build = true,
            Some(_) => {}
        }
    }
    (is_normal, is_build)
}

pub(super) fn parse_metadata_package(
    located: &LocatedWorkspace,
    meta_base_root: &Path,
    pkg_val: &Value,
    node_val: &Value,
) -> Result<MetadataPackage, WorkspacePrepError> {
    let id = pkg_val
        .get("id")
        .and_then(Value::as_str)
        .unwrap_or_default()
        .to_string();
    let name = pkg_val
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or_default()
        .to_string();
    reject_external_metadata_source(pkg_val, &name)?;

    let (orig_manifest, crate_dir) =
        resolve_pkg_manifest_and_dir(located, meta_base_root, pkg_val, &name)?;
    let rel_dir = rel_slash(&located.ws_root, &crate_dir);
    let (crate_ident, has_lib_target) = extract_lib_target_ident(pkg_val, &name);
    let target_src_paths = extract_metadata_target_src_paths(located, meta_base_root, pkg_val)?;
    let resolved_features = extract_sorted_node_features(node_val);

    Ok(MetadataPackage {
        id,
        name,
        crate_ident,
        has_lib_target,
        manifest_path: orig_manifest,
        crate_dir,
        rel_dir,
        target_src_paths,
        resolved_features,
        resolved_dep_enables: BTreeSet::new(),
    })
}

fn reject_external_metadata_source(pkg_val: &Value, name: &str) -> Result<(), WorkspacePrepError> {
    if let Some(src) = pkg_val.get("source").and_then(Value::as_str) {
        let msg = format!(
            "unsupported external dependency `{name}` (source `{src}`); only workspace-internal `path` dependencies are permitted"
        );
        return Err(WorkspacePrepError::unsupported_dep(
            Some(name.to_string()),
            msg.clone(),
            msg,
        ));
    }
    Ok(())
}

fn resolve_pkg_manifest_and_dir(
    located: &LocatedWorkspace,
    meta_base_root: &Path,
    pkg_val: &Value,
    name: &str,
) -> Result<(PathBuf, PathBuf), WorkspacePrepError> {
    let mp_raw = pkg_val
        .get("manifest_path")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            let msg = format!("package `{name}` missing `manifest_path` in metadata");
            WorkspacePrepError::resolution(Some(name.to_string()), msg.clone(), msg)
        })?;
    let mp_canon = fs::canonicalize(mp_raw).map_err(|e| {
        let msg = format!("failed to canonicalize package manifest {mp_raw}: {e}");
        WorkspacePrepError::missing_dep(mp_raw, msg)
    })?;
    let rel_manifest = mp_canon.strip_prefix(meta_base_root).map_err(|_| {
        WorkspacePrepError::escape(
            mp_raw,
            format!(
                "resolved dependency `{name}` at {} escapes workspace root {}",
                mp_canon.display(),
                located.ws_root.display()
            ),
        )
    })?;
    let orig_manifest =
        validate_existing_file_inside(&located.ws_root.join(rel_manifest), &located.ws_root, name)?;
    let crate_dir = orig_manifest
        .parent()
        .ok_or_else(|| {
            let msg = format!("package `{name}` manifest has no parent");
            WorkspacePrepError::resolution(Some(name.to_string()), msg.clone(), msg)
        })?
        .to_path_buf();
    Ok((orig_manifest, crate_dir))
}

fn extract_sorted_node_features(node_val: &Value) -> Vec<String> {
    let mut resolved_features: Vec<String> = node_val
        .get("features")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(Value::as_str)
                .map(str::to_string)
                .collect()
        })
        .unwrap_or_default();
    resolved_features.sort();
    resolved_features.dedup();
    resolved_features
}

pub(super) fn extract_metadata_target_src_paths(
    located: &LocatedWorkspace,
    meta_base_root: &Path,
    pkg_val: &Value,
) -> Result<BTreeSet<PathBuf>, WorkspacePrepError> {
    let mut out = BTreeSet::new();
    let Some(targets) = pkg_val.get("targets").and_then(Value::as_array) else {
        return Ok(out);
    };
    for t in targets {
        let Some(src_raw) = t.get("src_path").and_then(Value::as_str) else {
            continue;
        };
        let Ok(src_canon) = fs::canonicalize(src_raw) else {
            continue;
        };
        let rel = src_canon.strip_prefix(meta_base_root).map_err(|_| {
            WorkspacePrepError::escape(
                src_raw,
                format!(
                    "target src_path {} escapes workspace root {}",
                    src_canon.display(),
                    located.ws_root.display()
                ),
            )
        })?;
        let orig = validate_existing_file_inside(
            &located.ws_root.join(rel),
            &located.ws_root,
            "target.src_path",
        )?;
        out.insert(orig);
    }
    Ok(out)
}

pub(super) fn extract_lib_target_ident(pkg_val: &Value, fallback_name: &str) -> (String, bool) {
    if let Some(targets) = pkg_val.get("targets").and_then(Value::as_array) {
        for t in targets {
            let kinds = t.get("kind").and_then(Value::as_array);
            let is_lib = kinds.is_some_and(|arr| {
                arr.iter()
                    .filter_map(Value::as_str)
                    .any(|k| matches!(k, "lib" | "rlib"))
            });
            if is_lib {
                if let Some(tname) = t.get("name").and_then(Value::as_str) {
                    return (tname.replace('-', "_"), true);
                }
            }
        }
    }
    (fallback_name.replace('-', "_"), false)
}

pub(super) fn topo_sort_normal_deps(
    target_id: &str,
    normal_edges: &BTreeMap<String, Vec<String>>,
    pkgs: &[MetadataPackage],
) -> Result<Vec<String>, WorkspacePrepError> {
    let normal_dep_set = collect_normal_dep_ids(target_id, normal_edges);
    let pkg_map: BTreeMap<&str, &MetadataPackage> =
        pkgs.iter().map(|p| (p.id.as_str(), p)).collect();
    let (mut in_degree, dependents) =
        build_normal_dep_dag(&normal_dep_set, normal_edges, &pkg_map)?;
    kahn_topo_sort(&normal_dep_set, &pkg_map, &mut in_degree, &dependents)
}

pub(super) fn collect_normal_dep_ids(
    target_id: &str,
    normal_edges: &BTreeMap<String, Vec<String>>,
) -> BTreeSet<String> {
    let mut normal_dep_set = BTreeSet::new();
    let mut q = VecDeque::new();
    if let Some(direct) = normal_edges.get(target_id) {
        enqueue_normal_children(direct, None, &mut normal_dep_set, &mut q);
    }
    while let Some(cur) = q.pop_front() {
        if let Some(children) = normal_edges.get(&cur) {
            enqueue_normal_children(children, Some(target_id), &mut normal_dep_set, &mut q);
        }
    }
    normal_dep_set
}

fn enqueue_normal_children(
    children: &[String],
    skip_id: Option<&str>,
    visited: &mut BTreeSet<String>,
    queue: &mut VecDeque<String>,
) {
    for c in children {
        if skip_id != Some(c.as_str()) && visited.insert(c.clone()) {
            queue.push_back(c.clone());
        }
    }
}

pub(super) type DepDag = (BTreeMap<String, usize>, BTreeMap<String, Vec<String>>);

pub(super) fn build_normal_dep_dag(
    normal_dep_set: &BTreeSet<String>,
    normal_edges: &BTreeMap<String, Vec<String>>,
    pkg_map: &BTreeMap<&str, &MetadataPackage>,
) -> Result<DepDag, WorkspacePrepError> {
    let mut in_degree: BTreeMap<String, usize> = BTreeMap::new();
    let mut dependents: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for id in normal_dep_set {
        let pkg = pkg_map.get(id.as_str()).ok_or_else(|| {
            let msg = format!("missing normal dependency metadata for `{id}`");
            WorkspacePrepError::resolution(None, msg.clone(), msg)
        })?;
        if !pkg.has_lib_target {
            let msg = format!(
                "workspace dependency `{}` has no Rust library target (`lib`/`rlib`) and cannot be Lean-extracted",
                pkg.name
            );
            return Err(WorkspacePrepError::unsupported_dep(
                Some(pkg.name.clone()),
                msg.clone(),
                msg,
            ));
        }
        in_degree.entry(id.clone()).or_insert(0);
        if let Some(deps) = normal_edges.get(id) {
            for dep in deps {
                if normal_dep_set.contains(dep) {
                    *in_degree.entry(id.clone()).or_insert(0) += 1;
                    dependents.entry(dep.clone()).or_default().push(id.clone());
                }
            }
        }
    }
    Ok((in_degree, dependents))
}
