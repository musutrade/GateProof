use super::{
    FallbackEvent, FallbackReason, IncrementalArtifactStore, IncrementalExecutionMode,
    IncrementalReuseKeyInput, ModuleArtifactKeyInput, ModuleStoreLookup, VersionBindings,
    INCREMENTAL_GRAPH_SCHEMA, INCREMENTAL_MODULE_CACHE_SCHEMA,
};
use crate::runtime::sha256_bytes;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DepNodeKind {
    RustFunction,
    Callsite,
    ExplicitTheorem,
    HelperLemma,
    LeanModule,
    ModelArtifact,
    RuntimeDependency,
    ContractGroup,
}

/// Directed dependency edge (`from` depends on `to`).
/// When `to` changes, `from` is in the reverse closure and must be re-verified.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DepEdgeKind {
    Calls,
    Obligates,
    UsesLemma,
    ImportsModule,
    DependsOnModel,
    DependsOnRuntime,
    BelongsToGroup,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DepNode {
    pub id: String,
    pub kind: DepNodeKind,
    pub content_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub module_name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub group_id: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct DepEdge {
    pub from: String,
    pub to: String,
    pub kind: DepEdgeKind,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DependencyGraph {
    pub schema: String,
    pub versions: VersionBindings,
    pub graph_complete: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unknown_dependencies: Vec<String>,
    pub nodes: BTreeMap<String, DepNode>,
    pub edges: BTreeSet<DepEdge>,
}

impl DependencyGraph {
    pub fn new(versions: VersionBindings) -> Self {
        Self {
            schema: INCREMENTAL_GRAPH_SCHEMA.to_string(),
            versions,
            graph_complete: true,
            unknown_dependencies: Vec::new(),
            nodes: BTreeMap::new(),
            edges: BTreeSet::new(),
        }
    }

    pub fn insert_node(&mut self, node: DepNode) {
        self.nodes.insert(node.id.clone(), node);
    }

    pub fn add_edge(&mut self, from: impl Into<String>, to: impl Into<String>, kind: DepEdgeKind) {
        self.edges.insert(DepEdge {
            from: from.into(),
            to: to.into(),
            kind,
        });
    }

    pub fn digest_sha256(&self) -> Result<String, FallbackEvent> {
        let bytes = serde_json::to_vec(self).map_err(|e| {
            FallbackEvent::new(
                FallbackReason::UnknownDependencies,
                format!("failed to serialize dependency graph: {e}"),
            )
        })?;
        Ok(sha256_bytes(&bytes))
    }

    pub fn validate(&self, role: &str) -> Result<(), FallbackEvent> {
        if self.schema != INCREMENTAL_GRAPH_SCHEMA {
            return Err(FallbackEvent::new(
                FallbackReason::BaselineMigration,
                format!(
                    "{role} dependency graph schema `{}` != `{INCREMENTAL_GRAPH_SCHEMA}`",
                    self.schema
                ),
            ));
        }
        self.versions.validate()?;
        if !self.graph_complete || !self.unknown_dependencies.is_empty() {
            return Err(FallbackEvent::new(
                FallbackReason::UnknownDependencies,
                format!(
                    "{role} dependency graph incomplete (complete={}, unknown={:?})",
                    self.graph_complete, self.unknown_dependencies
                ),
            ));
        }
        validate_graph_nodes_and_edges(self, role)
    }

    pub fn lean_module_ids(&self) -> BTreeSet<String> {
        self.nodes
            .values()
            .filter(|n| n.kind == DepNodeKind::LeanModule)
            .map(|n| n.id.clone())
            .collect()
    }

    /// Return candidate Lean modules in topological dependency order (dependencies before importers).
    /// Fails closed to `UnknownDependencies` if a module import cycle exists.
    pub fn topo_sort_lean_modules(&self) -> Result<Vec<String>, FallbackEvent> {
        let modules = self.lean_module_ids();
        let mut in_degree: BTreeMap<String, usize> =
            modules.iter().map(|m| (m.clone(), 0)).collect();
        let mut rev_imports: BTreeMap<String, Vec<String>> = BTreeMap::new();

        for edge in &self.edges {
            if edge.kind == DepEdgeKind::ImportsModule
                && modules.contains(&edge.from)
                && modules.contains(&edge.to)
            {
                if let Some(deg) = in_degree.get_mut(&edge.from) {
                    *deg += 1;
                }
                rev_imports
                    .entry(edge.to.clone())
                    .or_default()
                    .push(edge.from.clone());
            }
        }
        run_kahn_topo_sort(in_degree, rev_imports, modules.len())
    }
}

fn validate_graph_nodes_and_edges(
    graph: &DependencyGraph,
    role: &str,
) -> Result<(), FallbackEvent> {
    for (id, node) in &graph.nodes {
        if id != &node.id || node.content_sha256.trim().is_empty() {
            return Err(FallbackEvent::new(
                FallbackReason::UnknownDependencies,
                format!("{role} graph node `{id}` has mismatched id or empty content digest"),
            ));
        }
    }
    for edge in &graph.edges {
        if !graph.nodes.contains_key(&edge.from) || !graph.nodes.contains_key(&edge.to) {
            return Err(FallbackEvent::new(
                FallbackReason::UnknownDependencies,
                format!(
                    "{role} graph edge `{}` -> `{}` references unknown node",
                    edge.from, edge.to
                ),
            ));
        }
    }
    Ok(())
}

fn run_kahn_topo_sort(
    mut in_degree: BTreeMap<String, usize>,
    mut rev_imports: BTreeMap<String, Vec<String>>,
    expected_len: usize,
) -> Result<Vec<String>, FallbackEvent> {
    let mut ready: BTreeSet<String> = in_degree
        .iter()
        .filter(|(_, &deg)| deg == 0)
        .map(|(m, _)| m.clone())
        .collect();
    let mut ordered = Vec::with_capacity(expected_len);

    while let Some(next) = ready.pop_first() {
        ordered.push(next.clone());
        if let Some(importers) = rev_imports.remove(&next) {
            for imp in importers {
                decrement_module_indegree(&imp, &mut in_degree, &mut ready);
            }
        }
    }
    if ordered.len() != expected_len {
        return Err(FallbackEvent::new(
            FallbackReason::UnknownDependencies,
            "cyclic Lean module imports detected in dependency graph",
        ));
    }
    Ok(ordered)
}

fn decrement_module_indegree(
    module: &str,
    in_degree: &mut BTreeMap<String, usize>,
    ready: &mut BTreeSet<String>,
) {
    if let Some(deg) = in_degree.get_mut(module) {
        *deg = deg.saturating_sub(1);
        if *deg == 0 {
            ready.insert(module.to_string());
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImpactAnalysis {
    pub changed_seeds: BTreeSet<String>,
    pub affected_nodes: BTreeSet<String>,
    pub affected_theorems: BTreeSet<String>,
    pub affected_modules: BTreeSet<String>,
    pub reusable_modules: BTreeSet<String>,
    pub baseline_graph_sha256: String,
    pub candidate_graph_sha256: String,
}

/// Compute the affected set via the union of reverse closures across BOTH the baseline graph and
/// candidate graph (`rev_closure(baseline, seeds) ∪ rev_closure(candidate, seeds)`), expanded to
/// Lean `.olean` sub-module granularity.
pub fn compute_bidirectional_impact(
    baseline: &DependencyGraph,
    candidate: &DependencyGraph,
) -> Result<ImpactAnalysis, FallbackEvent> {
    baseline.validate("baseline")?;
    candidate.validate("candidate")?;
    candidate
        .versions
        .check_compatible_with(&baseline.versions)?;

    let changed_seeds = collect_changed_seeds(baseline, candidate);
    let rev_base = reverse_closure(baseline, &changed_seeds);
    let rev_cand = reverse_closure(candidate, &changed_seeds);
    let mut affected_nodes: BTreeSet<String> = rev_base.union(&rev_cand).cloned().collect();

    let dirty_modules = expand_dirty_modules(baseline, candidate, &affected_nodes);
    affected_nodes.extend(dirty_modules.iter().cloned());
    let affected_theorems =
        collect_affected_theorems(baseline, candidate, &affected_nodes, &dirty_modules);
    let candidate_modules = candidate.lean_module_ids();
    let baseline_modules = baseline.lean_module_ids();
    let reusable_modules: BTreeSet<String> = candidate_modules
        .iter()
        .filter(|m| baseline_modules.contains(*m) && !dirty_modules.contains(*m))
        .cloned()
        .collect();
    let affected_modules: BTreeSet<String> = candidate_modules
        .iter()
        .filter(|m| !reusable_modules.contains(*m))
        .cloned()
        .collect();

    Ok(ImpactAnalysis {
        changed_seeds,
        affected_nodes,
        affected_theorems,
        affected_modules,
        reusable_modules,
        baseline_graph_sha256: baseline.digest_sha256()?,
        candidate_graph_sha256: candidate.digest_sha256()?,
    })
}

fn collect_changed_seeds(
    baseline: &DependencyGraph,
    candidate: &DependencyGraph,
) -> BTreeSet<String> {
    let mut seeds = BTreeSet::new();
    for (id, base_node) in &baseline.nodes {
        if candidate.nodes.get(id) != Some(base_node) {
            seeds.insert(id.clone());
        }
    }
    for (id, cand_node) in &candidate.nodes {
        if baseline.nodes.get(id) != Some(cand_node) {
            seeds.insert(id.clone());
        }
    }
    for edge in baseline.edges.symmetric_difference(&candidate.edges) {
        seeds.insert(edge.from.clone());
        seeds.insert(edge.to.clone());
    }
    seeds
}

fn build_reverse_adjacency(graph: &DependencyGraph) -> BTreeMap<String, Vec<String>> {
    let mut rev: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for edge in &graph.edges {
        rev.entry(edge.to.clone())
            .or_default()
            .push(edge.from.clone());
    }
    rev
}

/// Traverse reverse dependency edges (`to -> from`) starting from `seeds` present in `graph`.
pub fn reverse_closure(graph: &DependencyGraph, seeds: &BTreeSet<String>) -> BTreeSet<String> {
    let rev = build_reverse_adjacency(graph);
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for seed in seeds {
        if graph.nodes.contains_key(seed) && visited.insert(seed.clone()) {
            queue.push_back(seed.clone());
        }
    }
    while let Some(cur) = queue.pop_front() {
        if let Some(dependents) = rev.get(&cur) {
            for dep in dependents {
                if visited.insert(dep.clone()) {
                    queue.push_back(dep.clone());
                }
            }
        }
    }
    visited
}

fn expand_dirty_modules(
    baseline: &DependencyGraph,
    candidate: &DependencyGraph,
    affected_nodes: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut module_seeds = BTreeSet::new();
    collect_owning_modules(baseline, affected_nodes, &mut module_seeds);
    collect_owning_modules(candidate, affected_nodes, &mut module_seeds);

    let rev_base = reverse_module_import_closure(baseline, &module_seeds);
    let rev_cand = reverse_module_import_closure(candidate, &module_seeds);
    rev_base.union(&rev_cand).cloned().collect()
}

fn collect_owning_modules(
    graph: &DependencyGraph,
    affected_nodes: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    for id in affected_nodes {
        if let Some(node) = graph.nodes.get(id) {
            if node.kind == DepNodeKind::LeanModule {
                out.insert(node.id.clone());
            }
            if let Some(ref m) = node.module_name {
                out.insert(m.clone());
            }
        }
    }
}

fn reverse_module_import_closure(
    graph: &DependencyGraph,
    seeds: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut rev_imports: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for edge in &graph.edges {
        if edge.kind == DepEdgeKind::ImportsModule {
            rev_imports
                .entry(edge.to.clone())
                .or_default()
                .push(edge.from.clone());
        }
    }
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for seed in seeds {
        if visited.insert(seed.clone()) {
            queue.push_back(seed.clone());
        }
    }
    while let Some(cur) = queue.pop_front() {
        if let Some(importers) = rev_imports.get(&cur) {
            for imp in importers {
                if visited.insert(imp.clone()) {
                    queue.push_back(imp.clone());
                }
            }
        }
    }
    visited
}

fn collect_affected_theorems(
    baseline: &DependencyGraph,
    candidate: &DependencyGraph,
    affected_nodes: &BTreeSet<String>,
    dirty_modules: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for graph in [baseline, candidate] {
        for node in graph.nodes.values() {
            if node.kind != DepNodeKind::ExplicitTheorem {
                continue;
            }
            let in_dirty_mod = node
                .module_name
                .as_ref()
                .is_some_and(|m| dirty_modules.contains(m));
            if affected_nodes.contains(&node.id) || in_dirty_mod {
                out.insert(node.id.clone());
            }
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SubmoduleSpec {
    pub module_name: String,
    pub olean_rel_path: String,
    pub source_sha256: String,
    pub imports: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ModuleAction {
    ReuseVerifiedOlean {
        artifact_key: String,
        olean_sha256: String,
        verified_files: usize,
    },
    CompileFresh {
        artifact_key: Option<String>,
        reason: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlannedModuleStep {
    pub module_name: String,
    pub olean_rel_path: String,
    pub action: ModuleAction,
}

#[derive(Debug, Clone)]
pub struct IncrementalPlanRequest<'a> {
    pub requested_mode: IncrementalExecutionMode,
    pub reuse_key_input: &'a IncrementalReuseKeyInput,
    pub baseline_graph: Option<&'a DependencyGraph>,
    pub candidate_graph: &'a DependencyGraph,
    pub modules: &'a [SubmoduleSpec],
    /// Pre-verified SHA-256 digests of external/base `.olean`s such as `"Model"`.
    pub base_import_digests: &'a BTreeMap<String, String>,
    pub store: Option<&'a IncrementalArtifactStore>,
    pub restore_dest_root: Option<&'a Path>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IncrementalPlan {
    pub requested_mode: IncrementalExecutionMode,
    pub effective_mode: IncrementalExecutionMode,
    pub reuse_key_sha256: Option<String>,
    pub environment_key_sha256: Option<String>,
    pub module_steps: Vec<PlannedModuleStep>,
    pub reused_modules: BTreeSet<String>,
    pub reverified_modules: BTreeSet<String>,
    pub affected_theorems: BTreeSet<String>,
    pub fallback_events: Vec<FallbackEvent>,
    /// Invariant: full callsite inventory is ALWAYS regenerated for the actual candidate.
    pub regenerate_full_callsite_inventory: bool,
    /// Invariant: live kernels (`Challenge`, `Solution`, `lake comparator`, `nanoda`) ALWAYS run.
    pub run_live_kernels: bool,
    /// Invariant: independent candidate receipt is ALWAYS minted fresh.
    pub issue_independent_receipt: bool,
    /// Invariant: verification verdicts are NEVER cached.
    pub verdicts_cached: bool,
}

/// Build an execution plan for Lean `Solution` sub-module `.olean` reuse.
/// Strictly fail-closed: any missing/incomplete dependency graph, baseline migration, version
/// mismatch, missing key binding, cache corruption, or interrupted concurrent write falls back to
/// full-group compilation while still regenerating the full callsite inventory and running all
/// live kernels.
pub fn plan_incremental_verification(req: &IncrementalPlanRequest<'_>) -> IncrementalPlan {
    let env_key = req.reuse_key_input.environment.compute_key().ok();
    let reuse_key = match req.reuse_key_input.compute_key() {
        Ok(key) => Some(key),
        Err(ev) => {
            return full_group_fallback(req, env_key, None, vec![ev]);
        }
    };

    if req.requested_mode == IncrementalExecutionMode::FullGroup {
        return full_group_fallback(
            req,
            env_key,
            reuse_key,
            vec![FallbackEvent::new(
                FallbackReason::ForcedFullGroup,
                "full-group verification mode explicitly requested",
            )],
        );
    }

    let Some(baseline_graph) = req.baseline_graph else {
        return full_group_fallback(
            req,
            env_key,
            reuse_key,
            vec![FallbackEvent::new(
                FallbackReason::BaselineMigration,
                "baseline dependency graph unavailable; falling back to full-group verification",
            )],
        );
    };

    if let Err(ev) = req
        .reuse_key_input
        .environment
        .versions
        .check_compatible_with(&baseline_graph.versions)
    {
        return full_group_fallback(req, env_key, reuse_key, vec![ev]);
    }

    let impact = match compute_bidirectional_impact(baseline_graph, req.candidate_graph) {
        Ok(imp) => imp,
        Err(ev) => return full_group_fallback(req, env_key, reuse_key, vec![ev]),
    };

    let ordered_modules = match order_submodules_topologically(req.candidate_graph, req.modules) {
        Ok(list) => list,
        Err(ev) => return full_group_fallback(req, env_key, reuse_key, vec![ev]),
    };

    let env_key_str = env_key.clone().unwrap_or_default();
    match resolve_module_actions(req, &impact, &ordered_modules, &env_key_str) {
        Ok(resolved) => build_incremental_plan(req, env_key, reuse_key, &impact, resolved),
        Err(ev) => full_group_fallback(req, env_key, reuse_key, vec![ev]),
    }
}

struct ResolvedModuleActions {
    steps: Vec<PlannedModuleStep>,
    reused: BTreeSet<String>,
    reverified: BTreeSet<String>,
    fallback_events: Vec<FallbackEvent>,
}

fn resolve_module_actions(
    req: &IncrementalPlanRequest<'_>,
    impact: &ImpactAnalysis,
    ordered_modules: &[&SubmoduleSpec],
    env_key: &str,
) -> Result<ResolvedModuleActions, FallbackEvent> {
    let mut known_olean_digests = req.base_import_digests.clone();
    let mut steps = Vec::with_capacity(ordered_modules.len());
    let mut reused = BTreeSet::new();
    let mut reverified = BTreeSet::new();
    let mut fallback_events = Vec::new();

    for spec in ordered_modules {
        let step = decide_single_module_step(
            req,
            impact,
            spec,
            env_key,
            &mut known_olean_digests,
            &mut fallback_events,
        )?;
        match &step.action {
            ModuleAction::ReuseVerifiedOlean { .. } => {
                reused.insert(spec.module_name.clone());
            }
            ModuleAction::CompileFresh { .. } => {
                reverified.insert(spec.module_name.clone());
            }
        }
        steps.push(step);
    }

    Ok(ResolvedModuleActions {
        steps,
        reused,
        reverified,
        fallback_events,
    })
}

fn decide_single_module_step(
    req: &IncrementalPlanRequest<'_>,
    impact: &ImpactAnalysis,
    spec: &SubmoduleSpec,
    env_key: &str,
    known_olean_digests: &mut BTreeMap<String, String>,
    fallback_events: &mut Vec<FallbackEvent>,
) -> Result<PlannedModuleStep, FallbackEvent> {
    if !impact.reusable_modules.contains(&spec.module_name) {
        return Ok(compile_fresh_step(
            spec,
            None,
            "module is in bidirectional reverse-closure affected set",
        ));
    }

    let Some(imported_digests) = collect_imported_digests(&spec.imports, known_olean_digests)
    else {
        return Ok(compile_fresh_step(
            spec,
            None,
            "imported module was recompiled or has no verified olean digest",
        ));
    };

    let artifact_key = compute_module_artifact_key(
        env_key,
        &req.reuse_key_input.contract_sha256,
        spec,
        imported_digests,
    )?;

    let (Some(store), Some(dest_root)) = (req.store, req.restore_dest_root) else {
        fallback_events.push(FallbackEvent::new(
            FallbackReason::CacheMissing,
            format!("no incremental store configured for `{}`", spec.module_name),
        ));
        return Ok(compile_fresh_step(
            spec,
            Some(artifact_key),
            "incremental artifact store disabled",
        ));
    };

    lookup_and_apply_module_cache(
        store,
        dest_root,
        spec,
        artifact_key,
        known_olean_digests,
        fallback_events,
    )
}

fn lookup_and_apply_module_cache(
    store: &IncrementalArtifactStore,
    dest_root: &Path,
    spec: &SubmoduleSpec,
    artifact_key: String,
    known_olean_digests: &mut BTreeMap<String, String>,
    fallback_events: &mut Vec<FallbackEvent>,
) -> Result<PlannedModuleStep, FallbackEvent> {
    match store.lookup_module(
        &artifact_key,
        &spec.module_name,
        &spec.olean_rel_path,
        dest_root,
    ) {
        ModuleStoreLookup::Hit(restored) => {
            known_olean_digests.insert(spec.module_name.clone(), restored.olean_sha256.clone());
            Ok(PlannedModuleStep {
                module_name: spec.module_name.clone(),
                olean_rel_path: spec.olean_rel_path.clone(),
                action: ModuleAction::ReuseVerifiedOlean {
                    artifact_key,
                    olean_sha256: restored.olean_sha256,
                    verified_files: restored.verified_files,
                },
            })
        }
        ModuleStoreLookup::Miss => {
            fallback_events.push(FallbackEvent::new(
                FallbackReason::CacheMissing,
                format!("cache miss for unchanged module `{}`", spec.module_name),
            ));
            Ok(compile_fresh_step(
                spec,
                Some(artifact_key),
                "cache miss; compiling module fresh and publishing verified olean",
            ))
        }
        ModuleStoreLookup::Fallback(ev) => Err(ev),
    }
}

fn collect_imported_digests(
    imports: &[String],
    known_digests: &BTreeMap<String, String>,
) -> Option<BTreeMap<String, String>> {
    let mut map = BTreeMap::new();
    for imp in imports {
        let sha = known_digests.get(imp)?;
        map.insert(imp.clone(), sha.clone());
    }
    Some(map)
}

fn compute_module_artifact_key(
    env_key: &str,
    contract_sha256: &str,
    spec: &SubmoduleSpec,
    imported_artifact_sha256s: BTreeMap<String, String>,
) -> Result<String, FallbackEvent> {
    ModuleArtifactKeyInput {
        schema: INCREMENTAL_MODULE_CACHE_SCHEMA.to_string(),
        environment_key_sha256: env_key.to_string(),
        contract_sha256: contract_sha256.to_string(),
        module_name: spec.module_name.clone(),
        module_source_sha256: spec.source_sha256.clone(),
        imported_artifact_sha256s,
    }
    .compute_key()
}

fn order_submodules_topologically<'a>(
    candidate_graph: &DependencyGraph,
    modules: &'a [SubmoduleSpec],
) -> Result<Vec<&'a SubmoduleSpec>, FallbackEvent> {
    let by_name: BTreeMap<&str, &'a SubmoduleSpec> = modules
        .iter()
        .map(|m| (m.module_name.as_str(), m))
        .collect();
    let topo_ids = candidate_graph.topo_sort_lean_modules()?;
    let mut ordered = Vec::with_capacity(modules.len());
    let mut seen = BTreeSet::new();
    for id in &topo_ids {
        if let Some(&spec) = by_name.get(id.as_str()) {
            ordered.push(spec);
            seen.insert(id.as_str());
        }
    }
    if ordered.len() != modules.len() {
        return Err(FallbackEvent::new(
            FallbackReason::UnknownDependencies,
            "submodule list contains module(s) missing from candidate dependency graph",
        ));
    }
    Ok(ordered)
}

fn build_incremental_plan(
    req: &IncrementalPlanRequest<'_>,
    env_key: Option<String>,
    reuse_key: Option<String>,
    impact: &ImpactAnalysis,
    resolved: ResolvedModuleActions,
) -> IncrementalPlan {
    let effective_mode = if resolved.reused.is_empty() {
        IncrementalExecutionMode::FullGroup
    } else {
        IncrementalExecutionMode::Incremental
    };
    IncrementalPlan {
        requested_mode: req.requested_mode,
        effective_mode,
        reuse_key_sha256: reuse_key,
        environment_key_sha256: env_key,
        module_steps: resolved.steps,
        reused_modules: resolved.reused,
        reverified_modules: resolved.reverified,
        affected_theorems: impact.affected_theorems.clone(),
        fallback_events: resolved.fallback_events,
        regenerate_full_callsite_inventory: true,
        run_live_kernels: true,
        issue_independent_receipt: true,
        verdicts_cached: false,
    }
}

fn full_group_fallback(
    req: &IncrementalPlanRequest<'_>,
    env_key: Option<String>,
    reuse_key: Option<String>,
    fallback_events: Vec<FallbackEvent>,
) -> IncrementalPlan {
    let reason = fallback_events
        .first()
        .map(|e| e.detail.clone())
        .unwrap_or_else(|| "full-group verification".to_string());
    let module_steps: Vec<PlannedModuleStep> = req
        .modules
        .iter()
        .map(|m| compile_fresh_step(m, None, &reason))
        .collect();
    let reverified_modules: BTreeSet<String> =
        req.modules.iter().map(|m| m.module_name.clone()).collect();
    let affected_theorems: BTreeSet<String> = req
        .candidate_graph
        .nodes
        .values()
        .filter(|n| n.kind == DepNodeKind::ExplicitTheorem)
        .map(|n| n.id.clone())
        .collect();
    IncrementalPlan {
        requested_mode: req.requested_mode,
        effective_mode: IncrementalExecutionMode::FullGroup,
        reuse_key_sha256: reuse_key,
        environment_key_sha256: env_key,
        module_steps,
        reused_modules: BTreeSet::new(),
        reverified_modules,
        affected_theorems,
        fallback_events,
        regenerate_full_callsite_inventory: true,
        run_live_kernels: true,
        issue_independent_receipt: true,
        verdicts_cached: false,
    }
}

fn compile_fresh_step(
    spec: &SubmoduleSpec,
    artifact_key: Option<String>,
    reason: &str,
) -> PlannedModuleStep {
    PlannedModuleStep {
        module_name: spec.module_name.clone(),
        olean_rel_path: spec.olean_rel_path.clone(),
        action: ModuleAction::CompileFresh {
            artifact_key,
            reason: reason.to_string(),
        },
    }
}
