use super::{
    compute_bidirectional_impact, DependencyGraph, FallbackEvent, FallbackReason, ImpactAnalysis,
    IncrementalArtifactStore, IncrementalExecutionMode, IncrementalReuseKeyInput,
    ModuleArtifactKeyInput, ModuleStoreLookup, INCREMENTAL_MODULE_CACHE_SCHEMA,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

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
        .filter(|n| n.kind == super::DepNodeKind::ExplicitTheorem)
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
