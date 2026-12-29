use super::{
    expected_kernels_for_mode, CallsiteObligationVerdict, CompileOptionsKey, DepEdgeKind, DepNode,
    DepNodeKind, DependencyGraph, EntryPropertyVerdict, EnvironmentKeyInput, EquivalenceSnapshot,
    EvidenceSourceSummary, IncrementalReuseKeyInput, SubmoduleSpec, VersionBindings,
    DEFAULT_BRANCH_PATH_SIGNATURE_VERSION, DEFAULT_MODULE_LAYOUT_VERSION,
    DEFAULT_TRANSLATION_JSON_SCHEMA_VERSION, INCREMENTAL_KEY_SCHEMA,
};
use crate::callsite::{CallKind, CallsiteInventory, LeanSubmoduleLayout};
use crate::cli::VerificationMode;
use crate::contract::ResolvedContract;
use crate::runtime::{sha256_bytes, RuntimeProfile};
use crate::verify::{InputDigests, VerifyReport};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::time::SystemTime;

pub struct GraphBuildInput<'a> {
    pub crate_name: &'a str,
    pub contract: &'a ResolvedContract,
    pub inputs: &'a InputDigests,
    pub inventory: Option<&'a CallsiteInventory>,
    pub layout: Option<&'a LeanSubmoduleLayout>,
    pub solution_sources: &'a [(String, String)],
    pub versions: VersionBindings,
}

/// Convert GateProof #2's callsite inventory, contract theorems/helpers, and Lean sub-module
/// layout into a typed `DependencyGraph` for bidirectional reverse-closure impact analysis.
/// Fails closed by marking `graph_complete = false` whenever mapping errors or unsupported calls
/// exist or when callsite inventory is absent.
pub fn build_dependency_graph_from_callsite(input: &GraphBuildInput<'_>) -> DependencyGraph {
    let mut graph = DependencyGraph::new(input.versions.clone());
    let group_id = input.crate_name.to_string();

    insert_runtime_and_model_nodes(&mut graph, input.inputs, input.contract);
    let mod_by_fn_and_thm =
        insert_submodule_nodes(&mut graph, input.layout, input.solution_sources, &group_id);
    insert_contract_theorem_nodes(&mut graph, input.contract, &mod_by_fn_and_thm.1, &group_id);

    let Some(inv) = input.inventory else {
        graph.graph_complete = false;
        graph
            .unknown_dependencies
            .push("callsite inventory unavailable".to_string());
        return graph;
    };

    mark_inventory_completeness(&mut graph, inv);
    insert_inventory_functions(&mut graph, inv, &mod_by_fn_and_thm.0, &group_id);
    insert_inventory_callsites(&mut graph, inv, &mod_by_fn_and_thm.0, &group_id);
    wire_theorem_dependency_edges(&mut graph, inv);
    graph
}

fn insert_runtime_and_model_nodes(
    graph: &mut DependencyGraph,
    inputs: &InputDigests,
    contract: &ResolvedContract,
) {
    let rt_id = format!("runtime:{}", inputs.runtime_profile);
    let rt_digest = sha256_bytes(
        format!(
            "{}|{:?}|{:?}|{:?}|{}|{:?}",
            inputs.runtime_profile,
            inputs.runtime_manifest_sha256,
            inputs.runtime_bundle_sha256,
            inputs.tool_lock_sha256,
            inputs.toolchain_digest_sha256,
            inputs.prelude_sha256
        )
        .as_bytes(),
    );
    graph.insert_node(DepNode {
        id: rt_id.clone(),
        kind: DepNodeKind::RuntimeDependency,
        content_sha256: rt_digest,
        module_name: None,
        group_id: None,
    });

    let model_digest = sha256_bytes(
        format!(
            "{:?}|{:?}|{:?}",
            inputs.model_lean_sha256, inputs.extracted_lean_sha256, inputs.translation_json_sha256
        )
        .as_bytes(),
    );
    graph.insert_node(DepNode {
        id: "Model".to_string(),
        kind: DepNodeKind::ModelArtifact,
        content_sha256: model_digest,
        module_name: Some("Model".to_string()),
        group_id: None,
    });
    graph.add_edge("Model", rt_id, DepEdgeKind::DependsOnRuntime);

    for helper in &contract.helpers {
        let helper_id = format!("helper:{}", helper.rel_path);
        graph.insert_node(DepNode {
            id: helper_id.clone(),
            kind: DepNodeKind::HelperLemma,
            content_sha256: helper.sha256.clone(),
            module_name: Some("Model".to_string()),
            group_id: None,
        });
        graph.add_edge("Model", helper_id, DepEdgeKind::UsesLemma);
    }
}

type ModuleOwnershipMaps = (BTreeMap<String, String>, BTreeMap<String, String>);

fn insert_submodule_nodes(
    graph: &mut DependencyGraph,
    layout: Option<&LeanSubmoduleLayout>,
    solution_sources: &[(String, String)],
    group_id: &str,
) -> ModuleOwnershipMaps {
    let source_by_rel: BTreeMap<&str, &str> = solution_sources
        .iter()
        .map(|(rel, text)| (rel.as_str(), text.as_str()))
        .collect();
    let mut fn_to_mod = BTreeMap::new();
    let mut thm_to_mod = BTreeMap::new();
    let Some(layout) = layout else {
        return (fn_to_mod, thm_to_mod);
    };

    for unit in &layout.modules {
        let src = source_by_rel
            .get(unit.source_rel_path.as_str())
            .copied()
            .unwrap_or("");
        graph.insert_node(DepNode {
            id: unit.module_name.clone(),
            kind: DepNodeKind::LeanModule,
            content_sha256: sha256_bytes(src.as_bytes()),
            module_name: Some(unit.module_name.clone()),
            group_id: Some(group_id.to_string()),
        });
        for func in &unit.functions {
            fn_to_mod.insert(func.clone(), unit.module_name.clone());
        }
        for thm in &unit.theorems {
            thm_to_mod.insert(thm.clone(), unit.module_name.clone());
        }
    }
    wire_submodule_import_edges(graph, layout);
    (fn_to_mod, thm_to_mod)
}

fn wire_submodule_import_edges(graph: &mut DependencyGraph, layout: &LeanSubmoduleLayout) {
    for unit in &layout.modules {
        for imp in &unit.imports {
            if imp == "Model" {
                graph.add_edge(&unit.module_name, "Model", DepEdgeKind::DependsOnModel);
            } else if graph.nodes.contains_key(imp) {
                graph.add_edge(&unit.module_name, imp, DepEdgeKind::ImportsModule);
            }
        }
    }
}

fn insert_contract_theorem_nodes(
    graph: &mut DependencyGraph,
    contract: &ResolvedContract,
    thm_to_mod: &BTreeMap<String, String>,
    group_id: &str,
) {
    for thm in &contract.theorems {
        let thm_id = format!("thm:{}", thm.name);
        let digest = sha256_bytes(
            format!("{}|{}|{:?}", thm.name, thm.statement, thm.open_namespaces).as_bytes(),
        );
        graph.insert_node(DepNode {
            id: thm_id,
            kind: DepNodeKind::ExplicitTheorem,
            content_sha256: digest,
            module_name: thm_to_mod.get(&thm.name).cloned(),
            group_id: Some(group_id.to_string()),
        });
    }
}

fn mark_inventory_completeness(graph: &mut DependencyGraph, inv: &CallsiteInventory) {
    for err in &inv.mapping_errors {
        graph.graph_complete = false;
        graph
            .unknown_dependencies
            .push(format!("mapping_loss:{}:{}", err.symbol, err.detail));
    }
    for unsup in &inv.unsupported_calls {
        graph.graph_complete = false;
        graph.unknown_dependencies.push(format!(
            "unsupported_call:{}->{}:{}",
            unsup.caller_def_path, unsup.callee_def_path, unsup.detail
        ));
    }
}

fn insert_inventory_functions(
    graph: &mut DependencyGraph,
    inv: &CallsiteInventory,
    fn_to_mod: &BTreeMap<String, String>,
    group_id: &str,
) {
    for f in &inv.functions {
        let fn_id = format!("fn:{}", f.rust_def_path);
        let digest = sha256_bytes(
            format!(
                "{}|{}|{}|{}|{}|{}|{}|{:?}",
                f.rust_def_path,
                f.lean_name,
                f.is_opaque,
                f.can_fail,
                f.can_diverge,
                f.is_rec,
                f.has_panic_path,
                f.param_names
            )
            .as_bytes(),
        );
        graph.insert_node(DepNode {
            id: fn_id,
            kind: DepNodeKind::RustFunction,
            content_sha256: digest,
            module_name: fn_to_mod.get(&f.rust_def_path).cloned(),
            group_id: Some(group_id.to_string()),
        });
    }
}

fn insert_inventory_callsites(
    graph: &mut DependencyGraph,
    inv: &CallsiteInventory,
    fn_to_mod: &BTreeMap<String, String>,
    group_id: &str,
) {
    for cs in &inv.callsites {
        if cs.call_kind != CallKind::ProjectLocal {
            continue;
        }
        let cs_key = cs
            .obligation_id
            .clone()
            .unwrap_or_else(|| cs.anchor.canonical_key());
        let cs_id = format!("cs:{cs_key}");
        let payload = serde_json::to_vec(cs).unwrap_or_default();
        let caller_id = format!("fn:{}", cs.anchor.caller_def_path);
        let callee_id = format!("fn:{}", cs.anchor.callee_def_path);
        graph.insert_node(DepNode {
            id: cs_id.clone(),
            kind: DepNodeKind::Callsite,
            content_sha256: sha256_bytes(&payload),
            module_name: fn_to_mod.get(&cs.anchor.caller_def_path).cloned(),
            group_id: Some(group_id.to_string()),
        });
        if graph.nodes.contains_key(&caller_id) {
            graph.add_edge(&caller_id, &cs_id, DepEdgeKind::Calls);
        }
        if graph.nodes.contains_key(&callee_id) {
            graph.add_edge(&cs_id, &callee_id, DepEdgeKind::Calls);
        }
    }
}

fn wire_theorem_dependency_edges(graph: &mut DependencyGraph, inv: &CallsiteInventory) {
    for (thm, funcs) in &inv.dependency_graph.theorem_functions {
        let thm_id = format!("thm:{thm}");
        if !graph.nodes.contains_key(&thm_id) {
            continue;
        }
        for func in funcs {
            let fn_id = format!("fn:{func}");
            if graph.nodes.contains_key(&fn_id) {
                graph.add_edge(&thm_id, &fn_id, DepEdgeKind::Obligates);
            }
        }
    }
    for (thm, deps) in &inv.dependency_graph.theorem_deps {
        let thm_id = format!("thm:{thm}");
        if !graph.nodes.contains_key(&thm_id) {
            continue;
        }
        for dep in deps {
            let dep_id = format!("thm:{dep}");
            if graph.nodes.contains_key(&dep_id) {
                graph.add_edge(&thm_id, &dep_id, DepEdgeKind::UsesLemma);
            }
        }
    }
}

/// Convert `LeanSubmoduleLayout` + rendered Lean sources into planner `SubmoduleSpec` items.
pub fn build_submodule_specs(
    layout: &LeanSubmoduleLayout,
    solution_sources: &[(String, String)],
) -> Vec<SubmoduleSpec> {
    let source_by_rel: BTreeMap<&str, &str> = solution_sources
        .iter()
        .map(|(rel, text)| (rel.as_str(), text.as_str()))
        .collect();
    layout
        .modules
        .iter()
        .map(|unit| {
            let src = source_by_rel
                .get(unit.source_rel_path.as_str())
                .copied()
                .unwrap_or("");
            SubmoduleSpec {
                module_name: unit.module_name.clone(),
                olean_rel_path: unit.olean_rel_path.clone(),
                source_sha256: sha256_bytes(src.as_bytes()),
                imports: unit.imports.clone(),
            }
        })
        .collect()
}

pub struct ReuseKeyBuildInput<'a> {
    pub mode: VerificationMode,
    pub runtime_profile: RuntimeProfile,
    pub contract: &'a ResolvedContract,
    pub inputs: &'a InputDigests,
    pub extract_cache_key: Option<&'a str>,
    pub model_cache_key: Option<&'a str>,
    pub model_lean_sha256: &'a str,
    pub allowed_axioms: &'a BTreeSet<String>,
}

/// Build the version-bound `IncrementalReuseKeyInput` aligned with G4 extract/model keys and
/// GateProof #2's `translation.json` digest + schema version + locked Aeneas version +
/// `branch_path_signature` algorithm version.
pub fn build_reuse_key_input(input: &ReuseKeyBuildInput<'_>) -> IncrementalReuseKeyInput {
    let versions = resolve_version_bindings(input.contract, input.inputs);
    let environment = EnvironmentKeyInput {
        schema: INCREMENTAL_KEY_SCHEMA.to_string(),
        versions: versions.clone(),
        tool_lock_sha256: input.inputs.tool_lock_sha256.clone(),
        toolchain_digest_sha256: input.inputs.toolchain_digest_sha256.clone(),
        runtime_profile: input.runtime_profile,
        runtime_manifest_sha256: input.inputs.runtime_manifest_sha256.clone(),
        runtime_bundle_sha256: input.inputs.runtime_bundle_sha256.clone(),
        mode: input.mode,
        kernels: expected_kernels_for_mode(input.mode),
        allowed_axioms: input.allowed_axioms.iter().cloned().collect(),
        compile_options: CompileOptionsKey {
            keep_trait_impls: input.contract.keep_trait_impls,
            extract_defs: input.contract.extract_defs.clone(),
            charon_args: input.contract.charon_args.clone(),
            aeneas_args: input.contract.aeneas_args.clone(),
            lean_flags: vec!["-R".to_string(), ".".to_string()],
            module_layout_version: versions.module_layout_version,
        },
    };
    let input_closure_sha256 = input
        .inputs
        .rust_sources_closure_sha256
        .clone()
        .unwrap_or_else(|| input.inputs.manifest_sha256.clone());
    let extract_cache_key = input
        .extract_cache_key
        .map(str::to_string)
        .unwrap_or_else(|| input_closure_sha256.clone());
    let model_cache_key = input
        .model_cache_key
        .map(str::to_string)
        .unwrap_or_else(|| input.model_lean_sha256.to_string());
    let translation_json_sha256 = input
        .inputs
        .translation_json_sha256
        .clone()
        .unwrap_or_default();

    IncrementalReuseKeyInput {
        schema: INCREMENTAL_KEY_SCHEMA.to_string(),
        environment,
        extract_cache_key,
        model_cache_key,
        input_closure_sha256,
        contract_sha256: input.contract.contract_sha256.clone(),
        baseline_contract_sha256: input.inputs.baseline_contract_sha256.clone(),
        semantic_model_sha256: input.model_lean_sha256.to_string(),
        translation_json_sha256,
    }
}

pub fn resolve_version_bindings(
    contract: &ResolvedContract,
    inputs: &InputDigests,
) -> VersionBindings {
    let locked_aeneas_version = inputs
        .aeneas_version
        .clone()
        .or_else(|| contract.runtime.pinned_aeneas_version.clone())
        .unwrap_or_default();
    let translation_json_schema_version = inputs
        .translation_json_schema_version
        .clone()
        .unwrap_or_else(|| DEFAULT_TRANSLATION_JSON_SCHEMA_VERSION.to_string());
    let branch_path_signature_version = inputs
        .branch_path_signature_version
        .clone()
        .unwrap_or_else(|| DEFAULT_BRANCH_PATH_SIGNATURE_VERSION.to_string());
    VersionBindings {
        plugin_version: env!("CARGO_PKG_VERSION").to_string(),
        translation_json_schema_version,
        locked_aeneas_version,
        branch_path_signature_version,
        module_layout_version: DEFAULT_MODULE_LAYOUT_VERSION.to_string(),
    }
}

/// Inputs for computing the stable group baseline snapshot key in `IncrementalArtifactStore`.
pub struct GroupSnapshotKeyInput<'a> {
    pub crate_name: &'a str,
    pub mode: VerificationMode,
    pub runtime_profile: RuntimeProfile,
    pub entries: &'a [String],
    pub baseline_contract_sha256: Option<&'a str>,
    pub contract_sha256: &'a str,
    pub versions: &'a VersionBindings,
}

/// Stable group snapshot key used to locate the previous verified baseline dependency graph in
/// `IncrementalArtifactStore`. Changes on crate name, mode, runtime profile, entry set,
/// baseline contract (falling back to contract SHA-256), or any version binding so baseline
/// migrations and version upgrades cleanly fall back and publish a fresh snapshot without
/// deadlocking against an immutable older directory.
pub fn compute_group_snapshot_key(input: &GroupSnapshotKeyInput<'_>) -> String {
    let mut sorted_entries = input.entries.to_vec();
    sorted_entries.sort();
    let effective_baseline = input
        .baseline_contract_sha256
        .filter(|s| !s.trim().is_empty())
        .unwrap_or(input.contract_sha256);
    let payload = format!(
        "gp-group-snapshot/v2|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
        input.crate_name,
        input.mode,
        input.runtime_profile,
        sorted_entries.join(","),
        effective_baseline,
        input.versions.plugin_version,
        input.versions.translation_json_schema_version,
        input.versions.locked_aeneas_version,
        input.versions.branch_path_signature_version,
        input.versions.module_layout_version,
    );
    sha256_bytes(payload.as_bytes())
}

/// Split combined `cargo hax into lean` extraction elapsed time into `charon_ms` and `aeneas_ms`
/// using the observed `.llbc` artifact modification time relative to `extract_started_sys`.
pub fn split_charon_aeneas_timings(
    extract_started_sys: SystemTime,
    extract_combined_ms: u64,
    llbc_path: Option<&Path>,
    extract_cache_hit: bool,
) -> (Option<u64>, Option<u64>) {
    if extract_cache_hit {
        return (Some(0), Some(0));
    }
    let Some(llbc_mtime) = llbc_path.and_then(|p| fs::metadata(p).ok()?.modified().ok()) else {
        return (None, None);
    };
    let charon_raw = llbc_mtime
        .duration_since(extract_started_sys)
        .map(|d| d.as_millis() as u64)
        .unwrap_or(0);
    let charon_ms = charon_raw.min(extract_combined_ms);
    let aeneas_ms = extract_combined_ms.saturating_sub(charon_ms);
    (Some(charon_ms), Some(aeneas_ms))
}

/// Extract a canonical `EquivalenceSnapshot` from a real production `VerifyReport` for strict
/// forced-full vs incremental equivalence comparison.
pub fn equivalence_snapshot_from_verify_report(
    case_id: &str,
    report: &VerifyReport,
    baseline_receipt_sha256: Option<String>,
) -> EquivalenceSnapshot {
    let entry_properties = extract_entry_properties(report);
    let callsite_obligations = extract_callsite_obligations(report);
    let pass_and_reject_reasons = extract_normalized_reasons(report);
    let pending_obligations: BTreeSet<String> = report
        .pending_obligations
        .iter()
        .map(|p| format!("{}:{}:{}", p.source, p.function, p.reason))
        .collect();
    let evidence = extract_evidence_summary(report, baseline_receipt_sha256);

    EquivalenceSnapshot {
        case_id: case_id.to_string(),
        passed: report.passed,
        entry_properties,
        callsite_obligations,
        pass_and_reject_reasons,
        pending_obligations,
        evidence,
    }
}

fn extract_entry_properties(report: &VerifyReport) -> BTreeMap<String, EntryPropertyVerdict> {
    let diag_status: BTreeMap<&str, String> = report
        .group_diagnostics
        .as_ref()
        .map(|gd| {
            gd.theorem_diagnostics
                .iter()
                .map(|t| (t.theorem.as_str(), format!("{:?}", t.attribution)))
                .collect()
        })
        .unwrap_or_default();

    report
        .theorems
        .iter()
        .map(|t| {
            let status = diag_status
                .get(t.theorem.as_str())
                .cloned()
                .unwrap_or_else(|| {
                    if t.verified {
                        "Verified".to_string()
                    } else {
                        "Failed".to_string()
                    }
                });
            (
                t.theorem.clone(),
                EntryPropertyVerdict {
                    theorem: t.theorem.clone(),
                    verified: t.verified,
                    status,
                    axioms: t.axioms.iter().cloned().collect(),
                    forbidden_axioms: t.forbidden_axioms.iter().cloned().collect(),
                },
            )
        })
        .collect()
}

fn extract_callsite_obligations(
    report: &VerifyReport,
) -> BTreeMap<String, CallsiteObligationVerdict> {
    let Some(eval) = report.callsite_evaluation.as_ref() else {
        return BTreeMap::new();
    };
    eval.obligations
        .iter()
        .map(|ob| {
            let status = if ob.passed { "passed" } else { "failed" }.to_string();
            let reason = if ob.passed {
                None
            } else {
                Some(ob.violations.join("; "))
            };
            (
                ob.obligation_id.clone(),
                CallsiteObligationVerdict {
                    obligation_id: ob.obligation_id.clone(),
                    caller_def_path: ob.anchor.caller_def_path.clone(),
                    callee_def_path: ob.anchor.callee_def_path.clone(),
                    branch_path_signature: ob.anchor.branch_path_signature.clone(),
                    ordinal_in_branch: ob.anchor.ordinal_in_branch,
                    arg_role_passed: ob.arg_roles_ok,
                    precondition_passed: ob.matched_in_candidate && ob.theorem_verified,
                    status,
                    reason,
                },
            )
        })
        .collect()
}

fn extract_normalized_reasons(report: &VerifyReport) -> BTreeSet<String> {
    let mut reasons = BTreeSet::new();
    for d in &report.structured_diagnostics {
        reasons.insert(format!("{:?}:{:?}", d.stage, d.category));
    }
    if let Some(eval) = report.callsite_evaluation.as_ref() {
        for v in &eval.violations {
            reasons.insert(format!(
                "callsite:{:?}:{}",
                v.kind,
                v.obligation_id.as_deref().unwrap_or(&v.caller)
            ));
        }
    }
    if reasons.is_empty() && report.passed {
        reasons.insert("passed".to_string());
    }
    reasons
}

fn extract_evidence_summary(
    report: &VerifyReport,
    baseline_receipt_sha256: Option<String>,
) -> EvidenceSourceSummary {
    let cmp = report.comparator.as_ref();
    let inc = report.incremental.as_ref();
    let candidate_receipt_sha256 = inc
        .and_then(|i| i.receipt.as_ref().map(|r| r.receipt_sha256.clone()))
        .or_else(|| {
            report
                .receipt
                .as_ref()
                .map(|r| r.report_digest_sha256.clone())
        })
        .unwrap_or_default();
    let full_callsite_inventory_regenerated = inc
        .map(|i| i.full_callsite_inventory_regenerated)
        .unwrap_or_else(|| report.callsite_inventory.is_some());
    let verdicts_cached = report.cache.verdicts_cached || inc.is_some_and(|i| i.verdicts_cached);

    EvidenceSourceSummary {
        model_lean_sha256: report.inputs.model_lean_sha256.clone().unwrap_or_default(),
        translation_json_sha256: report
            .inputs
            .translation_json_sha256
            .clone()
            .unwrap_or_default(),
        callsite_inventory_sha256: report
            .inputs
            .callsite_inventory_sha256
            .clone()
            .unwrap_or_default(),
        lean_kernel_ran: cmp.is_some_and(|c| c.lean_kernel_ran),
        lean_kernel_accepted: cmp.is_some_and(|c| c.lean_kernel_accepted),
        nanoda_kernel_ran: cmp.is_some_and(|c| c.nanoda_kernel_ran),
        nanoda_kernel_accepted: cmp.and_then(|c| c.nanoda_kernel_accepted),
        verdicts_cached,
        full_callsite_inventory_regenerated,
        candidate_receipt_sha256,
        baseline_receipt_sha256,
    }
}
