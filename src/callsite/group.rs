use super::inventory::{
    CallsiteAnchor, CallsiteDependencyGraph, CallsiteInventory, CallsiteRecord,
};
use super::llbc_walk::{ArgOrigin, CallKind};
use super::modules::SpecModuleDecl;
use super::roles::{CallsiteObligationSpec, CallsitePolicyConfig};
use super::VERIFICATION_RECEIPT_SCHEMA;
use crate::cli::VerificationMode;
use crate::runtime::{sha256_bytes, RuntimeProfile};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallsiteInventoryDiff {
    pub added_callsites: Vec<CallsiteAnchor>,
    pub removed_callsites: Vec<CallsiteAnchor>,
    pub changed_arg_origins: Vec<(CallsiteAnchor, Vec<ArgOrigin>, Vec<ArgOrigin>)>,
    pub added_functions: Vec<String>,
    pub removed_functions: Vec<String>,
}

impl CallsiteInventoryDiff {
    pub fn has_changes(&self) -> bool {
        !self.added_callsites.is_empty()
            || !self.removed_callsites.is_empty()
            || !self.changed_arg_origins.is_empty()
            || !self.added_functions.is_empty()
            || !self.removed_functions.is_empty()
    }
}

/// Diff baseline vs candidate callsite inventories to catch added unregistered calls,
/// deleted edges, renames, moves, inline bypasses, and argument-origin changes.
pub fn diff_callsite_inventories(
    baseline: &CallsiteInventory,
    candidate: &CallsiteInventory,
) -> CallsiteInventoryDiff {
    let base_fns: BTreeSet<&str> = baseline
        .functions
        .iter()
        .map(|f| f.rust_def_path.as_str())
        .collect();
    let cand_fns: BTreeSet<&str> = candidate
        .functions
        .iter()
        .map(|f| f.rust_def_path.as_str())
        .collect();
    let added_functions = cand_fns
        .difference(&base_fns)
        .map(|s| (*s).to_string())
        .collect();
    let removed_functions = base_fns
        .difference(&cand_fns)
        .map(|s| (*s).to_string())
        .collect();

    let base_map = project_callsite_map(baseline);
    let cand_map = project_callsite_map(candidate);
    let mut added_callsites = Vec::new();
    let mut removed_callsites = Vec::new();
    let mut changed_arg_origins = Vec::new();

    for (anchor, cand_rec) in &cand_map {
        match base_map.get(anchor) {
            None => added_callsites.push(anchor.clone()),
            Some(base_rec) if base_rec.arg_origins != cand_rec.arg_origins => {
                changed_arg_origins.push((
                    anchor.clone(),
                    base_rec.arg_origins.clone(),
                    cand_rec.arg_origins.clone(),
                ));
            }
            Some(_) => {}
        }
    }
    for anchor in base_map.keys() {
        if !cand_map.contains_key(anchor) {
            removed_callsites.push(anchor.clone());
        }
    }

    CallsiteInventoryDiff {
        added_callsites,
        removed_callsites,
        changed_arg_origins,
        added_functions,
        removed_functions,
    }
}

fn project_callsite_map(inv: &CallsiteInventory) -> BTreeMap<CallsiteAnchor, &CallsiteRecord> {
    inv.callsites
        .iter()
        .filter(|c| c.call_kind == CallKind::ProjectLocal)
        .map(|c| (c.anchor.clone(), c))
        .collect()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ReverificationScope {
    AffectedContractGroup,
    FullSelectionFallback,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReverificationDecision {
    pub scope: ReverificationScope,
    pub reason: String,
    pub selected_entries: Vec<String>,
    pub selected_functions: Vec<String>,
    pub selected_theorems: Vec<String>,
}

pub struct GroupReverificationInput<'a> {
    pub baseline_graph: &'a CallsiteDependencyGraph,
    pub candidate_graph: &'a CallsiteDependencyGraph,
    pub changed_functions: &'a BTreeSet<String>,
    pub model_or_spec_or_tool_changed: bool,
    pub scope_unclear: bool,
}

/// Safe whole-group re-verification selector:
/// - Re-verifies the entire affected contract group whenever any caller, leaf, declaration,
///   model, or dependency changes (covering all upstream layers reaching changed leaves across
///   `baseline_graph ∪ candidate_graph`).
/// - Falls back to full selection whenever model/spec/tool changed or change scope is unclear.
pub fn plan_group_reverification(input: &GroupReverificationInput<'_>) -> ReverificationDecision {
    let union_callees = merge_graph_edges(
        &input.baseline_graph.function_callees,
        &input.candidate_graph.function_callees,
    );
    let union_callers = merge_graph_edges(
        &input.baseline_graph.function_callers,
        &input.candidate_graph.function_callers,
    );
    let all_entries = merge_entries(
        &input.baseline_graph.entries,
        &input.candidate_graph.entries,
    );

    if input.model_or_spec_or_tool_changed
        || input.scope_unclear
        || input.changed_functions.is_empty()
    {
        return build_full_selection_decision(
            input,
            &all_entries,
            &union_callees,
            select_fallback_reason(input),
        );
    }

    let upstream = reverse_closure(input.changed_functions, &union_callers);
    let affected_entries: Vec<String> = all_entries
        .iter()
        .filter(|e| upstream.contains(*e))
        .cloned()
        .collect();
    if affected_entries.is_empty() {
        return build_full_selection_decision(
            input,
            &all_entries,
            &union_callees,
            "changed function(s) did not map to a known entry; falling back to full selection",
        );
    }

    let mut group_funcs = forward_closure(&affected_entries, &union_callees);
    group_funcs.extend(upstream);
    let selected_theorems = collect_theorems_for_functions(
        &group_funcs,
        &input.baseline_graph.theorem_functions,
        &input.candidate_graph.theorem_functions,
    );

    ReverificationDecision {
        scope: ReverificationScope::AffectedContractGroup,
        reason: format!(
            "re-verifying whole affected contract group for {} changed function(s) across {} entry(ies)",
            input.changed_functions.len(),
            affected_entries.len()
        ),
        selected_entries: affected_entries,
        selected_functions: group_funcs.into_iter().collect(),
        selected_theorems,
    }
}

fn select_fallback_reason(input: &GroupReverificationInput<'_>) -> &'static str {
    if input.model_or_spec_or_tool_changed {
        "model, specification, runtime, or tool changed; falling back to full selection"
    } else if input.scope_unclear {
        "change scope unclear; falling back to full selection"
    } else {
        "empty changed function set; falling back to full selection"
    }
}

fn build_full_selection_decision(
    input: &GroupReverificationInput<'_>,
    all_entries: &[String],
    union_callees: &BTreeMap<String, BTreeSet<String>>,
    reason: &str,
) -> ReverificationDecision {
    let mut all_funcs: BTreeSet<String> = union_callees.keys().cloned().collect();
    for targets in union_callees.values() {
        all_funcs.extend(targets.iter().cloned());
    }
    let selected_theorems = collect_theorems_for_functions(
        &all_funcs,
        &input.baseline_graph.theorem_functions,
        &input.candidate_graph.theorem_functions,
    );
    ReverificationDecision {
        scope: ReverificationScope::FullSelectionFallback,
        reason: reason.to_string(),
        selected_entries: all_entries.to_vec(),
        selected_functions: all_funcs.into_iter().collect(),
        selected_theorems,
    }
}

fn merge_graph_edges(
    a: &BTreeMap<String, BTreeSet<String>>,
    b: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut merged = a.clone();
    for (k, vs) in b {
        merged
            .entry(k.clone())
            .or_default()
            .extend(vs.iter().cloned());
    }
    merged
}

fn merge_entries(a: &[String], b: &[String]) -> Vec<String> {
    let mut set = BTreeSet::new();
    set.extend(a.iter().cloned());
    set.extend(b.iter().cloned());
    set.into_iter().collect()
}

fn reverse_closure(
    seeds: &BTreeSet<String>,
    callers: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeSet<String> {
    let mut visited = BTreeSet::new();
    let mut queue: VecDeque<String> = seeds.iter().cloned().collect();
    while let Some(cur) = queue.pop_front() {
        if !visited.insert(cur.clone()) {
            continue;
        }
        if let Some(parents) = callers.get(&cur) {
            for p in parents {
                if !visited.contains(p) {
                    queue.push_back(p.clone());
                }
            }
        }
    }
    visited
}

fn forward_closure(
    seeds: &[String],
    callees: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeSet<String> {
    let mut visited = BTreeSet::new();
    let mut queue: VecDeque<String> = seeds.iter().cloned().collect();
    while let Some(cur) = queue.pop_front() {
        if !visited.insert(cur.clone()) {
            continue;
        }
        if let Some(children) = callees.get(&cur) {
            for c in children {
                if !visited.contains(c) {
                    queue.push_back(c.clone());
                }
            }
        }
    }
    visited
}

fn collect_theorems_for_functions(
    funcs: &BTreeSet<String>,
    base_thm_fns: &BTreeMap<String, BTreeSet<String>>,
    cand_thm_fns: &BTreeMap<String, BTreeSet<String>>,
) -> Vec<String> {
    let mut thms = BTreeSet::new();
    for (thm, mapped) in base_thm_fns.iter().chain(cand_thm_fns.iter()) {
        if mapped.iter().any(|f| funcs.contains(f)) {
            thms.insert(thm.clone());
        }
    }
    thms.into_iter().collect()
}

/// Enforce monotonic host-pinned baseline anti-downgrade rules for callsite policy,
/// registered callsite obligations, argument roles, predicates, and spec_modules.
/// Candidate contracts CANNOT auto-approve new callsite obligations or weaken existing ones.
pub fn check_callsite_policy_against_baseline(
    base_policy: &CallsitePolicyConfig,
    cand_policy: &CallsitePolicyConfig,
    base_callsites: &[CallsiteObligationSpec],
    cand_callsites: &[CallsiteObligationSpec],
    base_modules: &[SpecModuleDecl],
    cand_modules: &[SpecModuleDecl],
    violations: &mut Vec<String>,
) {
    if base_policy.enabled && !cand_policy.enabled {
        violations
            .push("callsite_policy.enabled disabled relative to trusted baseline".to_string());
    }
    if base_policy.submodule_layout && !cand_policy.submodule_layout {
        violations.push(
            "callsite_policy.submodule_layout disabled relative to trusted baseline".to_string(),
        );
    }
    check_policy_lists(base_policy, cand_policy, violations);
    check_callsite_specs_against_baseline(base_callsites, cand_callsites, violations);
    check_spec_modules_against_baseline(base_modules, cand_modules, violations);
}

fn check_policy_lists(
    base: &CallsitePolicyConfig,
    cand: &CallsitePolicyConfig,
    violations: &mut Vec<String>,
) {
    for entry in &base.entries {
        if !cand.entries.contains(entry) {
            violations.push(format!("callsite_policy dropped baseline entry `{entry}`"));
        }
    }
    for prim in &cand.allowlisted_primitives {
        if !base.allowlisted_primitives.contains(prim) {
            violations.push(format!(
                "candidate added unapproved callsite allowlisted_primitive `{prim}` not in trusted baseline"
            ));
        }
    }
}

fn check_callsite_specs_against_baseline(
    base_callsites: &[CallsiteObligationSpec],
    cand_callsites: &[CallsiteObligationSpec],
    violations: &mut Vec<String>,
) {
    let base_map: BTreeMap<&str, &CallsiteObligationSpec> = base_callsites
        .iter()
        .map(|s| (s.obligation_id.as_str(), s))
        .collect();
    let cand_map: BTreeMap<&str, &CallsiteObligationSpec> = cand_callsites
        .iter()
        .map(|s| (s.obligation_id.as_str(), s))
        .collect();

    for (id, base_spec) in &base_map {
        match cand_map.get(id) {
            None => violations.push(format!(
                "baseline callsite obligation `{id}` removed from candidate contract"
            )),
            Some(cand_spec) if *cand_spec != *base_spec => violations.push(format!(
                "baseline callsite obligation `{id}` (anchor, arg_roles, pre/post/result_spec, or panic policy) modified in candidate contract"
            )),
            Some(_) => {}
        }
    }
    for id in cand_map.keys() {
        if !base_map.contains_key(id) && !base_callsites.is_empty() {
            violations.push(format!(
                "candidate introduced unapproved callsite obligation `{id}` not pinned in trusted baseline"
            ));
        }
    }
}

fn check_spec_modules_against_baseline(
    base_modules: &[SpecModuleDecl],
    cand_modules: &[SpecModuleDecl],
    violations: &mut Vec<String>,
) {
    let cand_map: BTreeMap<&str, &SpecModuleDecl> =
        cand_modules.iter().map(|m| (m.name.as_str(), m)).collect();
    for bm in base_modules {
        match cand_map.get(bm.name.as_str()) {
            None => violations.push(format!(
                "baseline spec_module `{}` removed from candidate contract",
                bm.name
            )),
            Some(cm) if *cm != bm => violations.push(format!(
                "baseline spec_module `{}` modified in candidate contract",
                bm.name
            )),
            Some(_) => {}
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerificationReceipt {
    pub schema: String,
    pub mode: VerificationMode,
    pub runtime_profile: RuntimeProfile,
    pub passed: bool,
    pub candidate_sources_sha256: Option<String>,
    pub candidate_contract_sha256: Option<String>,
    pub baseline_contract_sha256: Option<String>,
    pub model_lean_sha256: Option<String>,
    pub translation_json_sha256: Option<String>,
    pub translation_json_schema_version: Option<String>,
    pub aeneas_version: Option<String>,
    pub branch_path_signature_version: Option<String>,
    pub callsite_inventory_sha256: Option<String>,
    pub toolchain_digest_sha256: String,
    pub runtime_bundle_sha256: Option<String>,
    pub report_digest_sha256: String,
}

pub struct ReceiptExpectation<'a> {
    pub mode: VerificationMode,
    pub runtime_profile: RuntimeProfile,
    pub candidate_sources_sha256: Option<&'a str>,
    pub candidate_contract_sha256: Option<&'a str>,
    pub baseline_contract_sha256: Option<&'a str>,
    pub model_lean_sha256: Option<&'a str>,
    pub translation_json_sha256: Option<&'a str>,
    pub callsite_inventory_sha256: Option<&'a str>,
    pub toolchain_digest_sha256: &'a str,
    pub runtime_bundle_sha256: Option<&'a str>,
}

pub fn compute_report_digest(receipt_without_report: &VerificationReceipt) -> String {
    let mut clone = receipt_without_report.clone();
    clone.report_digest_sha256.clear();
    let bytes = serde_json::to_vec(&clone).unwrap_or_default();
    sha256_bytes(&bytes)
}

/// Strictly verify a host verification receipt against current candidate, baseline, model,
/// callsite inventory, translation.json, tool/runtime digests, and runtime profile.
/// Rejects stale receipts, cross-model reuse (`minimal_prelude` <-> `aeneas_core`), and
/// tampered report digests fail-closed.
pub fn verify_receipt_binding(
    receipt: &VerificationReceipt,
    expected: &ReceiptExpectation<'_>,
) -> Result<(), Vec<String>> {
    let mut errs = Vec::new();
    if receipt.schema != VERIFICATION_RECEIPT_SCHEMA {
        errs.push(format!("unsupported receipt schema `{}`", receipt.schema));
    }
    if !receipt.passed {
        errs.push("receipt did not pass verification".to_string());
    }
    if receipt.mode < expected.mode {
        errs.push(format!(
            "receipt mode `{}` cannot satisfy required mode `{}`",
            receipt.mode, expected.mode
        ));
    }
    if receipt.runtime_profile != expected.runtime_profile {
        errs.push(format!(
            "cross-model receipt reuse forbidden: receipt profile `{}` != expected `{}`",
            receipt.runtime_profile, expected.runtime_profile
        ));
    }
    check_opt_digest(
        "candidate_sources_sha256",
        receipt.candidate_sources_sha256.as_deref(),
        expected.candidate_sources_sha256,
        &mut errs,
    );
    check_opt_digest(
        "candidate_contract_sha256",
        receipt.candidate_contract_sha256.as_deref(),
        expected.candidate_contract_sha256,
        &mut errs,
    );
    check_opt_digest(
        "baseline_contract_sha256",
        receipt.baseline_contract_sha256.as_deref(),
        expected.baseline_contract_sha256,
        &mut errs,
    );
    check_opt_digest(
        "model_lean_sha256",
        receipt.model_lean_sha256.as_deref(),
        expected.model_lean_sha256,
        &mut errs,
    );
    check_opt_digest(
        "translation_json_sha256",
        receipt.translation_json_sha256.as_deref(),
        expected.translation_json_sha256,
        &mut errs,
    );
    check_opt_digest(
        "callsite_inventory_sha256",
        receipt.callsite_inventory_sha256.as_deref(),
        expected.callsite_inventory_sha256,
        &mut errs,
    );
    check_opt_digest(
        "runtime_bundle_sha256",
        receipt.runtime_bundle_sha256.as_deref(),
        expected.runtime_bundle_sha256,
        &mut errs,
    );
    if receipt.toolchain_digest_sha256 != expected.toolchain_digest_sha256 {
        errs.push("stale receipt: toolchain_digest_sha256 mismatch".to_string());
    }
    let recomputed = compute_report_digest(receipt);
    if receipt.report_digest_sha256 != recomputed {
        errs.push("tampered receipt: report_digest_sha256 mismatch".to_string());
    }
    if errs.is_empty() {
        Ok(())
    } else {
        Err(errs)
    }
}

fn check_opt_digest(
    label: &str,
    actual: Option<&str>,
    expected: Option<&str>,
    errs: &mut Vec<String>,
) {
    if expected.is_some() && actual != expected {
        errs.push(format!(
            "stale receipt: `{label}` mismatch (receipt `{}` != expected `{}`)",
            actual.unwrap_or("<none>"),
            expected.unwrap_or("<none>")
        ));
    }
}
