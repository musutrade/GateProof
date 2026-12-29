use super::{evaluate_incremental_benefit, BenefitDecision, BenefitGateConfig, PairedTimingTrial};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EntryPropertyVerdict {
    pub theorem: String,
    pub verified: bool,
    pub status: String,
    pub axioms: BTreeSet<String>,
    pub forbidden_axioms: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallsiteObligationVerdict {
    pub obligation_id: String,
    pub caller_def_path: String,
    pub callee_def_path: String,
    pub branch_path_signature: String,
    pub ordinal_in_branch: usize,
    pub arg_role_passed: bool,
    pub precondition_passed: bool,
    pub status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EvidenceSourceSummary {
    pub model_lean_sha256: String,
    pub translation_json_sha256: String,
    pub callsite_inventory_sha256: String,
    pub lean_kernel_ran: bool,
    pub lean_kernel_accepted: bool,
    pub nanoda_kernel_ran: bool,
    pub nanoda_kernel_accepted: Option<bool>,
    pub verdicts_cached: bool,
    pub full_callsite_inventory_regenerated: bool,
    pub candidate_receipt_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub baseline_receipt_sha256: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EquivalenceSnapshot {
    pub case_id: String,
    pub passed: bool,
    pub entry_properties: BTreeMap<String, EntryPropertyVerdict>,
    pub callsite_obligations: BTreeMap<String, CallsiteObligationVerdict>,
    pub pass_and_reject_reasons: BTreeSet<String>,
    pub pending_obligations: BTreeSet<String>,
    pub evidence: EvidenceSourceSummary,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EquivalenceMismatch {
    pub dimension: String,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EquivalenceVerdict {
    pub case_id: String,
    pub equivalent: bool,
    pub mismatches: Vec<EquivalenceMismatch>,
}

/// Strictly compare an incremental run against a forced-full reference run across all six
/// required dimensions: overall verdict, entry properties, per-callsite obligation set,
/// pass/rejection reasons, pending obligations, and evidence sources (including non-cached
/// verdicts, live kernel execution, regenerated inventory, and independent candidate receipt).
pub fn compare_full_vs_incremental(
    full: &EquivalenceSnapshot,
    incremental: &EquivalenceSnapshot,
) -> EquivalenceVerdict {
    let mut mismatches = Vec::new();
    if full.passed != incremental.passed {
        push_mismatch(
            &mut mismatches,
            "passed",
            format!(
                "overall verdict diverged (full={}, incremental={})",
                full.passed, incremental.passed
            ),
        );
    }
    compare_entry_properties(
        &full.entry_properties,
        &incremental.entry_properties,
        &mut mismatches,
    );
    compare_callsite_obligations(
        &full.callsite_obligations,
        &incremental.callsite_obligations,
        &mut mismatches,
    );
    compare_string_sets(
        "pass_and_reject_reasons",
        &full.pass_and_reject_reasons,
        &incremental.pass_and_reject_reasons,
        &mut mismatches,
    );
    compare_string_sets(
        "pending_obligations",
        &full.pending_obligations,
        &incremental.pending_obligations,
        &mut mismatches,
    );
    compare_evidence_sources(&full.evidence, &incremental.evidence, &mut mismatches);

    EquivalenceVerdict {
        case_id: full.case_id.clone(),
        equivalent: mismatches.is_empty(),
        mismatches,
    }
}

fn compare_entry_properties(
    full: &BTreeMap<String, EntryPropertyVerdict>,
    inc: &BTreeMap<String, EntryPropertyVerdict>,
    mismatches: &mut Vec<EquivalenceMismatch>,
) {
    compare_keyed_map("entry_properties", "theorem", full, inc, mismatches);
}

fn compare_callsite_obligations(
    full: &BTreeMap<String, CallsiteObligationVerdict>,
    inc: &BTreeMap<String, CallsiteObligationVerdict>,
    mismatches: &mut Vec<EquivalenceMismatch>,
) {
    compare_keyed_map("callsite_obligations", "obligation", full, inc, mismatches);
}

fn compare_keyed_map<V: PartialEq + std::fmt::Debug>(
    dimension: &str,
    item_label: &str,
    full: &BTreeMap<String, V>,
    inc: &BTreeMap<String, V>,
    mismatches: &mut Vec<EquivalenceMismatch>,
) {
    let keys: BTreeSet<&String> = full.keys().chain(inc.keys()).collect();
    for key in keys {
        compare_keyed_entry(
            dimension,
            item_label,
            key,
            full.get(key),
            inc.get(key),
            mismatches,
        );
    }
}

fn compare_keyed_entry<V: PartialEq + std::fmt::Debug>(
    dimension: &str,
    item_label: &str,
    key: &str,
    full_val: Option<&V>,
    inc_val: Option<&V>,
    mismatches: &mut Vec<EquivalenceMismatch>,
) {
    match (full_val, inc_val) {
        (Some(a), Some(b)) if a == b => {}
        (Some(a), Some(b)) => push_mismatch(
            mismatches,
            dimension,
            format!("{item_label} `{key}` diverged (full={a:?}, incremental={b:?})"),
        ),
        (Some(_), None) => push_mismatch(
            mismatches,
            dimension,
            format!("{item_label} `{key}` missing from incremental result"),
        ),
        (None, Some(_)) => push_mismatch(
            mismatches,
            dimension,
            format!("unexpected {item_label} `{key}` in incremental result"),
        ),
        (None, None) => {}
    }
}

fn compare_string_sets(
    dimension: &str,
    full: &BTreeSet<String>,
    inc: &BTreeSet<String>,
    mismatches: &mut Vec<EquivalenceMismatch>,
) {
    if full != inc {
        push_mismatch(
            mismatches,
            dimension,
            format!("set mismatch (full={full:?}, incremental={inc:?})"),
        );
    }
}

fn compare_evidence_sources(
    full: &EvidenceSourceSummary,
    inc: &EvidenceSourceSummary,
    mismatches: &mut Vec<EquivalenceMismatch>,
) {
    if full.model_lean_sha256 != inc.model_lean_sha256 {
        push_mismatch(
            mismatches,
            "evidence_sources",
            format!(
                "model_lean_sha256 mismatch (full={}, incremental={})",
                full.model_lean_sha256, inc.model_lean_sha256
            ),
        );
    }
    if full.translation_json_sha256 != inc.translation_json_sha256 {
        push_mismatch(
            mismatches,
            "evidence_sources",
            "translation_json_sha256 mismatch between full and incremental",
        );
    }
    if full.callsite_inventory_sha256 != inc.callsite_inventory_sha256 {
        push_mismatch(
            mismatches,
            "evidence_sources",
            "callsite_inventory_sha256 mismatch between full and incremental",
        );
    }
    check_kernel_evidence_parity(full, inc, mismatches);
    check_incremental_evidence_invariants(inc, mismatches);
}

fn check_kernel_evidence_parity(
    full: &EvidenceSourceSummary,
    inc: &EvidenceSourceSummary,
    mismatches: &mut Vec<EquivalenceMismatch>,
) {
    let parity_ok = full.lean_kernel_ran == inc.lean_kernel_ran
        && full.lean_kernel_accepted == inc.lean_kernel_accepted
        && full.nanoda_kernel_ran == inc.nanoda_kernel_ran
        && full.nanoda_kernel_accepted == inc.nanoda_kernel_accepted;
    if !parity_ok {
        push_mismatch(
            mismatches,
            "evidence_sources",
            format!(
                "kernel execution parity diverged (full=lean:{}/{},nanoda:{}/{:?}; inc=lean:{}/{},nanoda:{}/{:?})",
                full.lean_kernel_ran,
                full.lean_kernel_accepted,
                full.nanoda_kernel_ran,
                full.nanoda_kernel_accepted,
                inc.lean_kernel_ran,
                inc.lean_kernel_accepted,
                inc.nanoda_kernel_ran,
                inc.nanoda_kernel_accepted,
            ),
        );
    }
}

fn check_incremental_evidence_invariants(
    inc: &EvidenceSourceSummary,
    mismatches: &mut Vec<EquivalenceMismatch>,
) {
    if inc.verdicts_cached {
        push_mismatch(
            mismatches,
            "evidence_sources",
            "incremental run illegally set verdicts_cached = true",
        );
    }
    if !inc.full_callsite_inventory_regenerated {
        push_mismatch(
            mismatches,
            "evidence_sources",
            "incremental run did not regenerate full callsite inventory",
        );
    }
    if inc.candidate_receipt_sha256.trim().is_empty() {
        push_mismatch(
            mismatches,
            "evidence_sources",
            "incremental run missing independent candidate_receipt_sha256",
        );
    }
    if inc
        .baseline_receipt_sha256
        .as_deref()
        .is_some_and(|b| !b.is_empty() && b == inc.candidate_receipt_sha256)
    {
        push_mismatch(
            mismatches,
            "evidence_sources",
            "incremental run reused baseline candidate receipt instead of minting an independent receipt",
        );
    }
}

fn push_mismatch(
    mismatches: &mut Vec<EquivalenceMismatch>,
    dimension: &str,
    detail: impl Into<String>,
) {
    mismatches.push(EquivalenceMismatch {
        dimension: dimension.to_string(),
        detail: detail.into(),
    });
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EquivalenceMatrixRow {
    pub case_id: String,
    pub is_negative_case: bool,
    pub verdict: EquivalenceVerdict,
    pub full_ms: u64,
    pub incremental_ms: u64,
    pub hit_rate_bps: u32,
    pub peak_rss_kib: Option<u64>,
    pub fallback_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EquivalenceMatrixSummary {
    pub total_cases: usize,
    pub equivalent_cases: usize,
    pub mismatch_cases: usize,
    pub all_equivalent: bool,
    pub avg_hit_rate_bps: u32,
    pub max_peak_rss_kib: Option<u64>,
    pub total_fallbacks: usize,
    pub benefit_decision: BenefitDecision,
}

pub fn summarize_equivalence_matrix(
    rows: &[EquivalenceMatrixRow],
    benefit_cfg: &BenefitGateConfig,
) -> EquivalenceMatrixSummary {
    let total_cases = rows.len();
    let equivalent_cases = rows.iter().filter(|r| r.verdict.equivalent).count();
    let mismatch_cases = total_cases - equivalent_cases;
    let all_equivalent = total_cases > 0 && mismatch_cases == 0;
    let avg_hit_rate_bps = if total_cases == 0 {
        0
    } else {
        let sum: u64 = rows.iter().map(|r| u64::from(r.hit_rate_bps)).sum();
        (sum / (total_cases as u64)) as u32
    };
    let max_peak_rss_kib = rows.iter().filter_map(|r| r.peak_rss_kib).max();
    let total_fallbacks: usize = rows.iter().map(|r| r.fallback_count).sum();

    let trials: Vec<PairedTimingTrial> = rows
        .iter()
        .filter(|r| !r.is_negative_case)
        .map(|r| PairedTimingTrial {
            case_id: r.case_id.clone(),
            full_ms: r.full_ms,
            incremental_ms: r.incremental_ms,
            hit_rate_bps: r.hit_rate_bps,
            fallback_count: r.fallback_count,
        })
        .collect();
    let benefit_decision = evaluate_incremental_benefit(all_equivalent, &trials, benefit_cfg);

    EquivalenceMatrixSummary {
        total_cases,
        equivalent_cases,
        mismatch_cases,
        all_equivalent,
        avg_hit_rate_bps,
        max_peak_rss_kib,
        total_fallbacks,
        benefit_decision,
    }
}
