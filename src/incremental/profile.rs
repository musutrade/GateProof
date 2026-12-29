use super::{FallbackReason, IncrementalExecutionMode};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CacheTemperature {
    #[default]
    Cold,
    Warm,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModuleCompileTiming {
    pub module_name: String,
    pub reused: bool,
    pub elapsed_ms: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub artifact_key_sha256: Option<String>,
}

/// Six-stage latency profile separating fixed tool startup cost (`charon`, `aeneas`, `comparator`,
/// `nanoda`) from saveable proof compilation cost (`Model.olean`, `Solution` sub-modules).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SixStageTimings {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub charon_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub aeneas_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub extract_combined_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub model_olean_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub solution_modules_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub comparator_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub nanoda_ms: Option<u64>,
    pub total_ms: u64,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub module_timings: Vec<ModuleCompileTiming>,
}

impl SixStageTimings {
    /// Fixed tool startup & mandatory live kernel verification cost (charon + aeneas + comparator + nanoda).
    pub fn tool_and_kernel_cost_ms(&self) -> u64 {
        let extract_ms = match (self.charon_ms, self.aeneas_ms) {
            (Some(c), Some(a)) => c.saturating_add(a),
            (Some(c), None) => c,
            (None, Some(a)) => a,
            (None, None) => self.extract_combined_ms.unwrap_or(0),
        };
        extract_ms
            .saturating_add(self.comparator_ms.unwrap_or(0))
            .saturating_add(self.nanoda_ms.unwrap_or(0))
    }

    /// Saveable Lean proof compilation cost (`Model.olean` + `Solution` sub-modules).
    pub fn saveable_proof_cost_ms(&self) -> u64 {
        self.model_olean_ms
            .unwrap_or(0)
            .saturating_add(self.solution_modules_ms.unwrap_or(0))
    }

    /// Sum of individual recorded `Solution` sub-module timings.
    pub fn recorded_module_sum_ms(&self) -> u64 {
        self.module_timings
            .iter()
            .fold(0u64, |acc, m| acc.saturating_add(m.elapsed_ms))
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResourceSnapshot {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub peak_rss_kib: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub self_vm_hwm_kib: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub child_peak_rss_kib: Option<u64>,
}

impl ResourceSnapshot {
    pub fn sample_current(child_peak_rss_kib: Option<u64>) -> Self {
        let self_vm_hwm_kib = sample_self_vm_hwm_kib();
        let peak_rss_kib = match (self_vm_hwm_kib, child_peak_rss_kib) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        Self {
            peak_rss_kib,
            self_vm_hwm_kib,
            child_peak_rss_kib,
        }
    }
}

/// Read `/proc/self/status` `VmHWM` in KiB without using `unsafe`.
pub fn sample_self_vm_hwm_kib() -> Option<u64> {
    let text = fs::read_to_string("/proc/self/status").ok()?;
    parse_proc_status_vm_hwm_kib(&text)
}

/// Pure parser for Linux `/proc/<pid>/status` `VmHWM:` lines (returns KiB).
pub fn parse_proc_status_vm_hwm_kib(status_text: &str) -> Option<u64> {
    for line in status_text.lines() {
        let Some(rest) = line.strip_prefix("VmHWM:") else {
            continue;
        };
        let value = rest.split_whitespace().next()?;
        return value.parse::<u64>().ok();
    }
    None
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct IncrementalMetrics {
    pub temperature: CacheTemperature,
    pub timings: SixStageTimings,
    pub tool_and_kernel_cost_ms: u64,
    pub saveable_proof_cost_ms: u64,
    pub total_modules: usize,
    pub reused_modules: usize,
    pub reverified_modules: usize,
    pub total_theorems: usize,
    pub reverified_theorems: usize,
    /// Module reuse hit rate in basis points (`0..=10000`, where `10000` = `100.00%`).
    pub hit_rate_bps: u32,
    pub fallback_count: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fallback_reasons: Vec<FallbackReason>,
    pub resources: ResourceSnapshot,
}

#[derive(Debug, Clone)]
pub struct IncrementalMetricsInput {
    pub temperature: CacheTemperature,
    pub timings: SixStageTimings,
    pub total_modules: usize,
    pub reused_modules: usize,
    pub reverified_modules: usize,
    pub total_theorems: usize,
    pub reverified_theorems: usize,
    pub fallback_reasons: Vec<FallbackReason>,
    pub resources: ResourceSnapshot,
}

impl IncrementalMetrics {
    pub fn from_input(input: IncrementalMetricsInput) -> Self {
        let tool_and_kernel_cost_ms = input.timings.tool_and_kernel_cost_ms();
        let saveable_proof_cost_ms = input.timings.saveable_proof_cost_ms();
        let hit_rate_bps = compute_hit_rate_bps(input.reused_modules, input.total_modules);
        let fallback_count = input.fallback_reasons.len();
        Self {
            temperature: input.temperature,
            timings: input.timings,
            tool_and_kernel_cost_ms,
            saveable_proof_cost_ms,
            total_modules: input.total_modules,
            reused_modules: input.reused_modules,
            reverified_modules: input.reverified_modules,
            total_theorems: input.total_theorems,
            reverified_theorems: input.reverified_theorems,
            hit_rate_bps,
            fallback_count,
            fallback_reasons: input.fallback_reasons,
            resources: input.resources,
        }
    }
}

/// Deterministic integer basis-point hit rate (`0..=10000`).
pub fn compute_hit_rate_bps(reused: usize, total: usize) -> u32 {
    if total == 0 {
        return 0;
    }
    let clamped = reused.min(total) as u64;
    ((clamped * 10_000) / (total as u64)) as u32
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PairedTimingTrial {
    pub case_id: String,
    pub full_ms: u64,
    pub incremental_ms: u64,
    pub hit_rate_bps: u32,
    pub fallback_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BenefitGateConfig {
    pub min_trials: usize,
    pub min_median_savings_ms: u64,
    /// Minimum relative savings in basis points (e.g. `1000` = 10% faster than full).
    pub min_median_savings_bps: u32,
    /// Maximum allowed single-trial regression (`incremental_ms - full_ms`) in ms.
    pub max_trial_regression_ms: u64,
}

impl Default for BenefitGateConfig {
    fn default() -> Self {
        Self {
            min_trials: 3,
            min_median_savings_ms: 150,
            min_median_savings_bps: 1_000,
            max_trial_regression_ms: 50,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BenefitDecision {
    pub enable_incremental: bool,
    pub effective_mode: IncrementalExecutionMode,
    pub equivalence_proven: bool,
    pub trial_count: usize,
    pub median_full_ms: u64,
    pub median_incremental_ms: u64,
    pub median_savings_ms: i64,
    pub median_savings_bps: i32,
    pub total_fallbacks: usize,
    pub reason: String,
}

struct BenefitSummaryStats {
    trial_count: usize,
    median_full_ms: u64,
    median_incremental_ms: u64,
    median_savings_ms: i64,
    median_savings_bps: i32,
    total_fallbacks: usize,
}

/// Decide whether incremental mode should be enabled for a path.
/// Correctness (`equivalence_proven`) is strictly mandatory; paths without proven equivalence or
/// without stable, reproducible benefit stay in full-group mode.
pub fn evaluate_incremental_benefit(
    equivalence_proven: bool,
    trials: &[PairedTimingTrial],
    cfg: &BenefitGateConfig,
) -> BenefitDecision {
    let total_fallbacks: usize = trials.iter().map(|t| t.fallback_count).sum();
    let median_full_ms = median_u64(trials.iter().map(|t| t.full_ms).collect());
    let median_incremental_ms = median_u64(trials.iter().map(|t| t.incremental_ms).collect());
    let median_savings_ms = (median_full_ms as i64) - (median_incremental_ms as i64);
    let median_savings_bps = compute_savings_bps(median_full_ms, median_savings_ms);
    let stats = BenefitSummaryStats {
        trial_count: trials.len(),
        median_full_ms,
        median_incremental_ms,
        median_savings_ms,
        median_savings_bps,
        total_fallbacks,
    };

    if !equivalence_proven {
        return reject_benefit(
            &stats,
            false,
            "equivalence against forced-full verification is not proven; keeping full-group mode",
        );
    }

    if let Some(rejection) = check_benefit_stability(trials, cfg, &stats) {
        return reject_benefit(&stats, true, &rejection);
    }

    BenefitDecision {
        enable_incremental: true,
        effective_mode: IncrementalExecutionMode::Incremental,
        equivalence_proven: true,
        trial_count: stats.trial_count,
        median_full_ms: stats.median_full_ms,
        median_incremental_ms: stats.median_incremental_ms,
        median_savings_ms: stats.median_savings_ms,
        median_savings_bps: stats.median_savings_bps,
        total_fallbacks: stats.total_fallbacks,
        reason: format!(
            "equivalence proven and stable savings observed (median -{}ms / {}bps across {} trials)",
            stats.median_savings_ms, stats.median_savings_bps, stats.trial_count
        ),
    }
}

fn check_benefit_stability(
    trials: &[PairedTimingTrial],
    cfg: &BenefitGateConfig,
    stats: &BenefitSummaryStats,
) -> Option<String> {
    if trials.len() < cfg.min_trials {
        return Some(format!(
            "insufficient timing trials ({} < {}); keeping full-group mode",
            trials.len(),
            cfg.min_trials
        ));
    }
    if stats.total_fallbacks > 0 {
        return Some(format!(
            "observed {} fallback(s) during benchmark trials; keeping full-group mode",
            stats.total_fallbacks
        ));
    }
    if let Some(reg_case) = find_regressing_trial(trials, cfg.max_trial_regression_ms) {
        return Some(format!(
            "trial `{reg_case}` regressed beyond {}ms tolerance; keeping full-group mode",
            cfg.max_trial_regression_ms
        ));
    }
    if stats.median_savings_ms < cfg.min_median_savings_ms as i64
        || stats.median_savings_bps < cfg.min_median_savings_bps as i32
    {
        return Some(format!(
            "savings below stability threshold (median {}ms / {}bps < {}ms / {}bps); keeping full-group mode",
            stats.median_savings_ms,
            stats.median_savings_bps,
            cfg.min_median_savings_ms,
            cfg.min_median_savings_bps
        ));
    }
    None
}

fn find_regressing_trial(trials: &[PairedTimingTrial], max_regression_ms: u64) -> Option<&str> {
    for trial in trials {
        if trial.incremental_ms > trial.full_ms.saturating_add(max_regression_ms) {
            return Some(&trial.case_id);
        }
    }
    None
}

fn reject_benefit(
    stats: &BenefitSummaryStats,
    equivalence_proven: bool,
    reason: &str,
) -> BenefitDecision {
    BenefitDecision {
        enable_incremental: false,
        effective_mode: IncrementalExecutionMode::FullGroup,
        equivalence_proven,
        trial_count: stats.trial_count,
        median_full_ms: stats.median_full_ms,
        median_incremental_ms: stats.median_incremental_ms,
        median_savings_ms: stats.median_savings_ms,
        median_savings_bps: stats.median_savings_bps,
        total_fallbacks: stats.total_fallbacks,
        reason: reason.to_string(),
    }
}

fn median_u64(mut values: Vec<u64>) -> u64 {
    if values.is_empty() {
        return 0;
    }
    values.sort_unstable();
    let mid = values.len() / 2;
    if values.len() % 2 == 1 {
        values[mid]
    } else {
        values[mid - 1].midpoint(values[mid])
    }
}

fn compute_savings_bps(full_ms: u64, savings_ms: i64) -> i32 {
    if full_ms == 0 {
        return 0;
    }
    ((savings_ms * 10_000) / (full_ms as i64)) as i32
}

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
