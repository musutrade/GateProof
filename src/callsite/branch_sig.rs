use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;

/// Canonical branch-path decision used to build cross-version stable `branch_path_signature`s
/// (`BRANCH_PATH_SIGNATURE_VERSION = "branch-path-sig/v1"`).
///
/// Normalization invariants (stable across semantics-preserving refactors):
/// - Independent of Charon CFG basic-block IDs, statement IDs, local temp indices, and source lines.
/// - `if cond { A } else { B }` and `match cond { true => A, false => B }` both normalize to
///   `Bool(true)` and `Bool(false)`.
/// - Early-return guard flattening: when one branch of a `Switch` unconditionally terminates
///   (`Return`/`Abort`) and the sibling branch falls through to post-switch continuation statements,
///   those continuation statements inherit the falling-through branch's canonical `BranchDecision`.
/// - When both/multiple branches fall through to a join point, continuation statements return to
///   the pre-switch `BranchPath`.
/// - Enum / `Option` / `Result` match arms are tagged by `(adt_path, variant_idx)`, independent of
///   source arm ordering.
/// - Extracting local `let` bindings, adding comments/blank lines, or reordering enum arms keeps
///   the anchor identical; moving a call across branches, adding a guard, deleting an edge, or
///   adding a new call changes the anchor and triggers structural diff blocking.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum BranchDecision {
    Bool { value: bool },
    Variant { adt: String, variant_idx: usize },
    Int { value: String },
    Otherwise,
}

impl BranchDecision {
    pub fn to_segment(&self) -> String {
        match self {
            Self::Bool { value: true } => "bool:true".to_string(),
            Self::Bool { value: false } => "bool:false".to_string(),
            Self::Variant { adt, variant_idx } => format!("variant:{adt}#{variant_idx}"),
            Self::Int { value } => format!("int:{value}"),
            Self::Otherwise => "otherwise".to_string(),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct BranchPath {
    pub decisions: Vec<BranchDecision>,
}

impl BranchPath {
    pub fn root() -> Self {
        Self {
            decisions: Vec::new(),
        }
    }

    pub fn push(&self, decision: BranchDecision) -> Self {
        let mut next = self.decisions.clone();
        next.push(decision);
        Self { decisions: next }
    }

    pub fn signature(&self) -> String {
        format_branch_path_signature(&self.decisions)
    }
}

pub fn format_branch_path_signature(decisions: &[BranchDecision]) -> String {
    if decisions.is_empty() {
        return "root".to_string();
    }
    decisions
        .iter()
        .map(BranchDecision::to_segment)
        .collect::<Vec<_>>()
        .join("/")
}

pub fn normalize_branch_path(decisions: &[BranchDecision]) -> BranchPath {
    BranchPath {
        decisions: decisions.to_vec(),
    }
}

/// Resolve the normalized `BranchDecision` for each branch index of a Charon LLBC `Switch.data`.
/// Handles Charon 0.1.333's `branches: [[const_val, branch_idx], ...]` + `fallback: Option<usize>`
/// where boolean `if` puts `[Bool(false), 1]` in `branches` and `fallback: 0` for `Bool(true)`.
pub fn resolve_switch_branch_decisions(
    switch_data: &Value,
    branch_count: usize,
    const_dedup: &BTreeMap<u64, &Value>,
    type_decls: &BTreeMap<usize, String>,
) -> Vec<BranchDecision> {
    let mut explicit: BTreeMap<usize, Vec<BranchDecision>> = BTreeMap::new();
    if let Some(pairs) = switch_data.get("branches").and_then(Value::as_array) {
        for pair in pairs {
            record_switch_branch_pair(pair, const_dedup, type_decls, &mut explicit);
        }
    }
    let fallback_idx = switch_data
        .get("fallback")
        .and_then(Value::as_u64)
        .map(|v| v as usize);

    let mut out = Vec::with_capacity(branch_count);
    for idx in 0..branch_count {
        let decision = resolve_single_branch_decision(idx, fallback_idx, &explicit);
        out.push(decision);
    }
    out
}

fn record_switch_branch_pair(
    pair: &Value,
    const_dedup: &BTreeMap<u64, &Value>,
    type_decls: &BTreeMap<usize, String>,
    explicit: &mut BTreeMap<usize, Vec<BranchDecision>>,
) {
    let Some(arr) = pair.as_array() else {
        return;
    };
    if arr.len() != 2 {
        return;
    }
    let Some(branch_idx) = arr[1].as_u64().map(|v| v as usize) else {
        return;
    };
    if let Some(dec) = parse_switch_const_decision(&arr[0], const_dedup, type_decls) {
        explicit.entry(branch_idx).or_default().push(dec);
    }
}

fn resolve_single_branch_decision(
    idx: usize,
    fallback_idx: Option<usize>,
    explicit: &BTreeMap<usize, Vec<BranchDecision>>,
) -> BranchDecision {
    if let Some(decs) = explicit.get(&idx) {
        if decs.len() == 1 {
            return decs[0].clone();
        }
        return merge_multi_label_decisions(decs);
    }
    if fallback_idx == Some(idx) {
        if let Some(inferred) = infer_complementary_bool_fallback(explicit) {
            return inferred;
        }
        return BranchDecision::Otherwise;
    }
    BranchDecision::Otherwise
}

fn merge_multi_label_decisions(decs: &[BranchDecision]) -> BranchDecision {
    let mut labels: Vec<String> = decs.iter().map(BranchDecision::to_segment).collect();
    labels.sort();
    labels.dedup();
    BranchDecision::Int {
        value: labels.join("|"),
    }
}

fn infer_complementary_bool_fallback(
    explicit: &BTreeMap<usize, Vec<BranchDecision>>,
) -> Option<BranchDecision> {
    if explicit.len() != 1 {
        return None;
    }
    let only = explicit.values().next()?;
    if only.len() != 1 {
        return None;
    }
    match only[0] {
        BranchDecision::Bool { value } => Some(BranchDecision::Bool { value: !value }),
        _ => None,
    }
}

fn parse_switch_const_decision(
    raw: &Value,
    const_dedup: &BTreeMap<u64, &Value>,
    type_decls: &BTreeMap<usize, String>,
) -> Option<BranchDecision> {
    let resolved = resolve_dedup_const(raw, const_dedup);
    let inner = resolved
        .as_array()
        .and_then(|arr| arr.first())
        .unwrap_or(resolved);
    if let Some(b) = inner.get("Bool").and_then(Value::as_bool) {
        return Some(BranchDecision::Bool { value: b });
    }
    if let Some(disc) = inner.get("Discriminant").and_then(Value::as_array) {
        return parse_discriminant_decision(disc, type_decls);
    }
    if let Some(scalar) = inner.get("Scalar") {
        return parse_scalar_decision(scalar);
    }
    None
}

fn parse_discriminant_decision(
    disc: &[Value],
    type_decls: &BTreeMap<usize, String>,
) -> Option<BranchDecision> {
    let adt_obj = disc.first()?;
    let variant_idx = disc.get(1).and_then(Value::as_u64)? as usize;
    let adt_name = adt_obj
        .get("id")
        .and_then(Value::as_u64)
        .and_then(|id| type_decls.get(&(id as usize)).cloned())
        .or_else(|| {
            adt_obj
                .get("builtin")
                .and_then(Value::as_str)
                .map(str::to_string)
        })
        .unwrap_or_else(|| "adt".to_string());
    Some(BranchDecision::Variant {
        adt: adt_name,
        variant_idx,
    })
}

fn parse_scalar_decision(scalar: &Value) -> Option<BranchDecision> {
    let obj = scalar.as_object()?;
    for (k, v) in obj {
        if let Some(s) = v.as_str() {
            return Some(BranchDecision::Int {
                value: format!("{k}:{s}"),
            });
        }
        if let Some(n) = v.as_i64() {
            return Some(BranchDecision::Int {
                value: format!("{k}:{n}"),
            });
        }
        if let Some(n) = v.as_u64() {
            return Some(BranchDecision::Int {
                value: format!("{k}:{n}"),
            });
        }
    }
    None
}

pub fn resolve_dedup_const<'a>(
    raw: &'a Value,
    const_dedup: &'a BTreeMap<u64, &'a Value>,
) -> &'a Value {
    if let Some(id) = raw.get("Deduplicated").and_then(Value::as_u64) {
        if let Some(target) = const_dedup.get(&id) {
            return target;
        }
    }
    if let Some(arr) = raw.get("Value").and_then(Value::as_array) {
        if arr.len() == 2 {
            return &arr[1];
        }
    }
    raw
}
