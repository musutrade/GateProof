use super::inventory::{CallsiteAnchor, CallsiteInventory, CallsiteRecord};
use super::llbc_walk::{ArgOrigin, CallKind};
use super::CallsiteSummary;
use crate::diagnostics::SourceSpan;
use crate::runtime::RuntimeProfile;
use anyhow::{bail, Result};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

fn default_true() -> bool {
    true
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallsitePolicyConfig {
    #[serde(default)]
    pub enabled: bool,
    #[serde(default)]
    pub submodule_layout: bool,
    #[serde(default)]
    pub entries: Vec<String>,
    #[serde(default)]
    pub allowlisted_primitives: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ExpectedArgOrigin {
    CallerParam {
        index: usize,
    },
    CallResult {
        obligation_id: String,
    },
    CallResultField {
        obligation_id: String,
        #[serde(default)]
        variant: Option<usize>,
        field: usize,
    },
    Const {
        repr: String,
    },
    ExprFromParam {
        index: usize,
    },
    AnyVerified,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArgRoleSpec {
    pub position: usize,
    pub role: String,
    pub expected_origin: ExpectedArgOrigin,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallsiteObligationSpec {
    pub obligation_id: String,
    pub entry: String,
    pub caller: String,
    pub callee: String,
    pub branch_path_signature: String,
    #[serde(default)]
    pub ordinal_in_branch: usize,
    pub theorem: String,
    #[serde(default)]
    pub callee_theorem: Option<String>,
    #[serde(default)]
    pub pre_predicate: Option<String>,
    #[serde(default)]
    pub post_predicate: Option<String>,
    #[serde(default)]
    pub result_spec: Option<String>,
    #[serde(default = "default_true")]
    pub forbid_panic_as_reject: bool,
    #[serde(default)]
    pub arg_roles: Vec<ArgRoleSpec>,
}

impl CallsiteObligationSpec {
    pub fn anchor(&self) -> CallsiteAnchor {
        CallsiteAnchor {
            caller_def_path: self.caller.clone(),
            callee_def_path: self.callee.clone(),
            branch_path_signature: self.branch_path_signature.clone(),
            ordinal_in_branch: self.ordinal_in_branch,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CallsiteViolationKind {
    UnregisteredCallsite,
    DeletedOrMissingCallsite,
    DuplicateOrAliasedObligation,
    ArgRoleViolation,
    UnsupportedCall,
    MappingLoss,
    PanicInsteadOfNormalReject,
    TheoremNotVerified,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallsiteViolation {
    pub kind: CallsiteViolationKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub obligation_id: Option<String>,
    pub caller: String,
    pub callee: String,
    pub branch_path_signature: String,
    pub ordinal_in_branch: usize,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallsiteObligationResult {
    pub obligation_id: String,
    pub entry: String,
    pub anchor: CallsiteAnchor,
    pub theorem: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub callee_theorem: Option<String>,
    pub matched_in_candidate: bool,
    pub arg_roles_ok: bool,
    pub theorem_verified: bool,
    pub passed: bool,
    pub violations: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallsiteObligationSkeleton {
    pub obligation_id: String,
    pub entry: String,
    pub caller_lean_name: String,
    pub callee_lean_name: String,
    pub branch_path_signature: String,
    pub runtime_profile: RuntimeProfile,
    pub lean_goal_skeleton: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallsiteEvaluationReport {
    pub enabled: bool,
    pub passed: bool,
    pub runtime_profile: RuntimeProfile,
    pub summary: CallsiteSummary,
    pub obligations: Vec<CallsiteObligationResult>,
    pub violations: Vec<CallsiteViolation>,
    pub skeletons: Vec<CallsiteObligationSkeleton>,
}

pub fn validate_callsite_contract_specs(
    specs: &[CallsiteObligationSpec],
    known_theorems: &BTreeSet<&str>,
) -> Result<()> {
    let mut seen_ids = BTreeSet::new();
    let mut seen_anchors = BTreeSet::new();
    for spec in specs {
        validate_single_callsite_spec(spec, known_theorems, &mut seen_ids, &mut seen_anchors)?;
    }
    Ok(())
}

fn validate_single_callsite_spec(
    spec: &CallsiteObligationSpec,
    known_theorems: &BTreeSet<&str>,
    seen_ids: &mut BTreeSet<String>,
    seen_anchors: &mut BTreeSet<CallsiteAnchor>,
) -> Result<()> {
    let id = spec.obligation_id.trim();
    if id.is_empty() {
        bail!("callsite obligation must declare a non-empty `obligation_id`");
    }
    if !seen_ids.insert(id.to_string()) {
        bail!("duplicate callsite `obligation_id` `{id}` in formal contract");
    }
    if !seen_anchors.insert(spec.anchor()) {
        bail!(
            "duplicate or aliased callsite anchor `{}` claimed by `{id}`",
            spec.anchor().canonical_key()
        );
    }
    if !known_theorems.contains(spec.theorem.as_str()) {
        bail!(
            "callsite obligation `{id}` references unknown theorem `{}`",
            spec.theorem
        );
    }
    if let Some(ref ct) = spec.callee_theorem {
        if !known_theorems.contains(ct.as_str()) {
            bail!("callsite obligation `{id}` references unknown callee_theorem `{ct}`");
        }
    }
    validate_arg_role_positions(id, &spec.arg_roles)
}

fn validate_arg_role_positions(id: &str, roles: &[ArgRoleSpec]) -> Result<()> {
    let mut seen_pos = BTreeSet::new();
    for r in roles {
        if r.role.trim().is_empty() {
            bail!(
                "callsite obligation `{id}` has empty arg role at position {}",
                r.position
            );
        }
        if !seen_pos.insert(r.position) {
            bail!(
                "callsite obligation `{id}` declares duplicate arg role for position {}",
                r.position
            );
        }
    }
    Ok(())
}

pub struct CallsiteEvalInput<'a> {
    pub inventory: &'a CallsiteInventory,
    pub specs: &'a [CallsiteObligationSpec],
    pub proved_theorems: &'a BTreeSet<String>,
    pub runtime_profile: RuntimeProfile,
}

/// Evaluate candidate per-callsite inventory against host-pinned callsite obligations,
/// argument roles, structural completeness (no added unregistered calls, no deleted/inlined
/// edges), panic-vs-normal-reject constraints, and compositional theorem proofs.
pub fn evaluate_callsite_obligations(input: &CallsiteEvalInput<'_>) -> CallsiteEvaluationReport {
    let mut violations = Vec::new();
    let mut summary = CallsiteSummary {
        registered_obligations: input.specs.len(),
        unsupported_calls: input.inventory.unsupported_calls.len(),
        mapping_errors: input.inventory.mapping_errors.len(),
        ..CallsiteSummary::default()
    };

    record_structural_inventory_errors(input.inventory, &mut violations);

    let project_map = index_project_callsites(input.inventory, &mut summary);
    let anchor_to_id = index_spec_anchors(input.specs, &mut violations);

    let obligations = evaluate_registered_specs(
        input,
        &project_map,
        &anchor_to_id,
        &mut summary,
        &mut violations,
    );
    check_unregistered_project_callsites(
        &project_map,
        &anchor_to_id,
        &mut summary,
        &mut violations,
    );

    let skeletons =
        generate_callsite_obligation_skeletons(input.inventory, input.specs, input.runtime_profile);

    CallsiteEvaluationReport {
        enabled: true,
        passed: violations.is_empty(),
        runtime_profile: input.runtime_profile,
        summary,
        obligations,
        violations,
        skeletons,
    }
}

fn record_structural_inventory_errors(
    inv: &CallsiteInventory,
    violations: &mut Vec<CallsiteViolation>,
) {
    for u in &inv.unsupported_calls {
        violations.push(CallsiteViolation {
            kind: CallsiteViolationKind::UnsupportedCall,
            obligation_id: None,
            caller: u.caller_def_path.clone(),
            callee: u.callee_def_path.clone(),
            branch_path_signature: u.branch_path_signature.clone(),
            ordinal_in_branch: 0,
            message: u.detail.clone(),
            span: u.span.clone(),
        });
    }
    for m in &inv.mapping_errors {
        violations.push(CallsiteViolation {
            kind: CallsiteViolationKind::MappingLoss,
            obligation_id: None,
            caller: m.symbol.clone(),
            callee: String::new(),
            branch_path_signature: "root".to_string(),
            ordinal_in_branch: 0,
            message: m.detail.clone(),
            span: None,
        });
    }
}

fn index_project_callsites<'a>(
    inv: &'a CallsiteInventory,
    summary: &mut CallsiteSummary,
) -> BTreeMap<CallsiteAnchor, &'a CallsiteRecord> {
    let mut map = BTreeMap::new();
    for cs in &inv.callsites {
        match cs.call_kind {
            CallKind::ProjectLocal => {
                summary.total_project_callsites += 1;
                map.insert(cs.anchor.clone(), cs);
            }
            CallKind::AllowlistedPrimitive => {
                summary.allowlisted_primitive_calls += 1;
            }
            CallKind::Unsupported { .. } => {}
        }
    }
    map
}

fn index_spec_anchors(
    specs: &[CallsiteObligationSpec],
    violations: &mut Vec<CallsiteViolation>,
) -> BTreeMap<CallsiteAnchor, String> {
    let mut anchor_to_id = BTreeMap::new();
    let mut seen_ids = BTreeSet::new();
    for spec in specs {
        let anchor = spec.anchor();
        if !seen_ids.insert(spec.obligation_id.clone())
            || anchor_to_id
                .insert(anchor.clone(), spec.obligation_id.clone())
                .is_some()
        {
            violations.push(CallsiteViolation {
                kind: CallsiteViolationKind::DuplicateOrAliasedObligation,
                obligation_id: Some(spec.obligation_id.clone()),
                caller: spec.caller.clone(),
                callee: spec.callee.clone(),
                branch_path_signature: spec.branch_path_signature.clone(),
                ordinal_in_branch: spec.ordinal_in_branch,
                message: format!(
                    "duplicate or aliased obligation `{}` on anchor `{}`",
                    spec.obligation_id,
                    anchor.canonical_key()
                ),
                span: None,
            });
        }
    }
    anchor_to_id
}

fn evaluate_registered_specs(
    input: &CallsiteEvalInput<'_>,
    project_map: &BTreeMap<CallsiteAnchor, &CallsiteRecord>,
    anchor_to_id: &BTreeMap<CallsiteAnchor, String>,
    summary: &mut CallsiteSummary,
    violations: &mut Vec<CallsiteViolation>,
) -> Vec<CallsiteObligationResult> {
    let id_to_anchor: BTreeMap<String, CallsiteAnchor> = anchor_to_id
        .iter()
        .map(|(a, id)| (id.clone(), a.clone()))
        .collect();
    let mut results = Vec::with_capacity(input.specs.len());
    for spec in input.specs {
        let res = eval_single_spec(spec, input, project_map, &id_to_anchor, summary, violations);
        if res.passed {
            summary.passed_obligations += 1;
        } else {
            summary.failed_obligations += 1;
        }
        results.push(res);
    }
    results
}

fn eval_single_spec(
    spec: &CallsiteObligationSpec,
    input: &CallsiteEvalInput<'_>,
    project_map: &BTreeMap<CallsiteAnchor, &CallsiteRecord>,
    id_to_anchor: &BTreeMap<String, CallsiteAnchor>,
    summary: &mut CallsiteSummary,
    violations: &mut Vec<CallsiteViolation>,
) -> CallsiteObligationResult {
    let anchor = spec.anchor();
    let mut local_msgs = Vec::new();
    let matched = project_map.get(&anchor).copied();
    let arg_roles_ok = match matched {
        None => {
            summary.missing_callsites += 1;
            let msg = format!(
                "registered callsite `{}` ({}) missing from candidate (deleted edge, moved branch, renamed, or inline bypass)",
                spec.obligation_id,
                anchor.canonical_key()
            );
            local_msgs.push(msg.clone());
            violations.push(make_spec_violation(
                CallsiteViolationKind::DeletedOrMissingCallsite,
                spec,
                msg,
                None,
            ));
            false
        }
        Some(record) => {
            let roles_ok = check_arg_roles(
                spec,
                record,
                id_to_anchor,
                summary,
                &mut local_msgs,
                violations,
            );
            check_panic_policy(spec, record, &mut local_msgs, violations);
            roles_ok
        }
    };

    let theorem_verified =
        check_spec_theorems(spec, input.proved_theorems, &mut local_msgs, violations);
    let passed = matched.is_some() && arg_roles_ok && theorem_verified && local_msgs.is_empty();
    CallsiteObligationResult {
        obligation_id: spec.obligation_id.clone(),
        entry: spec.entry.clone(),
        anchor,
        theorem: spec.theorem.clone(),
        callee_theorem: spec.callee_theorem.clone(),
        matched_in_candidate: matched.is_some(),
        arg_roles_ok,
        theorem_verified,
        passed,
        violations: local_msgs,
    }
}

fn check_arg_roles(
    spec: &CallsiteObligationSpec,
    record: &CallsiteRecord,
    id_to_anchor: &BTreeMap<String, CallsiteAnchor>,
    summary: &mut CallsiteSummary,
    local_msgs: &mut Vec<String>,
    violations: &mut Vec<CallsiteViolation>,
) -> bool {
    let mut ok = true;
    for role in &spec.arg_roles {
        let actual = record.arg_origins.get(role.position);
        if !origin_satisfies_expected(actual, &role.expected_origin, id_to_anchor) {
            ok = false;
            summary.arg_role_violations += 1;
            let msg = format!(
                "arg role `{}` at position {} for `{}` violated: expected {:?}, actual {:?}",
                role.role, role.position, spec.obligation_id, role.expected_origin, actual
            );
            local_msgs.push(msg.clone());
            violations.push(make_spec_violation(
                CallsiteViolationKind::ArgRoleViolation,
                spec,
                msg,
                record.span.clone(),
            ));
        }
    }
    ok
}

fn check_panic_policy(
    spec: &CallsiteObligationSpec,
    record: &CallsiteRecord,
    local_msgs: &mut Vec<String>,
    violations: &mut Vec<CallsiteViolation>,
) {
    if spec.forbid_panic_as_reject && record.can_panic && spec.pre_predicate.is_none() {
        let msg = format!(
            "callsite `{}` lies on a panic-capable path without a registered precondition guard",
            spec.obligation_id
        );
        local_msgs.push(msg.clone());
        violations.push(make_spec_violation(
            CallsiteViolationKind::PanicInsteadOfNormalReject,
            spec,
            msg,
            record.span.clone(),
        ));
    }
}

fn check_spec_theorems(
    spec: &CallsiteObligationSpec,
    proved: &BTreeSet<String>,
    local_msgs: &mut Vec<String>,
    violations: &mut Vec<CallsiteViolation>,
) -> bool {
    let main_ok = proved.contains(&spec.theorem);
    let callee_ok = spec
        .callee_theorem
        .as_ref()
        .is_none_or(|ct| proved.contains(ct));
    if !main_ok {
        let msg = format!(
            "callsite `{}` theorem `{}` was not verified by kernels",
            spec.obligation_id, spec.theorem
        );
        local_msgs.push(msg.clone());
        violations.push(make_spec_violation(
            CallsiteViolationKind::TheoremNotVerified,
            spec,
            msg,
            None,
        ));
    }
    if let Some(ref ct) = spec.callee_theorem {
        if !callee_ok {
            let msg = format!(
                "callsite `{}` callee theorem `{ct}` was not verified by kernels",
                spec.obligation_id
            );
            local_msgs.push(msg.clone());
            violations.push(make_spec_violation(
                CallsiteViolationKind::TheoremNotVerified,
                spec,
                msg,
                None,
            ));
        }
    }
    main_ok && callee_ok
}

fn check_unregistered_project_callsites(
    project_map: &BTreeMap<CallsiteAnchor, &CallsiteRecord>,
    anchor_to_id: &BTreeMap<CallsiteAnchor, String>,
    summary: &mut CallsiteSummary,
    violations: &mut Vec<CallsiteViolation>,
) {
    for (anchor, record) in project_map {
        if !anchor_to_id.contains_key(anchor) {
            summary.unregistered_callsites += 1;
            violations.push(CallsiteViolation {
                kind: CallsiteViolationKind::UnregisteredCallsite,
                obligation_id: None,
                caller: anchor.caller_def_path.clone(),
                callee: anchor.callee_def_path.clone(),
                branch_path_signature: anchor.branch_path_signature.clone(),
                ordinal_in_branch: anchor.ordinal_in_branch,
                message: format!(
                    "unregistered candidate project callsite `{}` (new callsites cannot be auto-approved by candidate)",
                    anchor.canonical_key()
                ),
                span: record.span.clone(),
            });
        }
    }
}

fn origin_satisfies_expected(
    actual: Option<&ArgOrigin>,
    expected: &ExpectedArgOrigin,
    id_to_anchor: &BTreeMap<String, CallsiteAnchor>,
) -> bool {
    let Some(act) = actual else {
        return false;
    };
    match expected {
        ExpectedArgOrigin::AnyVerified => true,
        ExpectedArgOrigin::CallerParam { index } => {
            matches!(act, ArgOrigin::Param { index: a, .. } if a == index)
        }
        ExpectedArgOrigin::CallResult { obligation_id } => {
            matches_call_result(act, obligation_id, id_to_anchor)
        }
        ExpectedArgOrigin::CallResultField {
            obligation_id,
            variant,
            field,
        } => matches_call_result_field(act, obligation_id, *variant, *field, id_to_anchor),
        ExpectedArgOrigin::Const { repr } => {
            matches!(act, ArgOrigin::Const { repr: r } if r == repr)
        }
        ExpectedArgOrigin::ExprFromParam { index } => origin_uses_param(act, *index),
    }
}

fn matches_call_result(
    act: &ArgOrigin,
    obligation_id: &str,
    id_to_anchor: &BTreeMap<String, CallsiteAnchor>,
) -> bool {
    let Some(anchor) = id_to_anchor.get(obligation_id) else {
        return false;
    };
    matches!(
        act,
        ArgOrigin::CallResult {
            callee_def_path,
            branch_path_signature,
            ordinal_in_branch,
        } if callee_def_path == &anchor.callee_def_path
            && branch_path_signature == &anchor.branch_path_signature
            && *ordinal_in_branch == anchor.ordinal_in_branch
    )
}

fn matches_call_result_field(
    act: &ArgOrigin,
    obligation_id: &str,
    variant: Option<usize>,
    field: usize,
    id_to_anchor: &BTreeMap<String, CallsiteAnchor>,
) -> bool {
    match act {
        ArgOrigin::FieldOf {
            base,
            variant: act_var,
            field: act_field,
        } => {
            *act_field == field
                && (variant.is_none() || *act_var == variant)
                && matches_call_result(base, obligation_id, id_to_anchor)
        }
        _ => false,
    }
}

fn origin_uses_param(act: &ArgOrigin, target_idx: usize) -> bool {
    match act {
        ArgOrigin::Param { index, .. } => *index == target_idx,
        ArgOrigin::FieldOf { base, .. } => origin_uses_param(base, target_idx),
        ArgOrigin::BinaryExpr { lhs, rhs, .. } => {
            origin_uses_param(lhs, target_idx) || origin_uses_param(rhs, target_idx)
        }
        _ => false,
    }
}

fn make_spec_violation(
    kind: CallsiteViolationKind,
    spec: &CallsiteObligationSpec,
    message: String,
    span: Option<SourceSpan>,
) -> CallsiteViolation {
    CallsiteViolation {
        kind,
        obligation_id: Some(spec.obligation_id.clone()),
        caller: spec.caller.clone(),
        callee: spec.callee.clone(),
        branch_path_signature: spec.branch_path_signature.clone(),
        ordinal_in_branch: spec.ordinal_in_branch,
        message,
        span,
    }
}

/// Generate compositional Lean 4 obligation skeletons per registered callsite, respecting
/// runtime model boundaries (`aeneas_core` `WP.spec` + `@[step]` vs `minimal_prelude` #904).
pub fn generate_callsite_obligation_skeletons(
    inv: &CallsiteInventory,
    specs: &[CallsiteObligationSpec],
    profile: RuntimeProfile,
) -> Vec<CallsiteObligationSkeleton> {
    let lean_names: BTreeMap<&str, &str> = inv
        .functions
        .iter()
        .map(|f| (f.rust_def_path.as_str(), f.lean_name.as_str()))
        .collect();
    specs
        .iter()
        .map(|spec| build_single_skeleton(spec, &lean_names, profile))
        .collect()
}

fn build_single_skeleton(
    spec: &CallsiteObligationSpec,
    lean_names: &BTreeMap<&str, &str>,
    profile: RuntimeProfile,
) -> CallsiteObligationSkeleton {
    let caller_lean = lean_names
        .get(spec.caller.as_str())
        .copied()
        .unwrap_or(&spec.caller)
        .replace("::", ".");
    let callee_lean = lean_names
        .get(spec.callee.as_str())
        .copied()
        .unwrap_or(&spec.callee)
        .replace("::", ".");
    let roles_comment = format_roles_comment(&spec.arg_roles);
    let pre = spec.pre_predicate.as_deref().unwrap_or("True");
    let post = spec.post_predicate.as_deref().unwrap_or("Post_f");
    let skeleton = match profile {
        RuntimeProfile::AeneasCore => format!(
            "-- [aeneas_core] obligation `{}`: {} -> {} @ {}#{}\n\
             -- arg_roles: {roles_comment}\n\
             -- 1) Γ → ArgsOK_s(a) ∧ ({pre})\n\
             -- 2) ({pre}) → WP.spec ({callee_lean} a) ({post})\n\
             -- 3) Γ → ∀ r, ({post} r) → WP.spec (K r) Q  -- via @[step] / step / spec_bind",
            spec.obligation_id,
            caller_lean,
            callee_lean,
            spec.branch_path_signature,
            spec.ordinal_in_branch
        ),
        RuntimeProfile::MinimalPrelude => format!(
            "-- [minimal_prelude #904] obligation `{}`: {} -> {} @ {}#{}\n\
             -- arg_roles: {roles_comment}\n\
             -- 1) Γ → ArgsOK_s(a) ∧ ({pre})\n\
             -- 2) {callee_lean} a = ok r ∧ ({post} r)\n\
             -- 3) {caller_lean} continuation satisfies independent result spec",
            spec.obligation_id,
            caller_lean,
            callee_lean,
            spec.branch_path_signature,
            spec.ordinal_in_branch
        ),
    };
    CallsiteObligationSkeleton {
        obligation_id: spec.obligation_id.clone(),
        entry: spec.entry.clone(),
        caller_lean_name: caller_lean,
        callee_lean_name: callee_lean,
        branch_path_signature: spec.branch_path_signature.clone(),
        runtime_profile: profile,
        lean_goal_skeleton: skeleton,
    }
}

fn format_roles_comment(roles: &[ArgRoleSpec]) -> String {
    if roles.is_empty() {
        return "none".to_string();
    }
    roles
        .iter()
        .map(|r| format!("[{}]={}", r.position, r.role))
        .collect::<Vec<_>>()
        .join(", ")
}
