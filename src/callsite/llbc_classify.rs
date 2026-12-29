use super::branch_sig::resolve_dedup_const;
use super::llbc_walk::{
    ArgOrigin, CallKind, LlbcFunctionCallsites, LlbcTables, UnsupportedCallReason,
    UnsupportedCallRecord,
};
use crate::diagnostics::SourceSpan;
use anyhow::{bail, Context, Result};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// Locate the Charon `.llbc` output file for `crate_ident` under `isolated_crate_dir/proofs/lean/`.
pub fn locate_llbc_file(crate_dir: &Path, crate_ident: &str) -> Result<PathBuf> {
    let lean_root = crate_dir.join("proofs").join("lean");
    let direct = lean_root.join("llbc").join(format!("{crate_ident}.llbc"));
    if direct.is_file() {
        return Ok(direct);
    }
    let mut found = Vec::new();
    collect_llbc_candidates(&lean_root, &mut found)?;
    found.sort();
    match found.len() {
        1 => Ok(found.remove(0)),
        0 => bail!(
            "missing Charon `.llbc` artifact for `{crate_ident}` under {}",
            lean_root.display()
        ),
        n => bail!(
            "ambiguous Charon `.llbc` artifacts under {} (found {n} files)",
            lean_root.display()
        ),
    }
}

fn collect_llbc_candidates(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    if !dir.is_dir() {
        return Ok(());
    }
    for entry in
        fs::read_dir(dir).with_context(|| format!("failed to scan {} for .llbc", dir.display()))?
    {
        let path = entry?.path();
        if path.is_dir() {
            collect_llbc_candidates(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("llbc") {
            out.push(path);
        }
    }
    Ok(())
}

pub(super) fn eval_rvalue_origin(
    rhs: &Value,
    origins: &BTreeMap<u64, ArgOrigin>,
    const_dedup: &BTreeMap<u64, &Value>,
) -> ArgOrigin {
    if let Some(use_arr) = rhs.get("Use").and_then(Value::as_array) {
        if let Some(op) = use_arr.first() {
            return eval_operand_origin(op, origins, const_dedup);
        }
    }
    if let Some(bin) = rhs.get("BinaryOp").and_then(Value::as_array) {
        if bin.len() == 3 {
            let op_name = format_binop_name(&bin[0]);
            let lhs = eval_operand_origin(&bin[1], origins, const_dedup);
            let rhs_o = eval_operand_origin(&bin[2], origins, const_dedup);
            return ArgOrigin::BinaryExpr {
                op: op_name,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs_o),
            };
        }
    }
    ArgOrigin::Unknown { local_index: None }
}

fn format_binop_name(val: &Value) -> String {
    if let Some(s) = val.as_str() {
        return s.to_string();
    }
    if let Some(obj) = val.as_object() {
        if let Some((k, _)) = obj.iter().next() {
            return k.clone();
        }
    }
    "op".to_string()
}

pub(super) fn eval_operand_origin(
    op: &Value,
    origins: &BTreeMap<u64, ArgOrigin>,
    const_dedup: &BTreeMap<u64, &Value>,
) -> ArgOrigin {
    if let Some(place) = op.get("Move") {
        return eval_place_origin(place, origins);
    }
    if let Some(copy) = op.get("Copy") {
        let place = copy.as_array().and_then(|a| a.first()).unwrap_or(copy);
        return eval_place_origin(place, origins);
    }
    if let Some(c) = op.get("Const") {
        let resolved = resolve_dedup_const(c, const_dedup);
        return ArgOrigin::Const {
            repr: resolved.to_string(),
        };
    }
    ArgOrigin::Unknown { local_index: None }
}

pub(super) fn eval_place_origin(place: &Value, origins: &BTreeMap<u64, ArgOrigin>) -> ArgOrigin {
    if let Some(idx) = extract_local_index(place) {
        return origins.get(&idx).cloned().unwrap_or(ArgOrigin::Unknown {
            local_index: Some(idx),
        });
    }
    if let Some(proj) = place
        .get("kind")
        .and_then(|k| k.get("Projection"))
        .and_then(Value::as_array)
    {
        if proj.len() == 2 {
            let base = eval_place_origin(&proj[0], origins);
            if let Some(field_arr) = proj[1].get("Field").and_then(Value::as_array) {
                let variant = field_arr
                    .first()
                    .and_then(Value::as_u64)
                    .map(|v| v as usize);
                let field = field_arr.get(1).and_then(Value::as_u64).unwrap_or(0) as usize;
                return ArgOrigin::FieldOf {
                    base: Box::new(base),
                    variant,
                    field,
                };
            }
            return base;
        }
    }
    ArgOrigin::Unknown { local_index: None }
}

pub(super) fn extract_local_index(place: &Value) -> Option<u64> {
    place.get("kind")?.get("Local")?.as_u64()
}

pub(super) fn classify_call_target(
    func_val: Option<&Value>,
    caller_def_id: u64,
    tables: &LlbcTables<'_>,
) -> (Option<u64>, String, CallKind) {
    let Some(func) = func_val else {
        return (
            None,
            "<missing>".to_string(),
            CallKind::Unsupported {
                reason: UnsupportedCallReason::UnresolvedCallTarget,
            },
        );
    };
    if func.get("Dynamic").is_some() {
        return (
            None,
            "<dynamic_fn_ptr>".to_string(),
            CallKind::Unsupported {
                reason: UnsupportedCallReason::IndirectOrDynamicCall,
            },
        );
    }
    let Some(regular) = func.get("Regular") else {
        return (
            None,
            "<unknown_func_kind>".to_string(),
            CallKind::Unsupported {
                reason: UnsupportedCallReason::UnresolvedCallTarget,
            },
        );
    };
    classify_regular_call(regular, caller_def_id, tables)
}

fn classify_regular_call(
    regular: &Value,
    caller_def_id: u64,
    tables: &LlbcTables<'_>,
) -> (Option<u64>, String, CallKind) {
    let Some(kind) = regular.get("kind") else {
        return (
            None,
            "<missing_regular_kind>".to_string(),
            CallKind::Unsupported {
                reason: UnsupportedCallReason::UnresolvedCallTarget,
            },
        );
    };
    if let Some(fun_id) = kind.get("Fun").and_then(Value::as_u64) {
        return classify_fun_id(fun_id, caller_def_id, tables);
    }
    if let Some(tm) = kind.get("TraitMethod").and_then(Value::as_array) {
        return classify_trait_method_call(tm, caller_def_id, tables);
    }
    (
        None,
        format!("<unsupported_call:{kind}>"),
        CallKind::Unsupported {
            reason: UnsupportedCallReason::UnresolvedCallTarget,
        },
    )
}

fn classify_fun_id(
    fun_id: u64,
    caller_def_id: u64,
    tables: &LlbcTables<'_>,
) -> (Option<u64>, String, CallKind) {
    let Some((path, is_local)) = tables.fun_names.get(&(fun_id as usize)) else {
        return (
            Some(fun_id),
            format!("<fun#{fun_id}>"),
            CallKind::Unsupported {
                reason: UnsupportedCallReason::UnresolvedCallTarget,
            },
        );
    };
    if *is_local {
        if fun_id == caller_def_id {
            return (
                Some(fun_id),
                path.clone(),
                CallKind::Unsupported {
                    reason: UnsupportedCallReason::SelfRecursion,
                },
            );
        }
        return (Some(fun_id), path.clone(), CallKind::ProjectLocal);
    }
    if is_closure_trait_path(path) {
        return (
            Some(fun_id),
            path.clone(),
            CallKind::Unsupported {
                reason: UnsupportedCallReason::EscapingClosure,
            },
        );
    }
    if is_allowlisted_primitive(path, &tables.allowlist) {
        return (Some(fun_id), path.clone(), CallKind::AllowlistedPrimitive);
    }
    (
        Some(fun_id),
        path.clone(),
        CallKind::Unsupported {
            reason: UnsupportedCallReason::UnmodeledExternalCall,
        },
    )
}

fn classify_trait_method_call(
    tm: &[Value],
    caller_def_id: u64,
    tables: &LlbcTables<'_>,
) -> (Option<u64>, String, CallKind) {
    let is_dyn = tm
        .first()
        .is_some_and(|r| r.to_string().contains("\"Dyn\""));
    if is_dyn {
        return (
            None,
            "<dyn_trait_dispatch>".to_string(),
            CallKind::Unsupported {
                reason: UnsupportedCallReason::DynamicDispatch,
            },
        );
    }
    if let Some(fun_id) = tm.get(2).and_then(Value::as_u64) {
        return classify_fun_id(fun_id, caller_def_id, tables);
    }
    (
        None,
        "<unresolved_trait_method>".to_string(),
        CallKind::Unsupported {
            reason: UnsupportedCallReason::DynamicDispatch,
        },
    )
}

fn is_closure_trait_path(path: &str) -> bool {
    path.contains("core::ops::function::Fn") || path.contains("closure")
}

fn is_allowlisted_primitive(path: &str, allowlist: &[String]) -> bool {
    allowlist
        .iter()
        .any(|pat| path == pat || (pat.ends_with("::") && path.starts_with(pat)))
}

pub(super) fn extract_stmt_span(
    span_val: Option<&Value>,
    tables: &LlbcTables<'_>,
) -> Option<SourceSpan> {
    let raw = span_val?;
    let resolved = if let Some(id) = raw.get("Deduplicated").and_then(Value::as_u64) {
        tables.span_dedup.get(&id).copied().unwrap_or(raw)
    } else if let Some(arr) = raw.get("Value").and_then(Value::as_array) {
        arr.get(1).unwrap_or(raw)
    } else {
        raw
    };
    let data = resolved
        .get("Untagged")
        .and_then(|u| u.get("data"))
        .or_else(|| resolved.get("data"))?;
    let file_id = data.get("file_id").and_then(Value::as_u64)?;
    let file = tables.file_table.get(&file_id)?.clone();
    Some(SourceSpan {
        file,
        line: data
            .get("beg")
            .and_then(|b| b.get("line"))
            .and_then(Value::as_u64)
            .map(|v| v as usize),
        col: data
            .get("beg")
            .and_then(|b| b.get("col"))
            .and_then(Value::as_u64)
            .map(|v| v as usize),
        end_line: data
            .get("end")
            .and_then(|e| e.get("line"))
            .and_then(Value::as_u64)
            .map(|v| v as usize),
        end_col: data
            .get("end")
            .and_then(|e| e.get("col"))
            .and_then(Value::as_u64)
            .map(|v| v as usize),
    })
}

pub(super) fn detect_mutual_recursion(
    functions: &mut BTreeMap<String, LlbcFunctionCallsites>,
    unsupported: &mut Vec<UnsupportedCallRecord>,
) {
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (caller, info) in functions.iter() {
        let targets = edges.entry(caller.clone()).or_default();
        for cs in &info.callsites {
            if cs.call_kind == CallKind::ProjectLocal {
                targets.insert(cs.callee_def_path.clone());
            }
        }
    }
    let cycle_nodes = find_cycle_nodes(&edges);
    if !cycle_nodes.is_empty() {
        mark_mutual_recursion_calls(functions, &cycle_nodes, unsupported);
    }
}

fn find_cycle_nodes(edges: &BTreeMap<String, BTreeSet<String>>) -> BTreeSet<String> {
    let mut in_cycle = BTreeSet::new();
    for start in edges.keys() {
        if can_reach(start, start, edges) {
            in_cycle.insert(start.clone());
        }
    }
    in_cycle
}

fn can_reach(start: &str, target: &str, edges: &BTreeMap<String, BTreeSet<String>>) -> bool {
    let mut visited = BTreeSet::new();
    let mut stack: Vec<&str> = edges
        .get(start)
        .map(|s| s.iter().map(String::as_str).collect())
        .unwrap_or_default();
    while let Some(curr) = stack.pop() {
        if curr == target {
            return true;
        }
        if !visited.insert(curr) {
            continue;
        }
        if let Some(nexts) = edges.get(curr) {
            stack.extend(nexts.iter().map(String::as_str));
        }
    }
    false
}

fn mark_mutual_recursion_calls(
    functions: &mut BTreeMap<String, LlbcFunctionCallsites>,
    cycle_nodes: &BTreeSet<String>,
    unsupported: &mut Vec<UnsupportedCallRecord>,
) {
    for (caller, info) in functions.iter_mut() {
        if !cycle_nodes.contains(caller) {
            continue;
        }
        for cs in &mut info.callsites {
            if cs.call_kind == CallKind::ProjectLocal && cycle_nodes.contains(&cs.callee_def_path) {
                cs.call_kind = CallKind::Unsupported {
                    reason: UnsupportedCallReason::MutualRecursion,
                };
                unsupported.push(UnsupportedCallRecord {
                    caller_def_path: caller.clone(),
                    callee_def_path: cs.callee_def_path.clone(),
                    branch_path_signature: cs.branch_path_signature.clone(),
                    reason: UnsupportedCallReason::MutualRecursion,
                    detail: format!(
                        "mutual recursion cycle involving `{caller}` -> `{}`",
                        cs.callee_def_path
                    ),
                    span: cs.span.clone(),
                });
            }
        }
    }
}
