use super::branch_sig::{resolve_switch_branch_decisions, BranchPath};
use super::llbc_classify::{
    classify_call_target, detect_mutual_recursion, eval_operand_origin, eval_rvalue_origin,
    extract_local_index, extract_stmt_span,
};
use super::DEFAULT_ALLOWLISTED_PRIMITIVES;
use crate::diagnostics::SourceSpan;
use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ArgOrigin {
    Param {
        index: usize,
        #[serde(skip_serializing_if = "Option::is_none")]
        name: Option<String>,
    },
    CallResult {
        callee_def_path: String,
        branch_path_signature: String,
        ordinal_in_branch: usize,
    },
    FieldOf {
        base: Box<ArgOrigin>,
        #[serde(skip_serializing_if = "Option::is_none")]
        variant: Option<usize>,
        field: usize,
    },
    Const {
        repr: String,
    },
    BinaryExpr {
        op: String,
        lhs: Box<ArgOrigin>,
        rhs: Box<ArgOrigin>,
    },
    Unknown {
        #[serde(skip_serializing_if = "Option::is_none")]
        local_index: Option<u64>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnsupportedCallReason {
    SelfRecursion,
    MutualRecursion,
    IndirectOrDynamicCall,
    DynamicDispatch,
    EscapingClosure,
    UnmodeledExternalCall,
    UnresolvedCallTarget,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CallKind {
    ProjectLocal,
    AllowlistedPrimitive,
    Unsupported { reason: UnsupportedCallReason },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LlbcRawCallsite {
    pub caller_def_id: u64,
    pub caller_def_path: String,
    pub callee_def_id: Option<u64>,
    pub callee_def_path: String,
    pub call_kind: CallKind,
    pub branch_path_signature: String,
    pub ordinal_in_branch: usize,
    pub arg_origins: Vec<ArgOrigin>,
    pub result_binding: Option<String>,
    pub span: Option<SourceSpan>,
    pub llbc_stmt_id: Option<u64>,
    pub can_panic: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnsupportedCallRecord {
    pub caller_def_path: String,
    pub callee_def_path: String,
    pub branch_path_signature: String,
    pub reason: UnsupportedCallReason,
    pub detail: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LlbcFunctionCallsites {
    pub def_id: u64,
    pub def_path: String,
    pub param_names: Vec<Option<String>>,
    pub callsites: Vec<LlbcRawCallsite>,
    pub has_panic_path: bool,
    pub has_loop: bool,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LlbcCallsiteWalk {
    pub crate_name: String,
    pub functions: BTreeMap<String, LlbcFunctionCallsites>,
    pub unsupported_calls: Vec<UnsupportedCallRecord>,
}

pub(super) struct LlbcTables<'a> {
    pub(super) file_table: BTreeMap<u64, String>,
    pub(super) type_decls: BTreeMap<usize, String>,
    pub(super) fun_names: BTreeMap<usize, (String, bool)>,
    pub(super) const_dedup: BTreeMap<u64, &'a Value>,
    pub(super) span_dedup: BTreeMap<u64, &'a Value>,
    pub(super) allowlist: Vec<String>,
}

/// Parse a Charon `.llbc` file and walk every local function's structured body to extract
/// per-callsite records with normalized `branch_path_signature`s, ordered argument provenance,
/// panic/abort tracking, and fail-closed detection of recursion, indirect/dynamic calls,
/// escaping closures, and unmodeled external calls.
pub fn walk_llbc_callsites(
    llbc_path: &Path,
    expected_crate: &str,
    crate_rel_dir: &str,
    extra_allowlisted_primitives: &[String],
) -> Result<LlbcCallsiteWalk> {
    let raw = fs::read_to_string(llbc_path)
        .with_context(|| format!("failed to read Charon LLBC at {}", llbc_path.display()))?;
    let parsed: Value = serde_json::from_str(&raw)
        .with_context(|| format!("malformed Charon LLBC JSON at {}", llbc_path.display()))?;
    walk_llbc_value(
        &parsed,
        expected_crate,
        crate_rel_dir,
        extra_allowlisted_primitives,
    )
}

pub fn walk_llbc_value(
    parsed: &Value,
    expected_crate: &str,
    crate_rel_dir: &str,
    extra_allowlisted_primitives: &[String],
) -> Result<LlbcCallsiteWalk> {
    validate_llbc_header(parsed, expected_crate)?;
    let translated = parsed
        .get("translated")
        .context("LLBC missing `translated` object")?;
    let tables = build_llbc_tables(translated, crate_rel_dir, extra_allowlisted_primitives);
    let fun_decls = translated
        .get("fun_decls")
        .and_then(Value::as_array)
        .context("LLBC missing `translated.fun_decls`")?;

    let mut functions = BTreeMap::new();
    let mut unsupported_calls = Vec::new();
    for (idx, decl) in fun_decls.iter().enumerate() {
        if decl.is_null() {
            continue;
        }
        if let Some(fn_walk) = walk_single_fun_decl(decl, idx, &tables, &mut unsupported_calls) {
            functions.insert(fn_walk.def_path.clone(), fn_walk);
        }
    }
    detect_mutual_recursion(&mut functions, &mut unsupported_calls);
    Ok(LlbcCallsiteWalk {
        crate_name: expected_crate.to_string(),
        functions,
        unsupported_calls,
    })
}

fn validate_llbc_header(parsed: &Value, expected_crate: &str) -> Result<()> {
    if parsed.get("has_errors").and_then(Value::as_bool) != Some(false) {
        bail!("Charon LLBC reported errors (`has_errors != false`); refusing callsite walk");
    }
    let crate_name = parsed
        .get("translated")
        .and_then(|t| t.get("crate_name"))
        .and_then(Value::as_str)
        .context("LLBC missing `translated.crate_name`")?;
    if crate_name != expected_crate {
        bail!("LLBC crate `{crate_name}` does not match expected `{expected_crate}`");
    }
    Ok(())
}

fn build_llbc_tables<'a>(
    translated: &'a Value,
    crate_rel_dir: &str,
    extra_allowlisted: &[String],
) -> LlbcTables<'a> {
    let file_table = parse_file_table(translated, crate_rel_dir);
    let type_decls = parse_type_names(translated);
    let fun_names = parse_fun_names(translated);
    let mut const_dedup = BTreeMap::new();
    let mut span_dedup = BTreeMap::new();
    collect_dedup_tables(translated, &mut const_dedup, &mut span_dedup);
    let mut allowlist: Vec<String> = DEFAULT_ALLOWLISTED_PRIMITIVES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    allowlist.extend(extra_allowlisted.iter().cloned());
    LlbcTables {
        file_table,
        type_decls,
        fun_names,
        const_dedup,
        span_dedup,
        allowlist,
    }
}

fn parse_file_table(translated: &Value, crate_rel_dir: &str) -> BTreeMap<u64, String> {
    let mut map = BTreeMap::new();
    let prefix = if crate_rel_dir.is_empty() {
        None
    } else {
        Some(format!("{}/", crate_rel_dir.trim_end_matches('/')))
    };
    let Some(files) = translated.get("files").and_then(Value::as_array) else {
        return map;
    };
    for f in files {
        let Some(id) = f.get("id").and_then(Value::as_u64) else {
            continue;
        };
        if let Some(raw) = f
            .get("name")
            .and_then(|n| n.get("Local"))
            .and_then(Value::as_str)
        {
            let norm = raw.replace('\\', "/");
            let rel = match &prefix {
                Some(p) => norm.strip_prefix(p).unwrap_or(&norm).to_string(),
                None => norm,
            };
            map.insert(id, rel);
        }
    }
    map
}

fn parse_type_names(translated: &Value) -> BTreeMap<usize, String> {
    let mut map = BTreeMap::new();
    let Some(decls) = translated.get("type_decls").and_then(Value::as_array) else {
        return map;
    };
    for (idx, td) in decls.iter().enumerate() {
        if let Some(path) = extract_item_ident_path(td) {
            map.insert(idx, path);
        }
    }
    map
}

fn parse_fun_names(translated: &Value) -> BTreeMap<usize, (String, bool)> {
    let mut map = BTreeMap::new();
    let Some(decls) = translated.get("fun_decls").and_then(Value::as_array) else {
        return map;
    };
    for (idx, fd) in decls.iter().enumerate() {
        let is_local = fd
            .get("item_meta")
            .and_then(|m| m.get("is_local"))
            .and_then(Value::as_bool)
            .unwrap_or(false);
        if let Some(path) = extract_item_ident_path(fd) {
            map.insert(idx, (path, is_local));
        }
    }
    map
}

fn extract_item_ident_path(decl: &Value) -> Option<String> {
    let elems = decl
        .get("item_meta")
        .and_then(|m| m.get("name"))
        .and_then(Value::as_array)?;
    let parts: Vec<&str> = elems
        .iter()
        .filter_map(|e| {
            e.get("Ident")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
                .and_then(Value::as_str)
        })
        .collect();
    (!parts.is_empty()).then(|| parts.join("::"))
}

fn collect_dedup_tables<'a>(
    val: &'a Value,
    const_dedup: &mut BTreeMap<u64, &'a Value>,
    span_dedup: &mut BTreeMap<u64, &'a Value>,
) {
    match val {
        Value::Object(map) => {
            if let Some(arr) = map.get("Value").and_then(Value::as_array) {
                record_dedup_value_pair(arr, const_dedup, span_dedup);
            }
            for child in map.values() {
                collect_dedup_tables(child, const_dedup, span_dedup);
            }
        }
        Value::Array(items) => {
            for child in items {
                collect_dedup_tables(child, const_dedup, span_dedup);
            }
        }
        _ => {}
    }
}

fn record_dedup_value_pair<'a>(
    arr: &'a [Value],
    const_dedup: &mut BTreeMap<u64, &'a Value>,
    span_dedup: &mut BTreeMap<u64, &'a Value>,
) {
    if arr.len() != 2 {
        return;
    }
    let Some(id) = arr[0].as_u64() else {
        return;
    };
    let payload = &arr[1];
    if payload.get("data").and_then(|d| d.get("file_id")).is_some() {
        span_dedup.insert(id, payload);
    } else if payload.is_array() {
        const_dedup.insert(id, payload);
    }
}

struct FnWalkState<'a> {
    caller_def_id: u64,
    caller_def_path: String,
    tables: &'a LlbcTables<'a>,
    local_names: BTreeMap<u64, Option<String>>,
    ordinals: BTreeMap<(String, String), usize>,
    callsites: Vec<LlbcRawCallsite>,
    unsupported: &'a mut Vec<UnsupportedCallRecord>,
    has_panic_path: bool,
    has_loop: bool,
}

fn walk_single_fun_decl(
    decl: &Value,
    idx: usize,
    tables: &LlbcTables<'_>,
    unsupported: &mut Vec<UnsupportedCallRecord>,
) -> Option<LlbcFunctionCallsites> {
    let is_local = decl
        .get("item_meta")
        .and_then(|m| m.get("is_local"))
        .and_then(Value::as_bool)?;
    if !is_local {
        return None;
    }
    let def_path = extract_item_ident_path(decl)?;
    let structured = decl.get("body").and_then(|b| b.get("Structured"))?;
    let init = init_locals_and_params(decl, structured);

    let mut state = FnWalkState {
        caller_def_id: idx as u64,
        caller_def_path: def_path.clone(),
        tables,
        local_names: init.local_names,
        ordinals: BTreeMap::new(),
        callsites: Vec::new(),
        unsupported,
        has_panic_path: false,
        has_loop: false,
    };

    if let Some(body) = structured.get("body") {
        let mut pstate = PathState {
            origins: init.initial_origins,
            has_panic: false,
        };
        let _ = walk_block(body, &BranchPath::root(), &mut pstate, &mut state);
    }

    Some(LlbcFunctionCallsites {
        def_id: idx as u64,
        def_path,
        param_names: init.param_names,
        callsites: state.callsites,
        has_panic_path: state.has_panic_path,
        has_loop: state.has_loop,
    })
}

struct InitialLocals {
    local_names: BTreeMap<u64, Option<String>>,
    param_names: Vec<Option<String>>,
    initial_origins: BTreeMap<u64, ArgOrigin>,
}

fn init_locals_and_params(decl: &Value, structured: &Value) -> InitialLocals {
    let arg_count = structured
        .get("locals")
        .and_then(|l| l.get("arg_count"))
        .and_then(Value::as_u64)
        .or_else(|| {
            decl.get("signature")
                .and_then(|s| s.get("inputs"))
                .and_then(Value::as_array)
                .map(|a| a.len() as u64)
        })
        .unwrap_or(0) as usize;

    let mut local_names = BTreeMap::new();
    if let Some(locals) = structured
        .get("locals")
        .and_then(|l| l.get("locals"))
        .and_then(Value::as_array)
    {
        for loc in locals {
            if let Some(idx) = loc.get("index").and_then(Value::as_u64) {
                let name = loc.get("name").and_then(Value::as_str).map(str::to_string);
                local_names.insert(idx, name);
            }
        }
    }

    let mut param_names = Vec::with_capacity(arg_count);
    let mut origins = BTreeMap::new();
    for p in 0..arg_count {
        let loc_idx = (p + 1) as u64;
        let pname = local_names.get(&loc_idx).cloned().flatten();
        param_names.push(pname.clone());
        origins.insert(
            loc_idx,
            ArgOrigin::Param {
                index: p,
                name: pname,
            },
        );
    }
    InitialLocals {
        local_names,
        param_names,
        initial_origins: origins,
    }
}

#[derive(Clone)]
struct PathState {
    origins: BTreeMap<u64, ArgOrigin>,
    has_panic: bool,
}

fn walk_block(
    block: &Value,
    path: &BranchPath,
    pstate: &mut PathState,
    state: &mut FnWalkState<'_>,
) -> bool {
    let Some(stmts) = block.get("statements").and_then(Value::as_array) else {
        return false;
    };
    let mut cur_path = path.clone();
    for stmt in stmts {
        if walk_statement(stmt, &mut cur_path, pstate, state) {
            return true;
        }
    }
    false
}

fn walk_statement(
    stmt: &Value,
    cur_path: &mut BranchPath,
    pstate: &mut PathState,
    state: &mut FnWalkState<'_>,
) -> bool {
    let Some(kind) = stmt.get("kind") else {
        return false;
    };
    if let Some(s) = kind.as_str() {
        return handle_str_stmt(s, pstate, state);
    }
    let Some(obj) = kind.as_object() else {
        return false;
    };
    if let Some(assign) = obj.get("Assign").and_then(Value::as_array) {
        handle_assign(assign, cur_path, pstate, state);
        return false;
    }
    if let Some(call_obj) = obj.get("Call") {
        handle_call_stmt(stmt, call_obj, cur_path, pstate, state);
        return false;
    }
    if let Some(sw) = obj.get("Switch") {
        return handle_switch_stmt(sw, cur_path, pstate, state);
    }
    handle_misc_stmt(obj, cur_path, pstate, state)
}

fn handle_str_stmt(s: &str, pstate: &mut PathState, state: &mut FnWalkState<'_>) -> bool {
    if s == "Abort" {
        pstate.has_panic = true;
        state.has_panic_path = true;
        return true;
    }
    s == "Return"
}

fn handle_misc_stmt(
    obj: &serde_json::Map<String, Value>,
    cur_path: &BranchPath,
    pstate: &mut PathState,
    state: &mut FnWalkState<'_>,
) -> bool {
    if obj.contains_key("Abort") {
        pstate.has_panic = true;
        state.has_panic_path = true;
        return true;
    }
    if obj.contains_key("Assert") {
        pstate.has_panic = true;
        state.has_panic_path = true;
        return false;
    }
    if let Some(loop_body) = obj.get("Loop") {
        state.has_loop = true;
        let _ = walk_block(loop_body, cur_path, pstate, state);
    }
    false
}

fn handle_switch_stmt(
    sw: &Value,
    cur_path: &mut BranchPath,
    pstate: &mut PathState,
    state: &mut FnWalkState<'_>,
) -> bool {
    let Some(branches) = sw.get("branches").and_then(Value::as_array) else {
        return false;
    };
    let decisions = sw
        .get("data")
        .map(|d| {
            resolve_switch_branch_decisions(
                d,
                branches.len(),
                &state.tables.const_dedup,
                &state.tables.type_decls,
            )
        })
        .unwrap_or_default();

    let mut falling_through: Vec<(BranchPath, PathState)> = Vec::new();
    for (idx, br) in branches.iter().enumerate() {
        let dec = decisions
            .get(idx)
            .cloned()
            .unwrap_or(super::branch_sig::BranchDecision::Otherwise);
        let br_path = cur_path.push(dec);
        let mut br_pstate = pstate.clone();
        let terminated = walk_block(br, &br_path, &mut br_pstate, state);
        if !terminated {
            falling_through.push((br_path, br_pstate));
        }
    }

    if falling_through.is_empty() {
        return true;
    }
    if falling_through.len() == 1 {
        let (ft_path, ft_pstate) = falling_through.remove(0);
        *cur_path = ft_path;
        *pstate = ft_pstate;
    } else if falling_through.iter().any(|(_, ps)| ps.has_panic) {
        pstate.has_panic = true;
    }
    false
}

fn handle_assign(
    assign: &[Value],
    cur_path: &BranchPath,
    pstate: &mut PathState,
    state: &mut FnWalkState<'_>,
) {
    if assign.len() != 2 {
        return;
    }
    let Some(dst_local) = extract_local_index(&assign[0]) else {
        return;
    };
    let rhs = &assign[1];
    if rhs_has_panic_op(rhs) {
        pstate.has_panic = true;
        state.has_panic_path = true;
    }
    if rhs_creates_closure(rhs) {
        state.unsupported.push(UnsupportedCallRecord {
            caller_def_path: state.caller_def_path.clone(),
            callee_def_path: "<closure>".to_string(),
            branch_path_signature: cur_path.signature(),
            reason: UnsupportedCallReason::EscapingClosure,
            detail: "closure construction detected inside verified function".to_string(),
            span: None,
        });
    }
    let origin = eval_rvalue_origin(rhs, &pstate.origins, &state.tables.const_dedup);
    pstate.origins.insert(dst_local, origin);
}

fn rhs_has_panic_op(rhs: &Value) -> bool {
    let Some(bin) = rhs.get("BinaryOp").and_then(Value::as_array) else {
        return false;
    };
    let Some(op_obj) = bin.first().and_then(Value::as_object) else {
        return false;
    };
    op_obj.values().any(|v| v.as_str() == Some("Panic"))
}

fn rhs_creates_closure(rhs: &Value) -> bool {
    rhs.get("Aggregate")
        .and_then(Value::as_array)
        .and_then(|a| a.first())
        .and_then(Value::as_object)
        .is_some_and(|o| o.contains_key("Closure"))
}

fn handle_call_stmt(
    stmt: &Value,
    call_obj: &Value,
    cur_path: &BranchPath,
    pstate: &mut PathState,
    state: &mut FnWalkState<'_>,
) {
    let call_inner = call_obj.get("call").unwrap_or(call_obj);
    let func_val = call_inner.get("func");
    let branch_sig = cur_path.signature();
    let span = extract_stmt_span(stmt.get("span"), state.tables);
    let (callee_def_id, callee_def_path, call_kind) =
        classify_call_target(func_val, state.caller_def_id, state.tables);

    let arg_origins =
        collect_call_arg_origins(call_inner, &pstate.origins, &state.tables.const_dedup);
    let ordinal = next_branch_ordinal(&mut state.ordinals, &branch_sig, &callee_def_path);
    let dest_local = call_obj.get("dest").and_then(extract_local_index);
    let result_binding = dest_local.and_then(|id| state.local_names.get(&id).cloned().flatten());

    if let Some(dst) = dest_local {
        pstate.origins.insert(
            dst,
            ArgOrigin::CallResult {
                callee_def_path: callee_def_path.clone(),
                branch_path_signature: branch_sig.clone(),
                ordinal_in_branch: ordinal,
            },
        );
    }

    if let CallKind::Unsupported { reason } = call_kind {
        state.unsupported.push(UnsupportedCallRecord {
            caller_def_path: state.caller_def_path.clone(),
            callee_def_path: callee_def_path.clone(),
            branch_path_signature: branch_sig.clone(),
            reason,
            detail: format!(
                "unsupported call from `{}` to `{callee_def_path}`",
                state.caller_def_path
            ),
            span: span.clone(),
        });
    }

    state.callsites.push(LlbcRawCallsite {
        caller_def_id: state.caller_def_id,
        caller_def_path: state.caller_def_path.clone(),
        callee_def_id,
        callee_def_path,
        call_kind,
        branch_path_signature: branch_sig,
        ordinal_in_branch: ordinal,
        arg_origins,
        result_binding,
        span,
        llbc_stmt_id: stmt.get("id").and_then(Value::as_u64),
        can_panic: pstate.has_panic,
    });
}

fn collect_call_arg_origins(
    call_inner: &Value,
    origins: &BTreeMap<u64, ArgOrigin>,
    const_dedup: &BTreeMap<u64, &Value>,
) -> Vec<ArgOrigin> {
    call_inner
        .get("args")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .map(|a| eval_operand_origin(a, origins, const_dedup))
                .collect()
        })
        .unwrap_or_default()
}

fn next_branch_ordinal(
    ordinals: &mut BTreeMap<(String, String), usize>,
    branch_sig: &str,
    callee_def_path: &str,
) -> usize {
    let key = (branch_sig.to_string(), callee_def_path.to_string());
    let entry = ordinals.entry(key).or_insert(0);
    let current = *entry;
    *entry += 1;
    current
}
