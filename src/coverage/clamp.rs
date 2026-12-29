use super::*;

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct NativeClampCallSite {
    pub caller: String,
    pub scalar_type: String,
    pub target_fun_path: String,
    pub trait_path: String,
    pub arity: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub file: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub col: Option<usize>,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct NativeClampAuditReport {
    pub enabled: bool,
    pub adapter_id: String,
    pub adapter_sha256: String,
    pub llbc_verified: bool,
    pub verified_scalars: Vec<String>,
    pub verified_calls: Vec<NativeClampCallSite>,
    #[serde(default)]
    pub rejected_calls: Vec<String>,
}

pub(super) struct ClampLlbcCtx<'a> {
    pub(super) file_table: BTreeMap<u64, String>,
    pub(super) ty_dedup: BTreeMap<u64, &'a Value>,
    pub(super) trait_ref_dedup: BTreeMap<u64, &'a Value>,
    pub(super) type_decls: BTreeMap<usize, String>,
    pub(super) trait_decls_meta: BTreeMap<usize, LlbcTraitDeclMeta>,
    pub(super) trait_impls_meta: BTreeMap<usize, LlbcTraitImplMeta>,
    pub(super) fun_decls: &'a [Value],
    pub(super) global_decls: &'a [Value],
    pub(super) trait_decls: &'a [Value],
    pub(super) trait_impls: &'a [Value],
}

/// Strictly inspect Charon `.llbc` to verify that every `clamp` / `core::cmp::Ord::clamp` call in
/// local crate functions is a direct static call to built-in `i64` or `u32` `core::cmp::Ord::clamp`
/// with exact 3-argument `(Self, Self, Self) -> Self` signature and zero generics/shadowing/custom
/// `Ord` impls. Fails closed if any disallowed clamp call exists or zero verified calls exist.
pub fn verify_llbc_native_clamp_calls(
    isolated_crate_dir: &Path,
    crate_ident: &str,
) -> Result<NativeClampAuditReport> {
    let llbc_path = find_llbc_file(isolated_crate_dir, crate_ident)?;
    let raw = fs::read_to_string(&llbc_path)
        .with_context(|| format!("failed to read Charon LLBC {}", llbc_path.display()))?;
    let parsed: Value = serde_json::from_str(&raw)
        .with_context(|| format!("malformed Charon LLBC JSON at {}", llbc_path.display()))?;
    verify_llbc_native_clamp_json(&parsed, crate_ident, &llbc_path)
}

/// Strictly inspect Charon `.llbc` across ALL crates merged into the same `Model.lean` (workspace
/// normal path dependencies + target crate) and aggregate verified call sites & rejections
/// fail-closed. Any crate with a disallowed clamp call or unreadable LLBC fails the entire model.
pub fn verify_llbc_native_clamp_calls_for_crates(
    crates: &[(&str, &Path, &str)],
) -> Result<NativeClampAuditReport> {
    let multi = crates.len() > 1;
    let mut all_verified = Vec::new();
    let mut all_rejected = Vec::new();
    for &(pkg_name, dir, crate_ident) in crates {
        let rep = verify_llbc_native_clamp_calls(dir, crate_ident).with_context(|| {
            format!("native_clamp_adapter LLBC audit failed for crate `{pkg_name}`")
        })?;
        all_verified.extend(rep.verified_calls);
        for rej in rep.rejected_calls {
            if multi {
                all_rejected.push(format!("[crate {pkg_name}] {rej}"));
            } else {
                all_rejected.push(rej);
            }
        }
    }
    let scalars: BTreeSet<String> = all_verified.iter().map(|c| c.scalar_type.clone()).collect();
    let verified_scalars: Vec<String> = scalars.into_iter().collect();
    let llbc_verified = all_rejected.is_empty() && !all_verified.is_empty();
    Ok(NativeClampAuditReport {
        enabled: true,
        adapter_id: NATIVE_CLAMP_ADAPTER_ID.to_string(),
        adapter_sha256: native_clamp_adapter_sha256(),
        llbc_verified,
        verified_scalars,
        verified_calls: all_verified,
        rejected_calls: all_rejected,
    })
}

pub fn verify_llbc_native_clamp_json(
    parsed: &Value,
    crate_ident: &str,
    llbc_path: &Path,
) -> Result<NativeClampAuditReport> {
    validate_llbc_envelope(parsed, crate_ident, llbc_path)?;
    let translated = parsed
        .get("translated")
        .context("LLBC missing `translated` object")?;
    let mut verified_calls = Vec::new();
    let mut rejected_calls = Vec::new();
    let ctx = build_clamp_llbc_ctx(translated, llbc_path, &mut rejected_calls)?;
    let mut visited_funs = BTreeSet::new();

    for (idx, decl) in ctx.fun_decls.iter().enumerate() {
        if !classify_llbc_decl_locality(decl, "fun_decls", idx, &mut rejected_calls) {
            continue;
        }
        visited_funs.insert(idx);
        audit_fun_decl_body(decl, &ctx, &mut verified_calls, &mut rejected_calls);
    }
    audit_local_global_decls(
        &ctx,
        &mut visited_funs,
        &mut verified_calls,
        &mut rejected_calls,
    );

    let mut scalars: BTreeSet<String> = verified_calls
        .iter()
        .map(|c| c.scalar_type.clone())
        .collect();
    let verified_scalars: Vec<String> = std::mem::take(&mut scalars).into_iter().collect();
    let llbc_verified = rejected_calls.is_empty() && !verified_calls.is_empty();

    Ok(NativeClampAuditReport {
        enabled: true,
        adapter_id: NATIVE_CLAMP_ADAPTER_ID.to_string(),
        adapter_sha256: native_clamp_adapter_sha256(),
        llbc_verified,
        verified_scalars,
        verified_calls,
        rejected_calls,
    })
}

pub(super) fn audit_fun_decl_body(
    decl: &Value,
    ctx: &ClampLlbcCtx<'_>,
    verified: &mut Vec<NativeClampCallSite>,
    rejected: &mut Vec<String>,
) {
    let caller = format_llbc_fun_display_name(decl);
    if let Some(body) = decl.get("body") {
        let fallback_span = decl.get("item_meta").and_then(|m| m.get("span"));
        walk_body_for_clamp_calls(body, &caller, fallback_span, ctx, verified, rejected);
    }
}

pub(super) fn audit_local_global_decls(
    ctx: &ClampLlbcCtx<'_>,
    visited_funs: &mut BTreeSet<usize>,
    verified: &mut Vec<NativeClampCallSite>,
    rejected: &mut Vec<String>,
) {
    for (idx, gd) in ctx.global_decls.iter().enumerate() {
        if !classify_llbc_decl_locality(gd, "global_decls", idx, rejected) {
            continue;
        }
        let gname = format_llbc_fun_display_name(gd);
        let fallback_span = gd.get("item_meta").and_then(|m| m.get("span"));
        if let Some(val) = gd.get("value") {
            walk_body_for_clamp_calls(val, &gname, fallback_span, ctx, verified, rejected);
        }
        if let Some(body) = gd.get("body") {
            walk_body_for_clamp_calls(body, &gname, fallback_span, ctx, verified, rejected);
        }
        audit_global_init_fun(gd, &gname, ctx, visited_funs, verified, rejected);
    }
}

pub(super) fn audit_global_init_fun(
    gd: &Value,
    gname: &str,
    ctx: &ClampLlbcCtx<'_>,
    visited_funs: &mut BTreeSet<usize>,
    verified: &mut Vec<NativeClampCallSite>,
    rejected: &mut Vec<String>,
) {
    let Some(init_val) = gd.get("init").filter(|v| !v.is_null()) else {
        return;
    };
    let Some(fid) = init_val.as_u64().map(|v| v as usize) else {
        rejected.push(format!(
            "local global `{gname}` has malformed non-integer `init` field"
        ));
        return;
    };
    let Some(fdecl) = ctx.fun_decls.get(fid).filter(|d| !d.is_null()) else {
        rejected.push(format!(
            "local global `{gname}` references unresolved init fun_decl[{fid}]"
        ));
        return;
    };
    if visited_funs.insert(fid) {
        audit_fun_decl_body(fdecl, ctx, verified, rejected);
    }
}

pub(super) fn build_clamp_llbc_ctx<'a>(
    translated: &'a Value,
    llbc_path: &Path,
    rejected: &mut Vec<String>,
) -> Result<ClampLlbcCtx<'a>> {
    let file_table = parse_llbc_file_table(translated)?;
    let mut ty_dedup = BTreeMap::new();
    collect_llbc_type_dedup_values(translated, &mut ty_dedup);
    let mut trait_ref_dedup = BTreeMap::new();
    collect_llbc_trait_ref_dedup_values(translated, &mut trait_ref_dedup);
    let _ = optional_llbc_table_slice(translated, "type_decls", rejected);
    let type_decls = parse_llbc_type_decls(translated);
    let trait_decls_meta = parse_llbc_trait_decls(translated);
    let fun_decls = translated
        .get("fun_decls")
        .and_then(Value::as_array)
        .with_context(|| {
            format!(
                "LLBC {} missing `translated.fun_decls`",
                llbc_path.display()
            )
        })?;
    let fun_method_names = parse_llbc_fun_method_names(fun_decls);
    let trait_impls_meta = parse_llbc_trait_impls(
        translated,
        &ty_dedup,
        &type_decls,
        &trait_decls_meta,
        &fun_method_names,
    );
    let global_decls = optional_llbc_table_slice(translated, "global_decls", rejected);
    let trait_decls = optional_llbc_table_slice(translated, "trait_decls", rejected);
    let trait_impls = optional_llbc_table_slice(translated, "trait_impls", rejected);
    Ok(ClampLlbcCtx {
        file_table,
        ty_dedup,
        trait_ref_dedup,
        type_decls,
        trait_decls_meta,
        trait_impls_meta,
        fun_decls,
        global_decls,
        trait_decls,
        trait_impls,
    })
}

pub(super) fn optional_llbc_table_slice<'a>(
    translated: &'a Value,
    key: &str,
    rejected: &mut Vec<String>,
) -> &'a [Value] {
    match translated.get(key) {
        None => &[],
        Some(val) => match val.as_array() {
            Some(arr) => arr.as_slice(),
            None => {
                rejected.push(format!(
                    "LLBC `translated.{key}` is present but not a JSON array (failing closed under native_clamp_adapter)"
                ));
                &[]
            }
        },
    }
}

fn try_insert_trait_ref_dedup<'a>(
    map: &'a serde_json::Map<String, Value>,
    out: &mut BTreeMap<u64, &'a Value>,
) {
    let Some(arr) = map.get("Value").and_then(Value::as_array) else {
        return;
    };
    if arr.len() != 2 {
        return;
    }
    let Some(id) = arr[0].as_u64() else {
        return;
    };
    if arr[1].get("kind").is_some() && arr[1].get("trait_decl_ref").is_some() {
        out.insert(id, &arr[1]);
    }
}

pub(super) fn collect_llbc_trait_ref_dedup_values<'a>(
    val: &'a Value,
    out: &mut BTreeMap<u64, &'a Value>,
) {
    match val {
        Value::Object(map) => {
            try_insert_trait_ref_dedup(map, out);
            for child in map.values() {
                collect_llbc_trait_ref_dedup_values(child, out);
            }
        }
        Value::Array(items) => {
            for child in items {
                collect_llbc_trait_ref_dedup_values(child, out);
            }
        }
        _ => {}
    }
}

pub(super) fn classify_llbc_decl_locality(
    decl: &Value,
    table: &str,
    idx: usize,
    rejected: &mut Vec<String>,
) -> bool {
    if decl.is_null() {
        return false;
    }
    if !decl.is_object() {
        rejected.push(format!(
            "LLBC `{table}[{idx}]` is malformed non-object entry (failing closed under native_clamp_adapter)"
        ));
        return false;
    }
    let Some(item_meta) = decl.get("item_meta").and_then(Value::as_object) else {
        rejected.push(format!(
            "LLBC `{table}[{idx}]` is missing object `item_meta` (failing closed under native_clamp_adapter)"
        ));
        return false;
    };
    match item_meta.get("is_local").and_then(Value::as_bool) {
        Some(true) => true,
        Some(false) => false,
        None => {
            rejected.push(format!(
                "LLBC `{table}[{idx}]` is missing boolean `item_meta.is_local` (failing closed under native_clamp_adapter)"
            ));
            false
        }
    }
}

pub(super) fn format_llbc_fun_display_name(decl: &Value) -> String {
    let Some(elems) = decl
        .get("item_meta")
        .and_then(|m| m.get("name"))
        .and_then(Value::as_array)
    else {
        return "<unknown>".to_string();
    };
    let parts = collect_llbc_ident_parts(elems);
    if parts.is_empty() {
        "<unknown>".to_string()
    } else {
        parts.join("::")
    }
}

pub(super) fn walk_body_for_clamp_calls(
    val: &Value,
    caller: &str,
    enclosing_span: Option<&Value>,
    ctx: &ClampLlbcCtx<'_>,
    verified: &mut Vec<NativeClampCallSite>,
    rejected: &mut Vec<String>,
) {
    match val {
        Value::Object(map) => {
            let active_span = map.get("span").or(enclosing_span);
            if let Some(call_wrap) = map.get("Call") {
                audit_llbc_call_node(call_wrap, caller, active_span, ctx, verified, rejected);
                recurse_call_children_without_func(
                    call_wrap,
                    caller,
                    active_span,
                    ctx,
                    verified,
                    rejected,
                );
                return;
            }
            if let Some(regular) = map.get("Regular") {
                audit_non_call_clamp_ref(regular, caller, ctx, rejected);
            }
            if let Some(fn_def) = map.get("FnDef") {
                audit_fn_def_clamp_ref(fn_def, caller, ctx, rejected);
            }
            for child in map.values() {
                walk_body_for_clamp_calls(child, caller, active_span, ctx, verified, rejected);
            }
        }
        Value::Array(items) => {
            for child in items {
                walk_body_for_clamp_calls(child, caller, enclosing_span, ctx, verified, rejected);
            }
        }
        _ => {}
    }
}

pub(super) fn recurse_call_children_without_func(
    call_wrap: &Value,
    caller: &str,
    active_span: Option<&Value>,
    ctx: &ClampLlbcCtx<'_>,
    verified: &mut Vec<NativeClampCallSite>,
    rejected: &mut Vec<String>,
) {
    if let Some(arr) = call_wrap.as_array() {
        for item in arr.iter().skip(1) {
            walk_body_for_clamp_calls(item, caller, active_span, ctx, verified, rejected);
        }
        return;
    }
    if let Some(args) = call_wrap.get("call").and_then(|c| c.get("args")) {
        walk_body_for_clamp_calls(args, caller, active_span, ctx, verified, rejected);
    }
    if let Some(dest) = call_wrap.get("dest") {
        walk_body_for_clamp_calls(dest, caller, active_span, ctx, verified, rejected);
    }
    if let Some(on_unwind) = call_wrap.get("on_unwind") {
        walk_body_for_clamp_calls(on_unwind, caller, active_span, ctx, verified, rejected);
    }
}

pub(super) fn audit_llbc_call_node(
    call_wrap: &Value,
    caller: &str,
    span: Option<&Value>,
    ctx: &ClampLlbcCtx<'_>,
    verified: &mut Vec<NativeClampCallSite>,
    rejected: &mut Vec<String>,
) {
    if let Some(arr) = call_wrap.as_array() {
        audit_const_expr_call_node(arr, caller, ctx, rejected);
        return;
    }
    let Some(call_obj) = call_wrap.get("call") else {
        rejected.push(format!(
            "caller `{caller}` contains malformed `Call` node missing `call`"
        ));
        return;
    };
    let Some(func) = call_obj.get("func") else {
        rejected.push(format!(
            "caller `{caller}` contains malformed `Call` node missing `func`"
        ));
        return;
    };
    if func.get("Dynamic").is_some() {
        rejected.push(format!(
            "caller `{caller}` performs dynamic/function-pointer call (forbidden under native_clamp_adapter)"
        ));
        return;
    }
    let Some(regular) = func.get("Regular") else {
        rejected.push(format!(
            "caller `{caller}` invokes unsupported non-`Regular` call form `{func}` (failing closed under native_clamp_adapter)"
        ));
        return;
    };
    audit_regular_call_kind(
        &RegularClampCall {
            call_wrap,
            call_obj,
            regular,
            caller,
            span,
            ctx,
        },
        verified,
        rejected,
    );
}

pub(super) struct RegularClampCall<'a> {
    pub(super) call_wrap: &'a Value,
    pub(super) call_obj: &'a Value,
    pub(super) regular: &'a Value,
    pub(super) caller: &'a str,
    pub(super) span: Option<&'a Value>,
    pub(super) ctx: &'a ClampLlbcCtx<'a>,
}

pub(super) fn audit_regular_call_kind(
    call: &RegularClampCall<'_>,
    verified: &mut Vec<NativeClampCallSite>,
    rejected: &mut Vec<String>,
) {
    let caller = call.caller;
    let ctx = call.ctx;
    let Some(kind) = call.regular.get("kind") else {
        rejected.push(format!(
            "caller `{caller}` `Regular` call is missing `kind`"
        ));
        return;
    };
    if let Some(fun_val) = kind.get("Fun") {
        match fun_val.as_u64() {
            Some(tid) => audit_regular_fun_clamp_call(call, tid as usize, verified, rejected),
            None => rejected.push(format!(
                "caller `{caller}` `Regular.kind.Fun` has non-integer target `{fun_val}`"
            )),
        }
        return;
    }
    if let Some(tr) = kind.get("Trait").and_then(Value::as_array) {
        audit_trait_dispatch_clamp_call(tr, caller, ctx, rejected);
        return;
    }
    if let Some(tm) = kind.get("TraitMethod").and_then(Value::as_array) {
        audit_trait_dispatch_clamp_call(tm, caller, ctx, rejected);
        return;
    }
    if kind.get("Builtin").is_none() {
        rejected.push(format!(
            "caller `{caller}` invokes unsupported `Regular.kind` `{kind}` (failing closed under native_clamp_adapter)"
        ));
    }
}

pub(super) fn audit_const_expr_call_node(
    arr: &[Value],
    caller: &str,
    ctx: &ClampLlbcCtx<'_>,
    rejected: &mut Vec<String>,
) {
    let Some(callee) = arr.first() else {
        rejected.push(format!("caller `{caller}` has empty constant `Call` node"));
        return;
    };
    let Some(kind) = callee.get("kind") else {
        rejected.push(format!(
            "caller `{caller}` constant expression `Call` callee is missing `kind` (failing closed under native_clamp_adapter)"
        ));
        return;
    };
    audit_non_call_kind(kind, caller, "constant expression call", ctx, rejected);
}

pub(super) fn audit_non_call_clamp_ref(
    regular: &Value,
    caller: &str,
    ctx: &ClampLlbcCtx<'_>,
    rejected: &mut Vec<String>,
) {
    let Some(kind) = regular.get("kind") else {
        rejected.push(format!(
            "caller `{caller}` indirect/non-call `Regular` reference is missing `kind` (failing closed under native_clamp_adapter)"
        ));
        return;
    };
    audit_non_call_kind(kind, caller, "indirect/non-call reference", ctx, rejected);
}

pub(super) fn audit_fn_def_clamp_ref(
    fn_def: &Value,
    caller: &str,
    ctx: &ClampLlbcCtx<'_>,
    rejected: &mut Vec<String>,
) {
    let mut inspected = false;
    if let Some(kind) = fn_def.get("kind") {
        inspected = true;
        audit_non_call_kind(
            kind,
            caller,
            "FnDef/function-pointer reference",
            ctx,
            rejected,
        );
    }
    if let Some(skip_binder) = fn_def.get("skip_binder") {
        inspected = true;
        match skip_binder.get("kind") {
            Some(kind) => audit_non_call_kind(
                kind,
                caller,
                "FnDef/function-pointer reference",
                ctx,
                rejected,
            ),
            None => rejected.push(format!(
                "caller `{caller}` `FnDef.skip_binder` is missing `kind` (failing closed under native_clamp_adapter)"
            )),
        }
    }
    if !inspected {
        rejected.push(format!(
            "caller `{caller}` `FnDef` node is missing both `kind` and `skip_binder.kind` (failing closed under native_clamp_adapter)"
        ));
    }
}

pub(super) fn audit_non_call_kind(
    kind: &Value,
    caller: &str,
    label: &str,
    ctx: &ClampLlbcCtx<'_>,
    rejected: &mut Vec<String>,
) {
    if let Some(fun_val) = kind.get("Fun") {
        audit_non_call_fun_target(fun_val, caller, label, ctx, rejected);
        return;
    }
    if let Some(tr_val) = kind.get("Trait") {
        match tr_val.as_array() {
            Some(tr) => audit_trait_dispatch_clamp_call(tr, caller, ctx, rejected),
            None => rejected.push(format!(
                "caller `{caller}` {label} has malformed non-array `Trait` payload `{tr_val}`"
            )),
        }
        return;
    }
    if let Some(tm_val) = kind.get("TraitMethod") {
        match tm_val.as_array() {
            Some(tm) => audit_trait_dispatch_clamp_call(tm, caller, ctx, rejected),
            None => rejected.push(format!(
                "caller `{caller}` {label} has malformed non-array `TraitMethod` payload `{tm_val}`"
            )),
        }
        return;
    }
    if kind.get("Builtin").is_none() {
        rejected.push(format!(
            "caller `{caller}` {label} has unsupported/unknown `kind` `{kind}` (failing closed under native_clamp_adapter)"
        ));
    }
}

pub(super) fn audit_non_call_fun_target(
    fun_val: &Value,
    caller: &str,
    label: &str,
    ctx: &ClampLlbcCtx<'_>,
    rejected: &mut Vec<String>,
) {
    let Some(tid) = fun_val.as_u64().map(|v| v as usize) else {
        rejected.push(format!(
            "caller `{caller}` {label} has non-integer `Fun` target `{fun_val}`"
        ));
        return;
    };
    let Some(target) = ctx.fun_decls.get(tid).filter(|d| !d.is_null()) else {
        rejected.push(format!(
            "caller `{caller}` {label} targets unresolved/null fun_decl[{tid}]"
        ));
        return;
    };
    if is_clamp_fun_decl(target, ctx) {
        rejected.push(format!(
            "caller `{caller}` has {label} to `{}` (only direct static i64/u32 core::cmp::Ord::clamp calls are permitted)",
            format_llbc_fun_display_name(target)
        ));
    }
}

pub(super) fn audit_regular_fun_clamp_call(
    call: &RegularClampCall<'_>,
    tid: usize,
    verified: &mut Vec<NativeClampCallSite>,
    rejected: &mut Vec<String>,
) {
    let caller = call.caller;
    let ctx = call.ctx;
    let Some(target) = ctx.fun_decls.get(tid).filter(|d| !d.is_null()) else {
        rejected.push(format!(
            "caller `{caller}` invokes unresolved/null fun_decl[{tid}] (failing closed under native_clamp_adapter)"
        ));
        return;
    };
    if !is_clamp_fun_decl(target, ctx) {
        return;
    }
    match verify_static_builtin_ord_clamp_call(call, target, tid) {
        Ok(site) => verified.push(site),
        Err(reason) => rejected.push(reason),
    }
}

pub(super) fn is_clamp_fun_decl(target: &Value, ctx: &ClampLlbcCtx<'_>) -> bool {
    let last_ident = target
        .get("item_meta")
        .and_then(|m| m.get("name"))
        .and_then(Value::as_array)
        .and_then(|elems| collect_llbc_ident_parts(elems).pop());
    if last_ident.as_deref() == Some("clamp") {
        return true;
    }
    let Some(src) = target.get("src") else {
        return false;
    };
    let (td_id, item_id) = if let Some(ti) = src.get("TraitImpl") {
        (
            ti.get("trait_ref")
                .and_then(|r| r.get("id"))
                .and_then(Value::as_u64),
            ti.get("item_id").and_then(Value::as_u64),
        )
    } else if let Some(td) = src.get("TraitDefault") {
        (
            td.get("trait_ref")
                .and_then(|r| r.get("id"))
                .and_then(Value::as_u64),
            td.get("item_id").and_then(Value::as_u64),
        )
    } else {
        (None, None)
    };
    let (Some(td_id), Some(item_id)) = (td_id, item_id) else {
        return false;
    };
    ctx.trait_decls_meta
        .get(&(td_id as usize))
        .and_then(|td| td.method_names_by_index.get(&(item_id as usize)))
        .map(String::as_str)
        == Some("clamp")
}

fn verify_clamp_generics_and_locality(
    target: &Value,
    regular: &Value,
    caller: &str,
    target_name: &str,
) -> std::result::Result<(), String> {
    let is_local = target
        .get("item_meta")
        .and_then(|m| m.get("is_local"))
        .and_then(Value::as_bool)
        .unwrap_or(true);
    if is_local {
        return Err(format!(
            "caller `{caller}` invokes local/shadowed clamp `{target_name}` (only built-in i64/u32 core::cmp::Ord::clamp is permitted)"
        ));
    }
    require_empty_generic_params(
        target.get("generics"),
        &format!("caller `{caller}` clamp `{target_name}` target.generics"),
    )?;
    require_empty_generic_args(
        regular.get("generics"),
        &format!("caller `{caller}` clamp `{target_name}` Regular.generics"),
    )
}

pub(super) fn verify_static_builtin_ord_clamp_call(
    call: &RegularClampCall<'_>,
    target: &Value,
    tid: usize,
) -> std::result::Result<NativeClampCallSite, String> {
    let &RegularClampCall {
        call_wrap,
        call_obj,
        regular,
        caller,
        span,
        ctx,
    } = call;
    let target_name = format_llbc_fun_display_name(target);
    verify_clamp_generics_and_locality(target, regular, caller, &target_name)?;
    let scalar = verify_clamp_fun_signature(target, caller, &target_name, ctx)?;
    let (impl_id, trait_id, item_id) =
        verify_clamp_fun_src(target, &scalar, caller, &target_name, ctx)?;
    verify_clamp_target_name_shape(target, impl_id, caller, &target_name)?;
    verify_clamp_trait_decl(trait_id, item_id, caller, ctx)?;
    verify_clamp_trait_impl(impl_id, trait_id, item_id, tid, &scalar, caller, ctx)?;
    verify_clamp_call_operands(call_wrap, call_obj, &scalar, caller, ctx)?;

    let (file, line, col) = extract_llbc_span(span, &ctx.file_table);
    Ok(NativeClampCallSite {
        caller: caller.to_string(),
        scalar_type: scalar,
        target_fun_path: target_name,
        trait_path: "core::cmp::Ord".to_string(),
        arity: 3,
        file,
        line,
        col,
    })
}
