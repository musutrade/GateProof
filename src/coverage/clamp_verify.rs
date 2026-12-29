use super::*;

fn verify_clamp_input_types(
    inputs: &[Value],
    caller: &str,
    target_name: &str,
    ctx: &ClampLlbcCtx<'_>,
) -> std::result::Result<String, String> {
    if inputs.len() != 3 {
        return Err(format!(
            "caller `{caller}` clamp `{target_name}` has arity {} (expected 3)",
            inputs.len()
        ));
    }
    let scalar =
        format_llbc_type_value(&inputs[0], &ctx.ty_dedup, &ctx.type_decls, 0).ok_or_else(|| {
            format!("caller `{caller}` clamp `{target_name}` has unresolvable receiver type")
        })?;
    if scalar != "i64" && scalar != "u32" {
        return Err(format!(
            "caller `{caller}` clamp `{target_name}` targets unsupported type `{scalar}` (only static i64 and u32 allowed)"
        ));
    }
    for (idx, inp) in inputs.iter().enumerate() {
        let ty = format_llbc_type_value(inp, &ctx.ty_dedup, &ctx.type_decls, 0);
        if ty.as_deref() != Some(scalar.as_str()) {
            return Err(format!(
                "caller `{caller}` clamp `{target_name}` input[{idx}] type `{}` does not match `{scalar}`",
                ty.as_deref().unwrap_or("<unknown>")
            ));
        }
    }
    Ok(scalar)
}

pub(super) fn verify_clamp_fun_signature(
    target: &Value,
    caller: &str,
    target_name: &str,
    ctx: &ClampLlbcCtx<'_>,
) -> std::result::Result<String, String> {
    let sig = target
        .get("signature")
        .ok_or_else(|| format!("caller `{caller}` clamp `{target_name}` missing LLBC signature"))?;
    require_bool_false(
        sig,
        "is_unsafe",
        &format!("caller `{caller}` clamp `{target_name}` signature"),
    )?;
    require_bool_false(
        sig,
        "is_variadic",
        &format!("caller `{caller}` clamp `{target_name}` signature"),
    )?;
    let inputs = sig.get("inputs").and_then(Value::as_array).ok_or_else(|| {
        format!("caller `{caller}` clamp `{target_name}` missing signature inputs")
    })?;
    let scalar = verify_clamp_input_types(inputs, caller, target_name, ctx)?;
    let out_ty = sig
        .get("output")
        .and_then(|o| format_llbc_type_value(o, &ctx.ty_dedup, &ctx.type_decls, 0));
    if out_ty.as_deref() != Some(scalar.as_str()) {
        return Err(format!(
            "caller `{caller}` clamp `{target_name}` output type `{}` does not match `{scalar}`",
            out_ty.as_deref().unwrap_or("<unknown>")
        ));
    }
    Ok(scalar)
}

fn extract_clamp_trait_impl_ids(
    ti: &Value,
    scalar: &str,
    caller: &str,
    target_name: &str,
    ctx: &ClampLlbcCtx<'_>,
) -> std::result::Result<(usize, usize, usize), String> {
    let impl_ref = ti.get("impl_ref").ok_or_else(|| {
        format!("caller `{caller}` clamp `{target_name}` missing `src.TraitImpl.impl_ref`")
    })?;
    require_empty_generic_args(
        impl_ref.get("generics"),
        &format!("caller `{caller}` clamp `{target_name}` src.TraitImpl.impl_ref.generics"),
    )?;
    let impl_id =
        impl_ref.get("id").and_then(Value::as_u64).ok_or_else(|| {
            format!("caller `{caller}` clamp `{target_name}` missing `impl_ref.id`")
        })? as usize;
    let trait_ref = ti.get("trait_ref").ok_or_else(|| {
        format!("caller `{caller}` clamp `{target_name}` missing `src.TraitImpl.trait_ref`")
    })?;
    let trait_id =
        trait_ref.get("id").and_then(Value::as_u64).ok_or_else(|| {
            format!("caller `{caller}` clamp `{target_name}` missing `trait_ref.id`")
        })? as usize;
    require_single_scalar_generic_args(
        trait_ref.get("generics"),
        scalar,
        &format!("caller `{caller}` clamp `{target_name}` src.TraitImpl.trait_ref.generics"),
        ctx,
    )?;
    let item_id = ti
        .get("item_id")
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("caller `{caller}` clamp `{target_name}` missing `item_id`"))?
        as usize;
    Ok((impl_id, trait_id, item_id))
}

pub(super) fn verify_clamp_fun_src(
    target: &Value,
    scalar: &str,
    caller: &str,
    target_name: &str,
    ctx: &ClampLlbcCtx<'_>,
) -> std::result::Result<(usize, usize, usize), String> {
    let src = target
        .get("src")
        .ok_or_else(|| format!("caller `{caller}` clamp `{target_name}` missing LLBC `src`"))?;
    if src.get("TraitDefault").is_some() {
        return Err(format!(
            "caller `{caller}` invokes default/custom Ord::clamp `{target_name}` (`TraitDefault` forbidden)"
        ));
    }
    let ti = src.get("TraitImpl").ok_or_else(|| {
        format!("caller `{caller}` clamp `{target_name}` is not a static `TraitImpl`")
    })?;
    if ti.get("reuses_default").and_then(Value::as_bool) != Some(false) {
        return Err(format!(
            "caller `{caller}` clamp `{target_name}` reuses trait default (only built-in i64/u32 impl permitted)"
        ));
    }
    extract_clamp_trait_impl_ids(ti, scalar, caller, target_name, ctx)
}

pub(super) fn verify_clamp_target_name_shape(
    target: &Value,
    impl_id: usize,
    caller: &str,
    target_name: &str,
) -> std::result::Result<(), String> {
    let elems = target
        .get("item_meta")
        .and_then(|m| m.get("name"))
        .and_then(Value::as_array)
        .ok_or_else(|| {
            format!("caller `{caller}` clamp `{target_name}` missing `item_meta.name`")
        })?;
    let idents = collect_llbc_ident_parts(elems);
    let expected = ["core", "cmp", "impls", "clamp"];
    let idents_ok =
        idents.len() == expected.len() && idents.iter().zip(expected).all(|(a, b)| a == b);
    let has_impl_seg = elems.iter().any(|e| {
        e.get("Impl")
            .and_then(|i| i.get("Trait"))
            .and_then(Value::as_u64)
            == Some(impl_id as u64)
    });
    if !idents_ok || !has_impl_seg {
        return Err(format!(
            "caller `{caller}` clamp `{target_name}` does not match `core::cmp::impls::{{impl Trait({impl_id})}}::clamp`"
        ));
    }
    Ok(())
}

pub(super) fn verify_clamp_trait_decl(
    trait_id: usize,
    item_id: usize,
    caller: &str,
    ctx: &ClampLlbcCtx<'_>,
) -> std::result::Result<(), String> {
    let td_meta = ctx.trait_decls_meta.get(&trait_id).ok_or_else(|| {
        format!("caller `{caller}` references unknown trait_decl[{trait_id}] for clamp")
    })?;
    if td_meta.full_path != "core::cmp::Ord" {
        return Err(format!(
            "caller `{caller}` clamp belongs to trait `{}` (expected `core::cmp::Ord`)",
            td_meta.full_path
        ));
    }
    let td_raw = ctx
        .trait_decls
        .get(trait_id)
        .ok_or_else(|| format!("caller `{caller}` missing raw trait_decl[{trait_id}]"))?;
    if td_raw
        .get("item_meta")
        .and_then(|m| m.get("is_local"))
        .and_then(Value::as_bool)
        != Some(false)
    {
        return Err(format!(
            "caller `{caller}` trait `core::cmp::Ord` is marked local (shadowed trait forbidden)"
        ));
    }
    if td_meta
        .method_names_by_index
        .get(&item_id)
        .map(String::as_str)
        != Some("clamp")
    {
        return Err(format!(
            "caller `{caller}` trait_decl[{trait_id}] method[{item_id}] is not `clamp`"
        ));
    }
    verify_trait_decl_clamp_arity(td_raw, trait_id, item_id, caller)
}

pub(super) fn verify_trait_decl_clamp_arity(
    td_raw: &Value,
    trait_id: usize,
    item_id: usize,
    caller: &str,
) -> std::result::Result<(), String> {
    let methods = td_raw
        .get("methods")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("caller `{caller}` trait_decl[{trait_id}] missing methods"))?;
    let method = methods.iter().find(|m| {
        m.get("kind")
            .and_then(|k| k.get("TraitMethod"))
            .and_then(Value::as_array)
            .and_then(|a| a.get(1))
            .and_then(Value::as_u64)
            == Some(item_id as u64)
    });
    let sb = method.and_then(|m| m.get("skip_binder")).ok_or_else(|| {
        format!("caller `{caller}` trait_decl[{trait_id}] missing clamp method[{item_id}]")
    })?;
    let inputs_len = sb
        .get("signature")
        .and_then(|s| s.get("inputs"))
        .and_then(Value::as_array)
        .map(Vec::len);
    if inputs_len != Some(3) {
        return Err(format!(
            "caller `{caller}` trait `core::cmp::Ord::clamp` signature has unexpected arity {inputs_len:?}"
        ));
    }
    Ok(())
}

fn verify_clamp_trait_impl_header(
    ti_raw: &Value,
    impl_id: usize,
    caller: &str,
) -> std::result::Result<(), String> {
    if ti_raw
        .get("item_meta")
        .and_then(|m| m.get("is_local"))
        .and_then(Value::as_bool)
        != Some(false)
    {
        return Err(format!(
            "caller `{caller}` trait_impl[{impl_id}] for Ord::clamp is local (custom impl forbidden)"
        ));
    }
    let ti_idents = ti_raw
        .get("item_meta")
        .and_then(|m| m.get("name"))
        .and_then(Value::as_array)
        .map(|e| collect_llbc_ident_parts(e))
        .unwrap_or_default();
    if ti_idents.as_slice() != ["core", "cmp", "impls"] {
        return Err(format!(
            "caller `{caller}` trait_impl[{impl_id}] name `{}` is not `core::cmp::impls`",
            ti_idents.join("::")
        ));
    }
    require_bool_false(
        ti_raw,
        "is_negative",
        &format!("caller `{caller}` trait_impl[{impl_id}]"),
    )?;
    require_bool_false(
        ti_raw,
        "is_unsafe",
        &format!("caller `{caller}` trait_impl[{impl_id}]"),
    )?;
    require_empty_generic_params(
        ti_raw.get("generics"),
        &format!("caller `{caller}` trait_impl[{impl_id}].generics"),
    )
}

pub(super) fn verify_clamp_trait_impl(
    impl_id: usize,
    trait_id: usize,
    item_id: usize,
    tid: usize,
    scalar: &str,
    caller: &str,
    ctx: &ClampLlbcCtx<'_>,
) -> std::result::Result<(), String> {
    let ti_raw = ctx.trait_impls.get(impl_id).ok_or_else(|| {
        format!("caller `{caller}` references unknown trait_impl[{impl_id}] for clamp")
    })?;
    verify_clamp_trait_impl_header(ti_raw, impl_id, caller)?;
    let impl_trait = ti_raw
        .get("impl_trait")
        .ok_or_else(|| format!("caller `{caller}` trait_impl[{impl_id}] missing `impl_trait`"))?;
    if impl_trait.get("id").and_then(Value::as_u64) != Some(trait_id as u64) {
        return Err(format!(
            "caller `{caller}` trait_impl[{impl_id}] `impl_trait.id` does not match `core::cmp::Ord` ({trait_id})"
        ));
    }
    require_single_scalar_generic_args(
        impl_trait.get("generics"),
        scalar,
        &format!("caller `{caller}` trait_impl[{impl_id}].impl_trait.generics"),
        ctx,
    )?;
    let ti_meta = ctx.trait_impls_meta.get(&impl_id).ok_or_else(|| {
        format!("caller `{caller}` missing parsed metadata for trait_impl[{impl_id}]")
    })?;
    if ti_meta.methods_by_index.get(&item_id).copied() != Some(tid) {
        return Err(format!(
            "caller `{caller}` trait_impl[{impl_id}] method[{item_id}] does not bind fun_decl[{tid}]"
        ));
    }
    Ok(())
}

pub(super) fn verify_clamp_call_operands(
    call_wrap: &Value,
    call_obj: &Value,
    scalar: &str,
    caller: &str,
    ctx: &ClampLlbcCtx<'_>,
) -> std::result::Result<(), String> {
    let args = call_obj
        .get("args")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("caller `{caller}` clamp call missing `args`"))?;
    if args.len() != 3 {
        return Err(format!(
            "caller `{caller}` clamp call has {} argument(s) (expected 3)",
            args.len()
        ));
    }
    for (idx, arg) in args.iter().enumerate() {
        let ty = operand_resolved_type(arg, ctx);
        if ty.as_deref() != Some(scalar) {
            return Err(format!(
                "caller `{caller}` clamp call arg[{idx}] has type `{}` (expected `{scalar}`)",
                ty.as_deref().unwrap_or("<unknown>")
            ));
        }
    }
    let dest_ty = call_wrap
        .get("dest")
        .and_then(|d| d.get("ty"))
        .and_then(|t| format_llbc_type_value(t, &ctx.ty_dedup, &ctx.type_decls, 0));
    if dest_ty.as_deref() != Some(scalar) {
        return Err(format!(
            "caller `{caller}` clamp call destination has type `{}` (expected `{scalar}`)",
            dest_ty.as_deref().unwrap_or("<unknown>")
        ));
    }
    Ok(())
}

pub(super) fn audit_trait_dispatch_clamp_call(
    arr: &[Value],
    caller: &str,
    ctx: &ClampLlbcCtx<'_>,
    rejected: &mut Vec<String>,
) {
    let tr_ref = arr
        .first()
        .map(|v| resolve_dedup_value(v, &ctx.trait_ref_dedup));
    audit_trait_method_explicit_fun_id(arr, tr_ref, caller, ctx, rejected);

    let Some(td_id) = tr_ref
        .and_then(|r| r.get("trait_decl_ref"))
        .and_then(|d| d.get("id"))
        .and_then(Value::as_u64)
        .map(|v| v as usize)
    else {
        rejected.push(format!(
            "caller `{caller}` invokes trait/TraitMethod dispatch missing `trait_decl_ref.id` (failing closed under native_clamp_adapter)"
        ));
        return;
    };
    let Some(td_meta) = ctx.trait_decls_meta.get(&td_id) else {
        rejected.push(format!(
            "caller `{caller}` invokes trait/TraitMethod dispatch targeting unresolved trait_decl[{td_id}]"
        ));
        return;
    };
    match resolve_selector_method_name(arr.get(1), td_meta) {
        Some(ref name) if name == "clamp" => {
            rejected.push(format!(
                "caller `{caller}` invokes generic/dynamic or ambiguous trait dispatch `{}::clamp` (only static built-in i64/u32 core::cmp::Ord::clamp is permitted)",
                td_meta.full_path
            ));
        }
        None => {
            rejected.push(format!(
                "caller `{caller}` invokes unresolvable method selector on trait `{}` (failing closed under native_clamp_adapter)",
                td_meta.full_path
            ));
        }
        Some(_) => {}
    }
}

pub(super) fn audit_trait_method_explicit_fun_id(
    arr: &[Value],
    tr_ref: Option<&Value>,
    caller: &str,
    ctx: &ClampLlbcCtx<'_>,
    rejected: &mut Vec<String>,
) {
    let Some(explicit_val) = arr.get(2) else {
        return;
    };
    let Some(explicit_fid) = explicit_val.as_u64().map(|v| v as usize) else {
        rejected.push(format!(
            "caller `{caller}` `TraitMethod` has malformed non-integer explicit fun_id `{explicit_val}`"
        ));
        return;
    };
    let Some(target) = ctx.fun_decls.get(explicit_fid).filter(|d| !d.is_null()) else {
        rejected.push(format!(
            "caller `{caller}` `TraitMethod` explicit fun_id[{explicit_fid}] is unresolved/null"
        ));
        return;
    };
    if is_clamp_fun_decl(target, ctx) {
        rejected.push(format!(
            "caller `{caller}` `TraitMethod` explicit fun_id[{explicit_fid}] targets clamp `{}` (only direct static i64/u32 core::cmp::Ord::clamp calls are permitted)",
            format_llbc_fun_display_name(target)
        ));
    }
    let selector_fid = tr_ref
        .and_then(|r| extract_trait_impl_id_from_ref(Some(r)))
        .and_then(|ti_id| ctx.trait_impls_meta.get(&ti_id))
        .and_then(|meta| lookup_impl_method_exact(meta, arr.get(1)));
    if let Some(sel_fid) = selector_fid {
        if sel_fid != explicit_fid {
            rejected.push(format!(
                "caller `{caller}` has contradictory `TraitMethod` identities: explicit fun_id[{explicit_fid}] disagrees with selector fun_id[{sel_fid}]"
            ));
        }
    }
}

pub(super) fn resolve_selector_method_name(
    sel: Option<&Value>,
    td_meta: &LlbcTraitDeclMeta,
) -> Option<String> {
    let sel = sel?;
    if let Some(name) = sel.as_str() {
        return td_meta
            .method_names_by_index
            .values()
            .any(|declared| declared == name)
            .then(|| name.to_string());
    }
    let idx = sel.as_u64()? as usize;
    td_meta.method_names_by_index.get(&idx).cloned()
}

pub(super) fn operand_resolved_type(op: &Value, ctx: &ClampLlbcCtx<'_>) -> Option<String> {
    let ty_val = op
        .get("Move")
        .and_then(|m| m.get("ty"))
        .or_else(|| {
            op.get("Copy").and_then(|c| {
                c.as_array()
                    .and_then(|a| a.first())
                    .and_then(|p| p.get("ty"))
                    .or_else(|| c.get("ty"))
            })
        })
        .or_else(|| op.get("Constant").and_then(|c| c.get("ty")))?;
    format_llbc_type_value(ty_val, &ctx.ty_dedup, &ctx.type_decls, 0)
}

pub(super) fn require_bool_false(
    obj: &Value,
    key: &str,
    label: &str,
) -> std::result::Result<(), String> {
    match obj.get(key).and_then(Value::as_bool) {
        Some(false) => Ok(()),
        Some(true) => Err(format!("{label} has forbidden `{key} = true`")),
        None => Err(format!(
            "{label} is missing boolean field `{key}` (failing closed)"
        )),
    }
}

pub(super) fn require_empty_array_keys(
    generics: Option<&Value>,
    required_keys: &[&str],
    optional_keys: &[&str],
    label: &str,
) -> std::result::Result<(), String> {
    let g = generics
        .and_then(Value::as_object)
        .ok_or_else(|| format!("{label} is missing or not a JSON object (failing closed)"))?;
    for key in required_keys {
        let arr = g
            .get(*key)
            .and_then(Value::as_array)
            .ok_or_else(|| format!("{label} is missing required array field `{key}`"))?;
        if !arr.is_empty() {
            return Err(format!(
                "{label} has non-empty `{key}` (non-empty generics forbidden)"
            ));
        }
    }
    for key in optional_keys {
        if let Some(val) = g.get(*key) {
            let arr = val
                .as_array()
                .ok_or_else(|| format!("{label} field `{key}` is not an array"))?;
            if !arr.is_empty() {
                return Err(format!(
                    "{label} has non-empty `{key}` (non-empty generics forbidden)"
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn require_empty_generic_args(
    generics: Option<&Value>,
    label: &str,
) -> std::result::Result<(), String> {
    require_empty_array_keys(
        generics,
        &["regions", "types", "const_generics", "trait_refs"],
        &[],
        label,
    )
}

pub(super) fn require_empty_generic_params(
    generics: Option<&Value>,
    label: &str,
) -> std::result::Result<(), String> {
    require_empty_array_keys(
        generics,
        &[
            "regions",
            "types",
            "const_generics",
            "trait_clauses",
            "trait_type_constraints",
        ],
        &["outlives"],
        label,
    )
}

pub(super) fn require_single_scalar_generic_args(
    generics: Option<&Value>,
    expected_scalar: &str,
    label: &str,
    ctx: &ClampLlbcCtx<'_>,
) -> std::result::Result<(), String> {
    require_empty_array_keys(
        generics,
        &["regions", "const_generics", "trait_refs"],
        &[],
        label,
    )?;
    let types = generics
        .and_then(|g| g.get("types"))
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{label} is missing required array field `types`"))?;
    if types.len() != 1 {
        return Err(format!(
            "{label} has {} type argument(s) (expected 1 for `{expected_scalar}`)",
            types.len()
        ));
    }
    let resolved = format_llbc_type_value(&types[0], &ctx.ty_dedup, &ctx.type_decls, 0);
    if resolved.as_deref() != Some(expected_scalar) {
        return Err(format!(
            "{label} type argument `{}` does not match `{expected_scalar}`",
            resolved.as_deref().unwrap_or("<unknown>")
        ));
    }
    Ok(())
}
