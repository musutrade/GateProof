use super::*;

/// Parse Charon's `.llbc` JSON output fail-closed:
/// - Rejects `has_errors != false`, missing `charon_version`, mismatched `translated.crate_name`,
///   and malformed/unsupported schemas.
/// - Disambiguates inherent `impl` methods (e.g. `ByDay::ready` vs `ByMonth::ready`) using
///   `item_meta.span` file + line + column + method name matched uniquely against `syn`, failing
///   closed on any ambiguity or duplicate resolved path.
/// - Extracts local-to-local call-graph edges (`Regular.kind.Fun`) for dependency grounding.
pub fn parse_charon_llbc_functions(
    isolated_crate_dir: &Path,
    crate_ident: &str,
    syn_fns: &BTreeMap<String, SynFunctionInfo>,
) -> Result<(PathBuf, BTreeMap<String, LlbcFunctionInfo>)> {
    let parsed = parse_charon_llbc_with_context(isolated_crate_dir, crate_ident, syn_fns, &[])?;
    Ok((parsed.llbc_path, parsed.functions))
}

pub fn parse_charon_llbc_with_context(
    isolated_crate_dir: &Path,
    crate_ident: &str,
    all_syn_fns: &BTreeMap<String, SynFunctionInfo>,
    derive_sites: &[DeriveSite],
) -> Result<LlbcParseResult> {
    parse_charon_llbc_with_workspace_context(
        isolated_crate_dir,
        crate_ident,
        "",
        all_syn_fns,
        derive_sites,
    )
}

fn read_and_validate_llbc_json(
    isolated_crate_dir: &Path,
    crate_ident: &str,
) -> Result<(PathBuf, Value)> {
    let llbc_path = find_llbc_file(isolated_crate_dir, crate_ident)?;
    let raw = fs::read_to_string(&llbc_path)
        .with_context(|| format!("failed to read Charon LLBC {}", llbc_path.display()))?;
    let parsed: Value = serde_json::from_str(&raw)
        .with_context(|| format!("malformed Charon LLBC JSON at {}", llbc_path.display()))?;
    validate_llbc_envelope(&parsed, crate_ident, &llbc_path)?;
    Ok((llbc_path, parsed))
}

pub fn parse_charon_llbc_with_workspace_context(
    isolated_crate_dir: &Path,
    crate_ident: &str,
    crate_rel_dir: &str,
    all_syn_fns: &BTreeMap<String, SynFunctionInfo>,
    derive_sites: &[DeriveSite],
) -> Result<LlbcParseResult> {
    let (llbc_path, parsed) = read_and_validate_llbc_json(isolated_crate_dir, crate_ident)?;
    let translated = parsed
        .get("translated")
        .context("LLBC missing `translated` object")?;
    let file_table = parse_llbc_file_table_for_crate(translated, crate_rel_dir)?;
    let mut ty_dedup_table = BTreeMap::new();
    collect_llbc_type_dedup_values(translated, &mut ty_dedup_table);
    let type_decls = parse_llbc_type_decls(translated);
    let trait_decls = parse_llbc_trait_decls(translated);
    let fun_decls = translated
        .get("fun_decls")
        .and_then(Value::as_array)
        .with_context(|| {
            format!(
                "unsupported Charon LLBC schema in {}: missing `translated.fun_decls` array",
                llbc_path.display()
            )
        })?;
    let fun_method_names = parse_llbc_fun_method_names(fun_decls);
    let trait_impls = parse_llbc_trait_impls(
        translated,
        &ty_dedup_table,
        &type_decls,
        &trait_decls,
        &fun_method_names,
    );

    let raw_decls = collect_raw_local_decls(fun_decls, &file_table, &trait_impls)?;
    let (functions, skipped_derived_helper_impls) = resolve_and_link_llbc_decls(
        &raw_decls,
        all_syn_fns,
        derive_sites,
        &trait_decls,
        &trait_impls,
    )?;
    Ok(LlbcParseResult {
        llbc_path,
        functions,
        skipped_derived_helper_impls,
    })
}

pub(super) fn collect_llbc_type_dedup_values<'a>(
    val: &'a Value,
    out: &mut BTreeMap<u64, &'a Value>,
) {
    match val {
        Value::Object(map) => {
            if let Some(arr) = map.get("Value").and_then(Value::as_array) {
                if arr.len() == 2 {
                    if let Some(id) = arr[0].as_u64() {
                        if is_llbc_type_json(&arr[1]) {
                            out.insert(id, &arr[1]);
                        }
                    }
                }
            }
            for child in map.values() {
                collect_llbc_type_dedup_values(child, out);
            }
        }
        Value::Array(items) => {
            for child in items {
                collect_llbc_type_dedup_values(child, out);
            }
        }
        _ => {}
    }
}

pub(super) fn is_llbc_type_json(val: &Value) -> bool {
    let Some(obj) = val.as_object() else {
        return false;
    };
    const TY_KEYS: &[&str] = &[
        "Adt",
        "Scalar",
        "Literal",
        "Ref",
        "RawPtr",
        "TypeVar",
        "Never",
        "Tuple",
        "Slice",
        "Array",
        "DynTrait",
        "FnPtr",
        "FnDef",
        "TraitType",
        "PtrMetadata",
        "Error",
    ];
    obj.keys().any(|k| TY_KEYS.contains(&k.as_str()))
}

pub(super) fn parse_llbc_fun_method_names(fun_decls: &[Value]) -> BTreeMap<usize, String> {
    let mut map = BTreeMap::new();
    for (idx, decl) in fun_decls.iter().enumerate() {
        let Some(name_elems) = decl
            .get("item_meta")
            .and_then(|m| m.get("name"))
            .and_then(Value::as_array)
        else {
            continue;
        };
        if let Some(last) = collect_llbc_ident_parts(name_elems).pop() {
            map.insert(idx, last);
        }
    }
    map
}

pub(super) fn parse_llbc_type_decls(translated: &Value) -> BTreeMap<usize, String> {
    let mut map = BTreeMap::new();
    let Some(decls) = translated.get("type_decls").and_then(Value::as_array) else {
        return map;
    };
    for (idx, td) in decls.iter().enumerate() {
        let Some(name_elems) = td
            .get("item_meta")
            .and_then(|m| m.get("name"))
            .and_then(Value::as_array)
        else {
            continue;
        };
        let parts = collect_llbc_ident_parts(name_elems);
        if !parts.is_empty() {
            map.insert(idx, parts.join("::"));
        }
    }
    map
}

pub(super) fn collect_llbc_ident_parts(name_elems: &[Value]) -> Vec<String> {
    name_elems
        .iter()
        .filter_map(|e| {
            e.get("Ident")
                .and_then(Value::as_array)
                .and_then(|arr| arr.first())
                .and_then(Value::as_str)
                .map(str::to_string)
        })
        .collect()
}

pub(super) fn parse_llbc_trait_decls(translated: &Value) -> BTreeMap<usize, LlbcTraitDeclMeta> {
    let mut map = BTreeMap::new();
    let Some(decls) = translated.get("trait_decls").and_then(Value::as_array) else {
        return map;
    };
    for (idx, td) in decls.iter().enumerate() {
        let Some(name_elems) = td
            .get("item_meta")
            .and_then(|m| m.get("name"))
            .and_then(Value::as_array)
        else {
            continue;
        };
        let parts = collect_llbc_ident_parts(name_elems);
        if parts.is_empty() {
            continue;
        }
        let method_names_by_index = parse_trait_decl_method_names(td);
        map.insert(
            idx,
            LlbcTraitDeclMeta {
                full_path: parts.join("::"),
                method_names_by_index,
            },
        );
    }
    map
}

pub(super) fn parse_trait_decl_method_names(td: &Value) -> BTreeMap<usize, String> {
    let mut out = BTreeMap::new();
    let Some(methods) = td.get("methods").and_then(Value::as_array) else {
        return out;
    };
    for (pos, m) in methods.iter().enumerate() {
        let m_idx = m
            .get("kind")
            .and_then(|k| k.get("TraitMethod"))
            .and_then(Value::as_array)
            .and_then(|arr| arr.get(1))
            .and_then(Value::as_u64)
            .map(|v| v as usize)
            .unwrap_or(pos);
        if let Some(name) = m
            .get("skip_binder")
            .and_then(|sb| sb.get("name"))
            .and_then(Value::as_str)
        {
            out.insert(m_idx, name.to_string());
        }
    }
    out
}

pub(super) fn parse_llbc_trait_impls(
    translated: &Value,
    dedup_table: &BTreeMap<u64, &Value>,
    type_decls: &BTreeMap<usize, String>,
    trait_decls: &BTreeMap<usize, LlbcTraitDeclMeta>,
    fun_method_names: &BTreeMap<usize, String>,
) -> BTreeMap<usize, LlbcTraitImplMeta> {
    let mut map = BTreeMap::new();
    let Some(impls) = translated.get("trait_impls").and_then(Value::as_array) else {
        return map;
    };
    for (idx, ti) in impls.iter().enumerate() {
        let Some(impl_trait) = ti.get("impl_trait") else {
            continue;
        };
        let Some(td_id) = impl_trait.get("id").and_then(Value::as_u64) else {
            continue;
        };
        let td_id = td_id as usize;
        let self_type_path = impl_trait
            .get("generics")
            .and_then(|g| g.get("types"))
            .and_then(Value::as_array)
            .and_then(|arr| arr.first())
            .and_then(|ty_val| format_llbc_type_value(ty_val, dedup_table, type_decls, 0));
        let (methods_by_index, methods_by_name) =
            extract_trait_impl_methods(ti, trait_decls.get(&td_id), fun_method_names);
        map.insert(
            idx,
            LlbcTraitImplMeta {
                trait_decl_id: td_id,
                self_type_path,
                methods_by_index,
                methods_by_name,
            },
        );
    }
    map
}

pub(super) fn extract_trait_impl_methods(
    ti: &Value,
    trait_decl: Option<&LlbcTraitDeclMeta>,
    fun_method_names: &BTreeMap<usize, String>,
) -> (BTreeMap<usize, usize>, BTreeMap<String, usize>) {
    let mut by_index = BTreeMap::new();
    let mut by_name = BTreeMap::new();
    let Some(arr) = ti.get("methods").and_then(Value::as_array) else {
        return (by_index, by_name);
    };
    for (pos, m) in arr.iter().enumerate() {
        let Some(fun_id) = m
            .get("skip_binder")
            .and_then(|sb| sb.get("id"))
            .and_then(Value::as_u64)
            .map(|v| v as usize)
        else {
            continue;
        };
        let m_idx = m
            .get("kind")
            .and_then(|k| k.get("TraitMethod"))
            .and_then(Value::as_array)
            .and_then(|a| a.get(1))
            .and_then(Value::as_u64)
            .map(|v| v as usize)
            .unwrap_or(pos);
        by_index.insert(m_idx, fun_id);
        if let Some(name) = trait_decl
            .and_then(|td| td.method_names_by_index.get(&m_idx))
            .or_else(|| fun_method_names.get(&fun_id))
        {
            by_name.insert(name.clone(), fun_id);
        }
    }
    (by_index, by_name)
}

pub(super) fn resolve_dedup_value<'a>(
    val: &'a Value,
    dedup_table: &'a BTreeMap<u64, &'a Value>,
) -> &'a Value {
    if let Some(id) = val.get("Deduplicated").and_then(Value::as_u64) {
        if let Some(target) = dedup_table.get(&id) {
            return target;
        }
    }
    if let Some(arr) = val.get("Value").and_then(Value::as_array) {
        if arr.len() == 2 {
            return &arr[1];
        }
    }
    val
}

pub(super) fn format_llbc_type_value(
    raw: &Value,
    dedup_table: &BTreeMap<u64, &Value>,
    type_decls: &BTreeMap<usize, String>,
    depth: usize,
) -> Option<String> {
    if depth > 8 {
        return None;
    }
    let val = resolve_dedup_value(raw, dedup_table);
    if let Some(adt) = val.get("Adt") {
        return format_llbc_adt_type(adt, dedup_table, type_decls, depth);
    }
    if let Some(r) = val.get("Ref").and_then(Value::as_array) {
        return format_llbc_ref_type(r, dedup_table, type_decls, depth);
    }
    if let Some(scalar) = val.get("Scalar") {
        return format_llbc_scalar_type(scalar);
    }
    if let Some(lit) = val.get("Literal").and_then(Value::as_str) {
        return Some(lit.to_ascii_lowercase());
    }
    None
}

pub(super) fn format_llbc_adt_type(
    adt: &Value,
    dedup_table: &BTreeMap<u64, &Value>,
    type_decls: &BTreeMap<usize, String>,
    depth: usize,
) -> Option<String> {
    let id = adt.get("id").and_then(Value::as_u64)? as usize;
    let base = type_decls.get(&id)?.clone();
    let ty_args = adt
        .get("generics")
        .and_then(|g| g.get("types"))
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(|t| format_llbc_type_value(t, dedup_table, type_decls, depth + 1))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    if ty_args.is_empty() {
        Some(base)
    } else {
        Some(format!("{base}<{}>", ty_args.join(", ")))
    }
}

pub(super) fn format_llbc_ref_type(
    r: &[Value],
    dedup_table: &BTreeMap<u64, &Value>,
    type_decls: &BTreeMap<usize, String>,
    depth: usize,
) -> Option<String> {
    let inner = r
        .get(1)
        .and_then(|t| format_llbc_type_value(t, dedup_table, type_decls, depth + 1))?;
    let is_mut = r.get(2).and_then(Value::as_str) == Some("Mut");
    Some(if is_mut {
        format!("&mut {inner}")
    } else {
        format!("&{inner}")
    })
}

pub(super) fn format_llbc_scalar_type(scalar: &Value) -> Option<String> {
    if let Some(s) = scalar.as_str() {
        return Some(s.to_ascii_lowercase());
    }
    if let Some(int_obj) = scalar.get("Integer") {
        if let Some(u) = int_obj.get("Unsigned").and_then(Value::as_str) {
            return Some(u.to_ascii_lowercase());
        }
        if let Some(i) = int_obj.get("Signed").and_then(Value::as_str) {
            return Some(i.to_ascii_lowercase());
        }
    }
    if let Some(f) = scalar.get("Float").and_then(Value::as_str) {
        return Some(f.to_ascii_lowercase());
    }
    None
}

pub(super) fn validate_llbc_envelope(
    parsed: &Value,
    crate_ident: &str,
    llbc_path: &Path,
) -> Result<()> {
    let version = parsed
        .get("charon_version")
        .and_then(Value::as_str)
        .unwrap_or("");
    if version.is_empty() {
        bail!(
            "unsupported Charon LLBC schema in {}: missing non-empty `charon_version`",
            llbc_path.display()
        );
    }
    match parsed.get("has_errors").and_then(Value::as_bool) {
        Some(false) => {}
        Some(true) => bail!(
            "Charon LLBC {} reported translation errors (`has_errors = true`); refusing partial coverage",
            llbc_path.display()
        ),
        None => bail!(
            "unsupported Charon LLBC schema in {}: missing boolean `has_errors`",
            llbc_path.display()
        ),
    }
    let llbc_crate = parsed
        .get("translated")
        .and_then(|t| t.get("crate_name"))
        .and_then(Value::as_str)
        .with_context(|| {
            format!(
                "unsupported Charon LLBC schema in {}: missing `translated.crate_name`",
                llbc_path.display()
            )
        })?;
    if llbc_crate != crate_ident {
        bail!(
            "Charon LLBC crate_name `{llbc_crate}` contradicts target crate `{crate_ident}` in {}",
            llbc_path.display()
        );
    }
    Ok(())
}

pub(super) fn parse_llbc_file_table(translated: &Value) -> Result<BTreeMap<u64, String>> {
    parse_llbc_file_table_for_crate(translated, "")
}

pub(super) fn parse_llbc_file_table_for_crate(
    translated: &Value,
    crate_rel_dir: &str,
) -> Result<BTreeMap<u64, String>> {
    let mut map = BTreeMap::new();
    let Some(files) = translated.get("files").and_then(Value::as_array) else {
        return Ok(map);
    };
    let strip_prefix = if crate_rel_dir.is_empty() {
        None
    } else {
        Some(format!("{}/", crate_rel_dir.trim_end_matches('/')))
    };
    for file in files {
        let Some(id) = file.get("id").and_then(Value::as_u64) else {
            continue;
        };
        let local_name = file
            .get("name")
            .and_then(|n| n.get("Local"))
            .and_then(Value::as_str);
        if let Some(rel) = local_name {
            let norm = rel.replace('\\', "/");
            let final_rel = match &strip_prefix {
                Some(pfx) => norm.strip_prefix(pfx).unwrap_or(&norm).to_string(),
                None => norm,
            };
            map.insert(id, final_rel);
        }
    }
    Ok(map)
}

pub(super) fn collect_raw_local_decls(
    fun_decls: &[Value],
    file_table: &BTreeMap<u64, String>,
    trait_impls: &BTreeMap<usize, LlbcTraitImplMeta>,
) -> Result<Vec<RawLlbcDecl>> {
    let mut out = Vec::new();
    for (idx, decl) in fun_decls.iter().enumerate() {
        if decl.is_null() {
            continue;
        }
        if let Some(raw) = parse_raw_local_decl(decl, idx, file_table, trait_impls)? {
            out.push(raw);
        }
    }
    Ok(out)
}

pub(super) fn parse_raw_local_decl(
    decl: &Value,
    idx: usize,
    file_table: &BTreeMap<u64, String>,
    trait_impls: &BTreeMap<usize, LlbcTraitImplMeta>,
) -> Result<Option<RawLlbcDecl>> {
    let item_meta = decl
        .get("item_meta")
        .with_context(|| format!("LLBC fun_decl[{idx}] missing `item_meta`"))?;
    let is_local = item_meta
        .get("is_local")
        .and_then(Value::as_bool)
        .with_context(|| format!("LLBC fun_decl[{idx}] missing boolean `item_meta.is_local`"))?;
    if !is_local {
        return Ok(None);
    }
    let name_elems = item_meta
        .get("name")
        .and_then(Value::as_array)
        .with_context(|| format!("LLBC fun_decl[{idx}] missing `item_meta.name` array"))?;
    let (path_parts, impl_kind, has_closure_segment) = extract_llbc_name_parts(name_elems, idx)?;
    let method_name = path_parts
        .last()
        .cloned()
        .with_context(|| format!("LLBC fun_decl[{idx}] empty name"))?;
    let (rel_file, line, col) = extract_llbc_span(item_meta.get("span"), file_table);
    let mut callee_indices = BTreeSet::new();
    if let Some(body) = decl.get("body") {
        collect_regular_fun_callees(body, trait_impls, &mut callee_indices)?;
    }

    Ok(Some(RawLlbcDecl {
        decl_index: idx,
        path_parts,
        impl_kind,
        has_closure_segment,
        method_name,
        rel_file,
        line,
        col,
        callee_indices,
    }))
}

fn parse_llbc_ident_elem(ident_arr: &[Value], idx: usize) -> Result<(String, bool)> {
    let ident = ident_arr
        .first()
        .and_then(Value::as_str)
        .with_context(|| format!("LLBC fun_decl[{idx}] malformed `Ident` element"))?;
    let is_closure = ident.contains("closure") || ident == "{closure}";
    Ok((ident.to_string(), is_closure))
}

fn parse_llbc_impl_elem(impl_obj: &Value, idx: usize) -> Result<LlbcImplKind> {
    if let Some(trait_impl_id) = impl_obj.get("Trait").and_then(Value::as_u64) {
        return Ok(LlbcImplKind::Trait(trait_impl_id as usize));
    }
    if impl_obj.get("Ty").is_some() {
        return Ok(LlbcImplKind::Inherent);
    }
    bail!("LLBC fun_decl[{idx}] contains unsupported `Impl` variant: {impl_obj}")
}

pub(super) fn extract_llbc_name_parts(
    elems: &[Value],
    idx: usize,
) -> Result<(Vec<String>, LlbcImplKind, bool)> {
    let mut parts = Vec::new();
    let mut impl_kind = LlbcImplKind::Free;
    let mut has_closure_segment = false;
    for elem in elems {
        if let Some(ident_arr) = elem.get("Ident").and_then(Value::as_array) {
            let (ident, is_closure) = parse_llbc_ident_elem(ident_arr, idx)?;
            has_closure_segment |= is_closure;
            parts.push(ident);
        } else if let Some(impl_obj) = elem.get("Impl") {
            impl_kind = parse_llbc_impl_elem(impl_obj, idx)?;
        } else {
            bail!(
                "LLBC fun_decl[{idx}] contains unsupported path element in `item_meta.name`: {elem}"
            );
        }
    }
    if parts.is_empty() {
        bail!("LLBC fun_decl[{idx}] resolved to an empty function path");
    }
    Ok((parts, impl_kind, has_closure_segment))
}

pub(super) fn extract_llbc_span(
    span: Option<&Value>,
    file_table: &BTreeMap<u64, String>,
) -> (Option<String>, Option<usize>, Option<usize>) {
    let Some(span_val) = span else {
        return (None, None, None);
    };
    let data = span_val
        .get("Untagged")
        .and_then(|u| u.get("data"))
        .or_else(|| {
            span_val
                .get("Value")
                .and_then(Value::as_array)
                .and_then(|arr| arr.get(1))
                .and_then(|v| v.get("data"))
        })
        .or_else(|| span_val.get("data"));
    let Some(data) = data else {
        return (None, None, None);
    };
    let file_id = data.get("file_id").and_then(Value::as_u64);
    let rel_file = file_id.and_then(|id| file_table.get(&id).cloned());
    let line = data
        .get("beg")
        .and_then(|b| b.get("line"))
        .and_then(Value::as_u64)
        .map(|v| v as usize);
    let col = data
        .get("beg")
        .and_then(|b| b.get("col"))
        .and_then(Value::as_u64)
        .map(|v| v as usize);
    (rel_file, line, col)
}

pub(super) fn collect_regular_fun_callees(
    val: &Value,
    trait_impls: &BTreeMap<usize, LlbcTraitImplMeta>,
    out: &mut BTreeSet<usize>,
) -> Result<()> {
    match val {
        Value::Object(map) => {
            if let Some(regular) = map.get("Regular") {
                extract_callee_from_regular(regular, trait_impls, out)?;
            }
            for child in map.values() {
                collect_regular_fun_callees(child, trait_impls, out)?;
            }
        }
        Value::Array(items) => {
            for child in items {
                collect_regular_fun_callees(child, trait_impls, out)?;
            }
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn extract_callee_from_regular(
    regular: &Value,
    trait_impls: &BTreeMap<usize, LlbcTraitImplMeta>,
    out: &mut BTreeSet<usize>,
) -> Result<()> {
    let Some(kind) = regular.get("kind") else {
        return Ok(());
    };
    if let Some(fun_id) = kind.get("Fun").and_then(Value::as_u64) {
        out.insert(fun_id as usize);
        return Ok(());
    }
    if let Some(tm) = kind.get("TraitMethod").and_then(Value::as_array) {
        return resolve_trait_method_callee(tm, trait_impls, out);
    }
    if let Some(tr) = kind.get("Trait").and_then(Value::as_array) {
        resolve_trait_ref_method_callee(tr, trait_impls, out);
    }
    Ok(())
}
