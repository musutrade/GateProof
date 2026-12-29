use super::*;

pub(super) fn resolve_trait_method_callee(
    tm: &[Value],
    trait_impls: &BTreeMap<usize, LlbcTraitImplMeta>,
    out: &mut BTreeSet<usize>,
) -> Result<()> {
    // Verify BOTH explicit fun_id (`tm[2]`) AND method selector (`tm[1]` under `TraitImpl`).
    // If both resolve and disagree, fail closed rather than emitting a fabricated call edge.
    let explicit_fun_id = tm.get(2).and_then(Value::as_u64).map(|v| v as usize);
    let selector_fun_id = extract_trait_impl_id_from_ref(tm.first())
        .and_then(|ti_id| trait_impls.get(&ti_id))
        .and_then(|meta| lookup_impl_method_exact(meta, tm.get(1)));

    match (explicit_fun_id, selector_fun_id) {
        (Some(explicit_id), Some(sel_id)) if explicit_id != sel_id => {
            bail!(
                "contradictory LLBC `TraitMethod` callee identities: explicit fun_id `{explicit_id}` disagrees with selector-resolved fun_id `{sel_id}`"
            );
        }
        (Some(id), _) | (None, Some(id)) => {
            out.insert(id);
            Ok(())
        }
        (None, None) => Ok(()),
    }
}

pub(super) fn resolve_trait_ref_method_callee(
    tr: &[Value],
    trait_impls: &BTreeMap<usize, LlbcTraitImplMeta>,
    out: &mut BTreeSet<usize>,
) {
    let Some(ti_id) = extract_trait_impl_id_from_ref(tr.first()) else {
        return;
    };
    let Some(meta) = trait_impls.get(&ti_id) else {
        return;
    };
    if let Some(fun_id) = lookup_impl_method_exact(meta, tr.get(1)) {
        out.insert(fun_id);
    }
}

pub(super) fn extract_trait_impl_id_from_ref(tr_ref: Option<&Value>) -> Option<usize> {
    let raw = tr_ref?;
    let val = raw
        .get("Value")
        .and_then(Value::as_array)
        .and_then(|arr| arr.get(1))
        .unwrap_or(raw);
    val.get("kind")
        .and_then(|k| k.get("TraitImpl"))
        .and_then(|ti| ti.get("id"))
        .and_then(Value::as_u64)
        .map(|v| v as usize)
}

pub(super) fn lookup_impl_method_exact(
    meta: &LlbcTraitImplMeta,
    selector: Option<&Value>,
) -> Option<usize> {
    let sel = selector?;
    if let Some(name) = sel.as_str() {
        return meta.methods_by_name.get(name).copied();
    }
    if let Some(idx) = sel.as_u64() {
        return meta.methods_by_index.get(&(idx as usize)).copied();
    }
    None
}

pub(super) enum ResolvedLlbcOutcome {
    Keep {
        path: String,
        synthetic_trait_impl: bool,
    },
    SkipDerived(SkippedDerivedHelperImpl),
}

pub(super) fn resolve_and_link_llbc_decls(
    raw_decls: &[RawLlbcDecl],
    all_syn_fns: &BTreeMap<String, SynFunctionInfo>,
    derive_sites: &[DeriveSite],
    trait_decls: &BTreeMap<usize, LlbcTraitDeclMeta>,
    trait_impls: &BTreeMap<usize, LlbcTraitImplMeta>,
) -> Result<(
    BTreeMap<String, LlbcFunctionInfo>,
    Vec<SkippedDerivedHelperImpl>,
)> {
    let mut index_to_path: BTreeMap<usize, (String, bool)> = BTreeMap::new();
    let mut seen_paths = BTreeSet::new();
    let mut skipped_derived = Vec::new();

    for raw in raw_decls {
        match resolve_single_llbc_path(raw, all_syn_fns, derive_sites, trait_decls, trait_impls)? {
            ResolvedLlbcOutcome::SkipDerived(item) => {
                skipped_derived.push(item);
            }
            ResolvedLlbcOutcome::Keep {
                path: resolved_path,
                synthetic_trait_impl,
            } => {
                if !seen_paths.insert(resolved_path.clone()) {
                    bail!(
                        "duplicate resolved Charon LLBC function path `{resolved_path}` (ambiguous inherent/trait impl or overload)"
                    );
                }
                index_to_path.insert(raw.decl_index, (resolved_path, synthetic_trait_impl));
            }
        }
    }

    let mut out = BTreeMap::new();
    for raw in raw_decls {
        let Some((path, synthetic_trait_impl)) = index_to_path.get(&raw.decl_index).cloned() else {
            continue;
        };
        let direct_callees: BTreeSet<String> = raw
            .callee_indices
            .iter()
            .filter_map(|callee_idx| index_to_path.get(callee_idx).map(|(p, _)| p.clone()))
            .filter(|callee| callee != &path)
            .collect();
        let (trait_path, self_type_path) =
            extract_llbc_trait_identity(raw, trait_decls, trait_impls);
        out.insert(
            path.clone(),
            LlbcFunctionInfo {
                path,
                rel_file: raw.rel_file.clone(),
                line: raw.line,
                col: raw.col,
                trait_path,
                self_type_path,
                synthetic_trait_impl,
                direct_callees,
            },
        );
    }
    Ok((out, skipped_derived))
}

pub(super) fn extract_llbc_trait_identity(
    raw: &RawLlbcDecl,
    trait_decls: &BTreeMap<usize, LlbcTraitDeclMeta>,
    trait_impls: &BTreeMap<usize, LlbcTraitImplMeta>,
) -> (Option<String>, Option<String>) {
    let LlbcImplKind::Trait(ti_id) = raw.impl_kind else {
        return (None, None);
    };
    let Some(impl_meta) = trait_impls.get(&ti_id) else {
        return (None, None);
    };
    let trait_path = trait_decls
        .get(&impl_meta.trait_decl_id)
        .map(|td| td.full_path.clone());
    (trait_path, impl_meta.self_type_path.clone())
}

pub(super) fn resolve_single_llbc_path(
    raw: &RawLlbcDecl,
    all_syn_fns: &BTreeMap<String, SynFunctionInfo>,
    derive_sites: &[DeriveSite],
    trait_decls: &BTreeMap<usize, LlbcTraitDeclMeta>,
    trait_impls: &BTreeMap<usize, LlbcTraitImplMeta>,
) -> Result<ResolvedLlbcOutcome> {
    match raw.impl_kind {
        LlbcImplKind::Free => Ok(ResolvedLlbcOutcome::Keep {
            path: raw.path_parts.join("::"),
            synthetic_trait_impl: false,
        }),
        LlbcImplKind::Inherent => {
            resolve_inherent_llbc_path(raw, all_syn_fns).map(|path| ResolvedLlbcOutcome::Keep {
                path,
                synthetic_trait_impl: false,
            })
        }
        LlbcImplKind::Trait(ti_id) => resolve_trait_llbc_path(
            raw,
            ti_id,
            all_syn_fns,
            derive_sites,
            trait_decls,
            trait_impls,
        ),
    }
}

pub(super) fn resolve_inherent_llbc_path(
    raw: &RawLlbcDecl,
    all_syn_fns: &BTreeMap<String, SynFunctionInfo>,
) -> Result<String> {
    let Some(rel_file) = raw.rel_file.as_deref() else {
        bail!(
            "LLBC inherent impl method `{}` (fun_decl[{}]) lacks source file span; cannot disambiguate safely",
            raw.method_name,
            raw.decl_index
        );
    };
    let Some(line) = raw.line else {
        bail!(
            "LLBC inherent impl method `{}` in `{rel_file}` lacks line span; cannot disambiguate safely",
            raw.method_name
        );
    };

    let mut line_matches: Vec<&SynFunctionInfo> = all_syn_fns
        .values()
        .filter(|s| {
            s.is_inherent_impl
                && s.fn_name == raw.method_name
                && s.rel_file == rel_file
                && s.line == line
        })
        .collect();

    if line_matches.len() > 1 {
        if let Some(col) = raw.col {
            line_matches.retain(|s| s.col >= col && s.col <= col.saturating_add(16));
        }
    }

    match line_matches.len() {
        1 => Ok(line_matches[0].path.clone()),
        0 => bail!(
            "LLBC inherent impl method `{}` at `{rel_file}:{line}` could not be uniquely matched to any `syn` inherent impl method",
            raw.method_name
        ),
        n => bail!(
            "ambiguous LLBC inherent impl method `{}` at `{rel_file}:{line}` matched {n} `syn` methods",
            raw.method_name
        ),
    }
}

pub(super) fn resolve_trait_llbc_path(
    raw: &RawLlbcDecl,
    ti_id: usize,
    all_syn_fns: &BTreeMap<String, SynFunctionInfo>,
    derive_sites: &[DeriveSite],
    trait_decls: &BTreeMap<usize, LlbcTraitDeclMeta>,
    trait_impls: &BTreeMap<usize, LlbcTraitImplMeta>,
) -> Result<ResolvedLlbcOutcome> {
    let impl_meta = trait_impls.get(&ti_id);
    let trait_full_path = impl_meta
        .and_then(|meta| trait_decls.get(&meta.trait_decl_id))
        .map(|td| td.full_path.as_str());
    let impl_self_type = impl_meta.and_then(|meta| meta.self_type_path.as_deref());

    if let Some(matched) =
        match_syn_trait_method(raw, trait_full_path, impl_self_type, all_syn_fns)?
    {
        return Ok(ResolvedLlbcOutcome::Keep {
            path: matched,
            synthetic_trait_impl: false,
        });
    }

    if let Some(skipped) =
        classify_compiler_or_derive_helper_impl(raw, trait_full_path, impl_self_type, derive_sites)
    {
        return Ok(ResolvedLlbcOutcome::SkipDerived(skipped));
    }

    // Fail-closed: any unmatched local non-derive trait impl MUST remain visible as an unmapped
    // `llbc_only` function instead of being silently skipped, AND is marked `synthetic_trait_impl`
    // so it can NEVER be bound as 3-way verified or marked covered without a real `syn` record.
    let prefix = if raw.path_parts.len() > 1 {
        raw.path_parts[..raw.path_parts.len() - 1].join("::")
    } else {
        raw.path_parts.join("::")
    };
    let trait_label = trait_full_path.unwrap_or("UnknownTrait");
    let self_label = impl_self_type.unwrap_or("impl");
    Ok(ResolvedLlbcOutcome::Keep {
        path: format!(
            "{prefix}::<{self_label}#{ti_id} as {trait_label}>::{}",
            raw.method_name
        ),
        synthetic_trait_impl: true,
    })
}

pub(super) fn match_syn_trait_method(
    raw: &RawLlbcDecl,
    trait_full_path: Option<&str>,
    impl_self_type: Option<&str>,
    all_syn_fns: &BTreeMap<String, SynFunctionInfo>,
) -> Result<Option<String>> {
    // Fail-closed: require verified file, line, column, LLBC `trait_full_path`, and LLBC
    // `impl_self_type` before binding a business trait impl to a `syn` entry; NEVER presume
    // compatibility via `unwrap_or(true)` when any key identity piece is missing.
    let (Some(rel_file), Some(line), Some(col), Some(trait_fp), Some(self_ty)) = (
        raw.rel_file.as_deref(),
        raw.line,
        raw.col,
        trait_full_path,
        impl_self_type,
    ) else {
        return Ok(None);
    };
    let matches: Vec<&SynFunctionInfo> = all_syn_fns
        .values()
        .filter(|s| {
            s.is_trait_impl
                && s.fn_name == raw.method_name
                && s.rel_file == rel_file
                && s.line == line
                && trait_paths_compatible(s.trait_path.as_deref(), Some(trait_fp))
                && syn_self_type_compatible(s.self_type.as_deref(), self_ty)
                && s.col >= col
                && s.col <= col.saturating_add(16)
        })
        .collect();
    match matches.len() {
        0 => Ok(None),
        1 => Ok(Some(matches[0].path.clone())),
        n => bail!(
            "ambiguous LLBC trait impl method `{}` at `{rel_file}:{line}` matched {n} `syn` trait impl methods",
            raw.method_name
        ),
    }
}

pub(super) fn syn_self_type_compatible(syn_self: Option<&str>, canonical_self: &str) -> bool {
    let Some(ss) = syn_self else {
        return false;
    };
    rust_types_compatible(ss, canonical_self)
}

pub(super) fn rust_types_compatible(syn_ty: &str, canonical_ty: &str) -> bool {
    let s = syn_ty.trim();
    let c = canonical_ty.trim();
    if s == c {
        return true;
    }
    if let Some((s_mut, s_inner)) = strip_ref_prefix(s) {
        return match strip_ref_prefix(c) {
            Some((c_mut, c_inner)) if s_mut == c_mut => rust_types_compatible(s_inner, c_inner),
            _ => false,
        };
    }
    if strip_ref_prefix(c).is_some() {
        return false;
    }
    if let (Some(s_elem), Some(c_elem)) = (strip_bracket_slice(s), strip_bracket_slice(c)) {
        return rust_types_compatible(s_elem, c_elem);
    }
    if let (Some(s_elems), Some(c_elems)) = (strip_tuple_elems(s), strip_tuple_elems(c)) {
        return s_elems.len() == c_elems.len()
            && s_elems
                .iter()
                .zip(c_elems.iter())
                .all(|(a, b)| rust_types_compatible(a, b));
    }
    compare_generic_paths(s, c)
}

pub(super) fn strip_ref_prefix(ty: &str) -> Option<(bool, &str)> {
    let rest = ty.trim().strip_prefix('&')?.trim_start();
    let after_lt = if rest.starts_with('\'') {
        rest.split_once(char::is_whitespace)
            .map(|(_, r)| r.trim_start())
            .unwrap_or("")
    } else {
        rest
    };
    if let Some(m) = after_lt.strip_prefix("mut ") {
        Some((true, m.trim_start()))
    } else {
        Some((false, after_lt))
    }
}

pub(super) fn strip_bracket_slice(ty: &str) -> Option<&str> {
    let inner = ty.strip_prefix('[')?.strip_suffix(']')?;
    (!inner.contains(';')).then_some(inner.trim())
}

pub(super) fn strip_tuple_elems(ty: &str) -> Option<Vec<&str>> {
    let inner = ty.strip_prefix('(')?.strip_suffix(')')?;
    Some(split_top_level_commas(inner))
}

pub(super) fn compare_generic_paths(syn_ty: &str, canonical_ty: &str) -> bool {
    let (s_base, s_args) = split_top_level_generics(syn_ty);
    let (c_base, c_args) = split_top_level_generics(canonical_ty);
    if !path_segments_compatible(s_base.trim(), c_base.trim()) {
        return false;
    }
    let s_ty_args: Vec<&str> = s_args
        .into_iter()
        .filter(|a| !a.trim().starts_with('\''))
        .collect();
    let c_ty_args: Vec<&str> = c_args
        .into_iter()
        .filter(|a| !a.trim().starts_with('\''))
        .collect();
    if s_ty_args.len() != c_ty_args.len() {
        return false;
    }
    s_ty_args
        .iter()
        .zip(c_ty_args.iter())
        .all(|(a, b)| rust_types_compatible(a, b))
}

pub(super) fn path_segments_compatible(syn_base: &str, canonical_base: &str) -> bool {
    if syn_base == canonical_base {
        return true;
    }
    let syn_segs: Vec<&str> = syn_base.split("::").filter(|s| !s.is_empty()).collect();
    let can_segs: Vec<&str> = canonical_base
        .split("::")
        .filter(|s| !s.is_empty())
        .collect();
    if syn_segs.is_empty() || syn_segs.len() > can_segs.len() {
        return false;
    }
    can_segs[can_segs.len() - syn_segs.len()..] == syn_segs[..]
}

pub(super) fn split_top_level_generics(ty: &str) -> (&str, Vec<&str>) {
    let Some(lt) = ty.find('<') else {
        return (ty, Vec::new());
    };
    let Some(gt) = ty.rfind('>') else {
        return (ty, Vec::new());
    };
    if gt <= lt {
        return (ty, Vec::new());
    }
    (&ty[..lt], split_top_level_commas(&ty[lt + 1..gt]))
}

pub(super) fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let piece = s[start..idx].trim();
                if !piece.is_empty() {
                    parts.push(piece);
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

pub(super) fn trait_paths_compatible(syn_trait: Option<&str>, llbc_trait: Option<&str>) -> bool {
    let (Some(syn_tr), Some(llbc_tr)) = (syn_trait, llbc_trait) else {
        return false;
    };
    compare_generic_paths(syn_tr.trim(), llbc_tr.trim())
}

pub(super) fn classify_compiler_or_derive_helper_impl(
    raw: &RawLlbcDecl,
    trait_full_path: Option<&str>,
    impl_self_type: Option<&str>,
    derive_sites: &[DeriveSite],
) -> Option<SkippedDerivedHelperImpl> {
    let tr = trait_full_path?;
    if COMPILER_CLOSURE_TRAITS.contains(&tr)
        && (raw.has_closure_segment
            || matches!(raw.method_name.as_str(), "call_once" | "call_mut" | "call"))
    {
        return Some(SkippedDerivedHelperImpl {
            reason: "compiler_closure".to_string(),
            trait_path: tr.to_string(),
            method: raw.method_name.clone(),
            self_type: impl_self_type.map(str::to_string),
            file: raw.rel_file.clone(),
            line: raw.line,
            col: raw.col,
        });
    }
    if !STANDARD_DERIVE_TRAITS.contains(&tr) {
        return None;
    }
    // Fail-closed: require verified LLBC `Self` type; NEVER assume `unwrap_or(true)` or fabricate
    // a target type when LLBC `self_type_path` is missing.
    let self_ty = impl_self_type?;
    let (file, line) = (raw.rel_file.as_deref()?, raw.line?);
    let _matched_site = derive_sites.iter().find(|site| {
        site.matches_span(file, line, raw.col)
            && site.matches_derived_trait(tr)
            && site.matches_target_type(self_ty)
    })?;
    Some(SkippedDerivedHelperImpl {
        reason: "derive_macro".to_string(),
        trait_path: tr.to_string(),
        method: raw.method_name.clone(),
        self_type: Some(self_ty.to_string()),
        file: Some(file.to_string()),
        line: Some(line),
        col: raw.col,
    })
}

pub(super) fn find_llbc_file(crate_dir: &Path, crate_ident: &str) -> Result<PathBuf> {
    let llbc_dir = crate_dir.join("proofs").join("lean").join("llbc");
    let preferred = llbc_dir.join(format!("{crate_ident}.llbc"));
    if preferred.is_file() {
        return Ok(preferred);
    }
    if !llbc_dir.is_dir() {
        bail!(
            "Charon LLBC directory not found at {} (cannot verify obligation coverage)",
            llbc_dir.display()
        );
    }
    let mut found = Vec::new();
    for entry in fs::read_dir(&llbc_dir)? {
        let path = entry?.path();
        if path.extension().and_then(|e| e.to_str()) == Some("llbc") && path.is_file() {
            found.push(path);
        }
    }
    found.sort();
    match found.len() {
        1 => Ok(found.remove(0)),
        0 => bail!("no `.llbc` file generated under {}", llbc_dir.display()),
        n => bail!(
            "ambiguous Charon LLBC output: found {n} `.llbc` files under {} and none matched `{crate_ident}.llbc`",
            llbc_dir.display()
        ),
    }
}

pub struct CoverageEvalInput<'a> {
    pub contract: &'a ResolvedContract,
    pub baseline_contract: Option<&'a ResolvedContract>,
    pub syn_fns: &'a BTreeMap<String, SynFunctionInfo>,
    pub llbc_fns: &'a BTreeMap<String, LlbcFunctionInfo>,
    pub llbc_path: Option<&'a Path>,
    pub skipped_derived_helper_impls: &'a [SkippedDerivedHelperImpl],
    pub lean_const_by_function: &'a BTreeMap<String, String>,
    pub proved_theorems: &'a BTreeSet<String>,
    pub elaborated_type_constants: &'a BTreeMap<String, BTreeSet<String>>,
}

/// Align every discovered Charon LLBC function/impl strictly 1-to-1 to its exact Lean
/// fully-qualified constant name extracted from the assembled Lean modules.
/// Never fuzzy-matches by short method name, never blindly accepts missing Rust doc identity,
/// and enforces strict reverse uniqueness (rejecting any many-to-one or ambiguous binding).
pub fn build_lean_const_map(
    llbc_fns: &BTreeMap<String, LlbcFunctionInfo>,
    all_syn_fns: &BTreeMap<String, SynFunctionInfo>,
    extracted_decls: &[ExtractedLeanDecl],
) -> Result<BTreeMap<String, String>> {
    let mut map = BTreeMap::new();
    let mut reverse_seen: BTreeMap<String, String> = BTreeMap::new();
    for (func_path, llbc) in llbc_fns {
        let syn_info = all_syn_fns.get(func_path);
        let is_trait_impl =
            syn_info.map(|s| s.is_trait_impl).unwrap_or(false) || func_path.contains(" as ");
        let resolved = if is_trait_impl {
            match_trait_impl_lean_const(func_path, llbc, syn_info, extracted_decls)?
        } else {
            match_non_trait_lean_const(func_path, llbc, extracted_decls)?
        };
        if let Some(fqn) = resolved {
            if let Some(prev_fn) = reverse_seen.insert(fqn.clone(), func_path.clone()) {
                bail!(
                    "ambiguous many-to-one Lean constant binding: `{prev_fn}` and `{func_path}` both resolved to `{fqn}`"
                );
            }
            map.insert(func_path.clone(), fqn);
        }
    }
    Ok(map)
}

pub(super) fn match_non_trait_lean_const(
    func_path: &str,
    llbc: &LlbcFunctionInfo,
    extracted_decls: &[ExtractedLeanDecl],
) -> Result<Option<String>> {
    let expected = func_path.replace("::", ".");
    if extracted_decls.is_empty() || extracted_decls.iter().any(|d| d.lean_fqn == expected) {
        return Ok(Some(expected));
    }
    match_by_exact_span(llbc, func_path, extracted_decls)
}

pub(super) struct VerifiedTraitIdentity<'a> {
    pub(super) file: &'a str,
    pub(super) line: usize,
    pub(super) col: usize,
    pub(super) llbc_self: &'a str,
    pub(super) llbc_trait: &'a str,
    pub(super) syn_self: &'a str,
    pub(super) syn_trait: &'a str,
}

pub(super) fn require_verified_trait_identity<'a>(
    func_path: &str,
    llbc: &'a LlbcFunctionInfo,
    syn_info: Option<&'a SynFunctionInfo>,
) -> Result<Option<VerifiedTraitIdentity<'a>>> {
    let (Some(file), Some(line), Some(col)) = (llbc.rel_file.as_deref(), llbc.line, llbc.col)
    else {
        bail!(
            "business trait impl `{func_path}` lacks complete source span (file/line/col); refusing unverified Lean constant binding"
        );
    };
    let Some(llbc_self) = llbc.self_type_path.as_deref() else {
        bail!(
            "business trait impl `{func_path}` lacks verified LLBC Self type identity; refusing unverified Lean constant binding"
        );
    };
    let Some(llbc_trait) = llbc.trait_path.as_deref() else {
        bail!(
            "business trait impl `{func_path}` lacks verified LLBC trait path identity; refusing unverified Lean constant binding"
        );
    };
    // If `all_syn_fns` has no real `syn` record (synthetic key / missing syn identity), NEVER bind
    // a Lean constant as 3-way verified; return `Ok(None)` so coverage retains visibility of the
    // `llbc_only` gap while guaranteeing it can never pass grounding or verification.
    if llbc.synthetic_trait_impl {
        return Ok(None);
    }
    let Some(syn) = syn_info else {
        return Ok(None);
    };
    let (Some(syn_self), Some(syn_trait)) = (syn.self_type.as_deref(), syn.trait_path.as_deref())
    else {
        bail!(
            "business trait impl `{func_path}` lacks syn Self/trait identity; refusing unverified Lean constant binding"
        );
    };
    Ok(Some(VerifiedTraitIdentity {
        file,
        line,
        col,
        llbc_self,
        llbc_trait,
        syn_self,
        syn_trait,
    }))
}

pub(super) fn match_trait_impl_lean_const(
    func_path: &str,
    llbc: &LlbcFunctionInfo,
    syn_info: Option<&SynFunctionInfo>,
    decls: &[ExtractedLeanDecl],
) -> Result<Option<String>> {
    if decls.is_empty() {
        return Ok(None);
    }
    let Some(method_name) = func_path.rsplit("::").next() else {
        bail!("malformed trait impl function path `{func_path}`");
    };
    let method_suffix = format!(".{method_name}");
    let Some(id) = require_verified_trait_identity(func_path, llbc, syn_info)? else {
        return Ok(None);
    };

    let line_candidates: Vec<&ExtractedLeanDecl> = decls
        .iter()
        .filter(|d| {
            d.lean_fqn.ends_with(&method_suffix)
                && d.lean_fqn.contains(".Insts.")
                && d.source_file.as_deref() == Some(id.file)
                && d.source_line == Some(id.line)
        })
        .collect();

    if let Some(missing) = line_candidates.iter().find(|d| d.rust_doc_path.is_none()) {
        bail!(
            "extracted Lean trait impl `{}` matching `{func_path}` at `{}:{}` lacks Rust doc identity; refusing unverified binding",
            missing.lean_fqn,
            id.file,
            id.line
        );
    }

    let matches: Vec<&ExtractedLeanDecl> = line_candidates
        .into_iter()
        .filter(|d| {
            d.source_col == Some(id.col)
                && d.rust_doc_path
                    .as_deref()
                    .map(|doc| doc_matches_trait_identity(doc, &id))
                    .unwrap_or(false)
        })
        .collect();

    match matches.len() {
        1 => Ok(Some(matches[0].lean_fqn.clone())),
        0 => bail!(
            "business trait impl `{func_path}` at `{}:{}:{}` failed exact column/doc identity match against extracted Lean declarations; refusing unverified binding",
            id.file,
            id.line,
            id.col
        ),
        n => bail!(
            "ambiguous Lean constant mapping for trait impl `{func_path}` at `{}:{}:{}`: matched {n} declarations",
            id.file,
            id.line,
            id.col
        ),
    }
}

pub(super) fn col_compatible(llbc_col: Option<usize>, lean_col: Option<usize>) -> bool {
    match (llbc_col, lean_col) {
        (Some(a), Some(b)) => a == b,
        _ => true,
    }
}

pub(super) fn doc_matches_trait_identity(doc: &str, id: &VerifiedTraitIdentity<'_>) -> bool {
    let Some((doc_trait, doc_self)) = parse_impl_doc_trait_and_target(doc) else {
        return false;
    };
    // Cross-check LLBC's full qualified Self and Trait identity against Lean doc (so a short
    // `syn` name like `use b::Policy; impl Evaluator for Policy` NEVER loses `qual_demo::b::Policy`
    // and cannot bind to `qual_demo::a::Policy`).
    if !rust_types_compatible(id.llbc_self, doc_self)
        || !rust_types_compatible(doc_self, id.llbc_self)
    {
        return false;
    }
    if !llbc_trait_matches_doc(id.llbc_trait, doc_trait) {
        return false;
    }
    if !rust_types_compatible(id.syn_self, doc_self) {
        return false;
    }
    if !trait_paths_compatible(Some(id.syn_trait), Some(doc_trait)) {
        return false;
    }
    true
}

pub(super) fn llbc_trait_matches_doc(llbc_trait: &str, doc_trait: &str) -> bool {
    let (llbc_base, llbc_args) = split_top_level_generics(llbc_trait.trim());
    let (doc_base, _doc_args) = split_top_level_generics(doc_trait.trim());
    if llbc_args.is_empty() {
        llbc_base.trim() == doc_base.trim()
    } else {
        compare_generic_paths(llbc_trait.trim(), doc_trait.trim())
            && compare_generic_paths(doc_trait.trim(), llbc_trait.trim())
    }
}

pub(super) fn match_by_exact_span(
    llbc: &LlbcFunctionInfo,
    func_path: &str,
    decls: &[ExtractedLeanDecl],
) -> Result<Option<String>> {
    let Some(method_name) = func_path.rsplit("::").next() else {
        return Ok(None);
    };
    let method_suffix = format!(".{method_name}");
    let (Some(file), Some(line)) = (llbc.rel_file.as_deref(), llbc.line) else {
        return Ok(None);
    };
    let matches: Vec<&ExtractedLeanDecl> = decls
        .iter()
        .filter(|d| {
            (d.lean_fqn == method_name || d.lean_fqn.ends_with(&method_suffix))
                && d.source_file.as_deref() == Some(file)
                && d.source_line == Some(line)
                && col_compatible(llbc.col, d.source_col)
        })
        .collect();
    match matches.len() {
        0 => Ok(None),
        1 => Ok(Some(matches[0].lean_fqn.clone())),
        n => bail!(
            "ambiguous Lean constant span mapping for `{func_path}` at `{file}:{line}`: matched {n} declarations"
        ),
    }
}
