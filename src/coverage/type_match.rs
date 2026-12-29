use super::*;

pub(super) fn syn_self_type_compatible(syn_self: Option<&str>, canonical_self: &str) -> bool {
    let Some(ss) = syn_self else {
        return false;
    };
    rust_types_compatible(ss, canonical_self)
}

fn match_composite_rust_types(s: &str, c: &str) -> Option<bool> {
    if let Some((s_mut, s_inner)) = strip_ref_prefix(s) {
        return Some(match strip_ref_prefix(c) {
            Some((c_mut, c_inner)) if s_mut == c_mut => rust_types_compatible(s_inner, c_inner),
            _ => false,
        });
    }
    if strip_ref_prefix(c).is_some() {
        return Some(false);
    }
    if let (Some(s_elem), Some(c_elem)) = (strip_bracket_slice(s), strip_bracket_slice(c)) {
        return Some(rust_types_compatible(s_elem, c_elem));
    }
    if let (Some(s_elems), Some(c_elems)) = (strip_tuple_elems(s), strip_tuple_elems(c)) {
        return Some(
            s_elems.len() == c_elems.len()
                && s_elems
                    .iter()
                    .zip(c_elems.iter())
                    .all(|(a, b)| rust_types_compatible(a, b)),
        );
    }
    None
}

pub(super) fn rust_types_compatible(syn_ty: &str, canonical_ty: &str) -> bool {
    let s = syn_ty.trim();
    let c = canonical_ty.trim();
    if s == c {
        return true;
    }
    if let Some(matched) = match_composite_rust_types(s, c) {
        return matched;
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

fn try_skip_compiler_closure_impl(
    raw: &RawLlbcDecl,
    tr: &str,
    impl_self_type: Option<&str>,
) -> Option<SkippedDerivedHelperImpl> {
    let is_closure_method = raw.has_closure_segment
        || matches!(raw.method_name.as_str(), "call_once" | "call_mut" | "call");
    if !COMPILER_CLOSURE_TRAITS.contains(&tr) || !is_closure_method {
        return None;
    }
    Some(SkippedDerivedHelperImpl {
        reason: "compiler_closure".to_string(),
        trait_path: tr.to_string(),
        method: raw.method_name.clone(),
        self_type: impl_self_type.map(str::to_string),
        file: raw.rel_file.clone(),
        line: raw.line,
        col: raw.col,
    })
}

fn try_skip_standard_derive_impl(
    raw: &RawLlbcDecl,
    tr: &str,
    impl_self_type: Option<&str>,
    derive_sites: &[DeriveSite],
) -> Option<SkippedDerivedHelperImpl> {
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

pub(super) fn classify_compiler_or_derive_helper_impl(
    raw: &RawLlbcDecl,
    trait_full_path: Option<&str>,
    impl_self_type: Option<&str>,
    derive_sites: &[DeriveSite],
) -> Option<SkippedDerivedHelperImpl> {
    let tr = trait_full_path?;
    if let Some(skipped) = try_skip_compiler_closure_impl(raw, tr, impl_self_type) {
        return Some(skipped);
    }
    try_skip_standard_derive_impl(raw, tr, impl_self_type, derive_sites)
}

fn collect_llbc_files_in_dir(llbc_dir: &Path) -> Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    for entry in fs::read_dir(llbc_dir)? {
        let path = entry?.path();
        if path.extension().and_then(|e| e.to_str()) == Some("llbc") && path.is_file() {
            found.push(path);
        }
    }
    found.sort();
    Ok(found)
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
    let mut found = collect_llbc_files_in_dir(&llbc_dir)?;
    match found.len() {
        1 => Ok(found.remove(0)),
        0 => bail!("no `.llbc` file generated under {}", llbc_dir.display()),
        n => bail!(
            "ambiguous Charon LLBC output: found {n} `.llbc` files under {} and none matched `{crate_ident}.llbc`",
            llbc_dir.display()
        ),
    }
}
