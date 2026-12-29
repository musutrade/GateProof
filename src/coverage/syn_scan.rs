use super::*;

pub(super) fn extract_active_cfg_attr_path(
    meta: &syn::Meta,
    filter: &ActiveCfgFilter,
    mod_name: &str,
    depth: usize,
) -> Result<Option<String>> {
    let items = parse_cfg_attr_meta_items(meta, mod_name, depth)?;
    let inner_items: Vec<&syn::Meta> = items.iter().skip(1).collect();
    if !metas_may_contain_path(&inner_items, filter, mod_name, depth + 1)? {
        return Ok(None);
    }
    match eval_cfg_meta(&items[0], filter) {
        Some(false) => Ok(None),
        None => bail!(
            "module `{mod_name}` uses `#[cfg_attr(..., path = ...)]` with an unevaluable cfg predicate; refusing to guess module source file"
        ),
        Some(true) => extract_path_from_inner_metas(&inner_items, filter, mod_name, depth + 1),
    }
}

pub(super) fn extract_path_from_inner_metas(
    inner_items: &[&syn::Meta],
    filter: &ActiveCfgFilter,
    mod_name: &str,
    next_depth: usize,
) -> Result<Option<String>> {
    let mut found = None;
    for inner in inner_items {
        match classify_mod_path_attr(inner.path()) {
            ModPathAttrKind::Path => {
                found = Some(parse_syn_path_str(inner, mod_name)?);
            }
            ModPathAttrKind::CfgAttr => {
                if let Some(s) = extract_active_cfg_attr_path(inner, filter, mod_name, next_depth)?
                {
                    found = Some(s);
                }
            }
            ModPathAttrKind::Ambiguous(path_str) => {
                bail!(
                    "unsupported multi-segment or qualified path/cfg_attr attribute `{path_str}` inside `#[cfg_attr]` on module `{mod_name}`"
                );
            }
            ModPathAttrKind::Other => {}
        }
    }
    Ok(found)
}

pub(super) fn parse_cfg_attr_meta_items(
    meta: &syn::Meta,
    mod_name: &str,
    depth: usize,
) -> Result<Vec<syn::Meta>> {
    if depth >= 16 {
        bail!("nested `#[cfg_attr]` depth limit exceeded on module `{mod_name}`");
    }
    let syn::Meta::List(list) = meta else {
        bail!("malformed `#[cfg_attr]` attribute on module `{mod_name}`");
    };
    let parsed = list
        .parse_args_with(Punctuated::<syn::Meta, Token![,]>::parse_terminated)
        .map_err(|e| {
            anyhow::anyhow!("cannot statically parse `#[cfg_attr]` on module `{mod_name}`: {e}")
        })?;
    if parsed.is_empty() {
        bail!("empty `#[cfg_attr()]` attribute on module `{mod_name}`");
    }
    Ok(parsed.into_iter().collect())
}

fn cfg_attr_may_contain_path(
    inner: &syn::Meta,
    filter: &ActiveCfgFilter,
    mod_name: &str,
    depth: usize,
) -> Result<bool> {
    let nested = parse_cfg_attr_meta_items(inner, mod_name, depth)?;
    if eval_cfg_meta(&nested[0], filter) == Some(false) {
        return Ok(false);
    }
    let nested_inner: Vec<&syn::Meta> = nested.iter().skip(1).collect();
    metas_may_contain_path(&nested_inner, filter, mod_name, depth + 1)
}

pub(super) fn metas_may_contain_path(
    items: &[&syn::Meta],
    filter: &ActiveCfgFilter,
    mod_name: &str,
    depth: usize,
) -> Result<bool> {
    for inner in items {
        match classify_mod_path_attr(inner.path()) {
            ModPathAttrKind::Path => return Ok(true),
            ModPathAttrKind::CfgAttr => {
                if cfg_attr_may_contain_path(inner, filter, mod_name, depth)? {
                    return Ok(true);
                }
            }
            ModPathAttrKind::Ambiguous(path_str) => {
                bail!(
                    "unsupported multi-segment or qualified path/cfg_attr attribute `{path_str}` inside `#[cfg_attr]` on module `{mod_name}`"
                );
            }
            ModPathAttrKind::Other => {}
        }
    }
    Ok(false)
}

pub(super) fn parse_syn_path_str(meta: &syn::Meta, mod_name: &str) -> Result<String> {
    if let syn::Meta::NameValue(nv) = meta {
        if let syn::Expr::Lit(expr_lit) = &nv.value {
            if let syn::Lit::Str(lit_str) = &expr_lit.lit {
                return Ok(lit_str.value());
            }
        }
    }
    bail!("unsupported non-literal `#[path]` attribute on module `{mod_name}`")
}

pub(super) fn is_excluded_by_active_cfg(attrs: &[Attribute], filter: &ActiveCfgFilter) -> bool {
    for attr in attrs {
        if !path_is_unraw_ident(attr.path(), "cfg") {
            continue;
        }
        if let Ok(meta) = attr.parse_args::<syn::Meta>() {
            if eval_cfg_meta(&meta, filter) == Some(false) {
                return true;
            }
        }
    }
    false
}

pub(super) fn eval_cfg_meta(meta: &syn::Meta, filter: &ActiveCfgFilter) -> Option<bool> {
    match meta {
        syn::Meta::Path(path) => {
            let ident = path_single_unraw_ident(path)?;
            if ident == "test" {
                Some(false)
            } else if filter.configured_cfg_keys.contains(&ident) {
                Some(filter.active_bare_cfgs.contains(&ident))
            } else {
                None
            }
        }
        syn::Meta::NameValue(nv) => eval_cfg_name_value(nv, filter),
        syn::Meta::List(list) => eval_cfg_list(list, filter),
    }
}

pub(super) fn eval_cfg_name_value(
    nv: &syn::MetaNameValue,
    filter: &ActiveCfgFilter,
) -> Option<bool> {
    let key = path_single_unraw_ident(&nv.path)?;
    let syn::Expr::Lit(expr_lit) = &nv.value else {
        return None;
    };
    let syn::Lit::Str(lit) = &expr_lit.lit else {
        return None;
    };
    let val = lit.value();
    if key == "feature" {
        return filter
            .features_known
            .then(|| filter.active_features.contains(&val));
    }
    if filter.configured_cfg_keys.contains(&key) {
        return Some(
            filter
                .active_kv_cfgs
                .get(&key)
                .is_some_and(|set| set.contains(&val)),
        );
    }
    None
}

pub(super) fn eval_cfg_list(list: &syn::MetaList, filter: &ActiveCfgFilter) -> Option<bool> {
    let op = path_single_unraw_ident(&list.path)?;
    let nested = list
        .parse_args_with(Punctuated::<syn::Meta, Token![,]>::parse_terminated)
        .ok()?;
    match op.as_str() {
        "not" if nested.len() == 1 => eval_cfg_meta(&nested[0], filter).map(|b| !b),
        "all" => eval_cfg_all(&nested, filter),
        "any" => eval_cfg_any(&nested, filter),
        _ => None,
    }
}

pub(super) fn eval_cfg_all(
    items: &Punctuated<syn::Meta, Token![,]>,
    filter: &ActiveCfgFilter,
) -> Option<bool> {
    let mut all_true = true;
    for item in items {
        match eval_cfg_meta(item, filter) {
            Some(false) => return Some(false),
            Some(true) => {}
            None => all_true = false,
        }
    }
    all_true.then_some(true)
}

pub(super) fn eval_cfg_any(
    items: &Punctuated<syn::Meta, Token![,]>,
    filter: &ActiveCfgFilter,
) -> Option<bool> {
    let mut all_false = true;
    for item in items {
        match eval_cfg_meta(item, filter) {
            Some(true) => return Some(true),
            Some(false) => {}
            None => all_false = false,
        }
    }
    all_false.then_some(false)
}

pub(super) fn merge_cfgs(inherited: &[String], attrs: &[Attribute]) -> Vec<String> {
    let mut out = inherited.to_vec();
    for attr in attrs {
        let Some(name) = path_single_unraw_ident(attr.path()) else {
            continue;
        };
        if !matches!(name.as_str(), "cfg" | "cfg_attr") {
            continue;
        }
        let text = attr_tokens_compact(attr);
        if text.is_empty() || matches!(text.as_str(), "test" | "r#test") {
            continue;
        }
        let formatted = format!("#[{name}({text})]");
        if !out.contains(&formatted) {
            out.push(formatted);
        }
    }
    out
}

pub(super) fn attr_tokens_compact(attr: &Attribute) -> String {
    match &attr.meta {
        syn::Meta::List(list) => list
            .tokens
            .to_string()
            .chars()
            .filter(|c| !c.is_whitespace())
            .collect(),
        _ => String::new(),
    }
}

pub(super) fn filter_syn_functions(
    all: BTreeMap<String, SynFunctionInfo>,
    cfg: &CoverageConfig,
) -> BTreeMap<String, SynFunctionInfo> {
    all.into_iter()
        .filter(|(_, info)| matches_coverage_filters(info, cfg))
        .collect()
}

pub(super) fn matches_coverage_filters(info: &SynFunctionInfo, cfg: &CoverageConfig) -> bool {
    if cfg.visibility == CoverageVisibility::Public && !info.is_public {
        return false;
    }
    if !cfg.include_paths.is_empty()
        && !cfg
            .include_paths
            .iter()
            .any(|pat| simple_glob_match(pat, &info.rel_file))
    {
        return false;
    }
    if cfg
        .exclude_paths
        .iter()
        .any(|pat| simple_glob_match(pat, &info.rel_file))
    {
        return false;
    }
    true
}

pub(super) fn simple_glob_match(pattern: &str, path: &str) -> bool {
    if let Some(prefix) = pattern.strip_suffix("/**") {
        return path == prefix || path.starts_with(&format!("{prefix}/"));
    }
    if let Some(prefix) = pattern.strip_suffix("/*") {
        if let Some(rest) = path.strip_prefix(&format!("{prefix}/")) {
            return !rest.contains('/');
        }
        return false;
    }
    pattern == path
}
