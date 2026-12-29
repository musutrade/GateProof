use super::*;

pub(super) fn parse_impl_doc_trait_and_target(doc: &str) -> Option<(&str, &str)> {
    let start = doc.find("{impl ")?;
    let rest = &doc[start + "{impl ".len()..];
    let end = rest.find('}')?;
    let inside = &rest[..end];
    let (trait_part, target_part) = inside.split_once(" for ")?;
    let trait_path = trait_part.trim();
    let target_ty = target_part.trim();
    (!trait_path.is_empty() && !target_ty.is_empty()).then_some((trait_path, target_ty))
}

#[derive(Debug, Clone, Default)]
pub struct ActiveCfgFilter {
    pub features_known: bool,
    pub active_features: BTreeSet<String>,
    pub configured_cfg_keys: BTreeSet<String>,
    pub active_bare_cfgs: BTreeSet<String>,
    pub active_kv_cfgs: BTreeMap<String, BTreeSet<String>>,
}

impl ActiveCfgFilter {
    pub fn from_resolved(features: &[String], cfgs: &[String]) -> Self {
        let mut out = Self {
            features_known: true,
            active_features: features.iter().cloned().collect(),
            configured_cfg_keys: BTreeSet::new(),
            active_bare_cfgs: BTreeSet::new(),
            active_kv_cfgs: BTreeMap::new(),
        };
        for raw in cfgs {
            if let Some((k, v)) = raw.split_once('=') {
                let key = k.trim().to_string();
                let val = v.trim().trim_matches('"').to_string();
                out.configured_cfg_keys.insert(key.clone());
                out.active_kv_cfgs.entry(key).or_default().insert(val);
            } else {
                let key = raw.trim().to_string();
                if !key.is_empty() {
                    out.configured_cfg_keys.insert(key.clone());
                    out.active_bare_cfgs.insert(key);
                }
            }
        }
        out
    }
}

pub fn scan_rust_crate_full(
    crate_root: &Path,
    crate_ident: &str,
    coverage_cfg: &CoverageConfig,
) -> Result<SynCrateScan> {
    scan_rust_crate_full_with_cfg(
        crate_root,
        crate_ident,
        coverage_cfg,
        &ActiveCfgFilter::default(),
    )
}

pub fn scan_rust_crate_full_with_cfg(
    crate_root: &Path,
    crate_ident: &str,
    coverage_cfg: &CoverageConfig,
    cfg_filter: &ActiveCfgFilter,
) -> Result<SynCrateScan> {
    let entry_files = resolve_crate_entry_files(crate_root)?;
    let mut all_fns = BTreeMap::new();
    let mut derive_sites = Vec::new();
    for entry in entry_files {
        let mod_prefix = vec![crate_ident.to_string()];
        scan_rust_file(
            crate_root,
            &entry,
            true,
            &mod_prefix,
            &[],
            cfg_filter,
            &mut all_fns,
            &mut derive_sites,
        )?;
    }
    let filtered_fns = filter_syn_functions(all_fns.clone(), coverage_cfg);
    Ok(SynCrateScan {
        filtered_fns,
        all_fns,
        derive_sites,
    })
}

pub(super) fn resolve_crate_entry_files(crate_root: &Path) -> Result<Vec<PathBuf>> {
    let manifest_path = crate_root.join("Cargo.toml");
    let raw = fs::read_to_string(&manifest_path)
        .with_context(|| format!("failed to read {}", manifest_path.display()))?;
    let parsed: toml::Value = toml::from_str(&raw)
        .with_context(|| format!("invalid TOML at {}", manifest_path.display()))?;

    let mut entries = Vec::new();
    if let Some(lib_rel) = parsed
        .get("lib")
        .and_then(|l| l.get("path"))
        .and_then(toml::Value::as_str)
    {
        entries.push(crate_root.join(lib_rel));
    } else if crate_root.join("src/lib.rs").is_file() {
        entries.push(crate_root.join("src/lib.rs"));
    }

    if crate_root.join("src/main.rs").is_file() && entries.is_empty() {
        entries.push(crate_root.join("src/main.rs"));
    }

    if entries.is_empty() {
        bail!(
            "no crate root source (`src/lib.rs`, `[lib].path`, or `src/main.rs`) found under {}",
            crate_root.display()
        );
    }
    Ok(entries)
}

#[derive(Clone, Copy)]
pub(super) struct SynModDirScope<'a> {
    pub(super) attr_base: &'a Path,
    pub(super) inline_child_base: &'a Path,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn scan_rust_file(
    crate_root: &Path,
    file_path: &Path,
    is_mod_rs: bool,
    mod_prefix: &[String],
    inherited_cfgs: &[String],
    cfg_filter: &ActiveCfgFilter,
    out: &mut BTreeMap<String, SynFunctionInfo>,
    derive_sites: &mut Vec<DeriveSite>,
) -> Result<()> {
    let src = fs::read_to_string(file_path)
        .with_context(|| format!("failed to read Rust source {}", file_path.display()))?;
    let parsed = syn::parse_file(&src)
        .with_context(|| format!("syn failed to parse Rust source {}", file_path.display()))?;
    let rel_file = file_path
        .strip_prefix(crate_root)
        .unwrap_or(file_path)
        .to_string_lossy()
        .replace('\\', "/");
    let attr_base = file_path.parent().unwrap_or_else(|| Path::new("."));
    let inline_child_base = if is_mod_rs {
        attr_base.to_path_buf()
    } else {
        match file_path.file_stem() {
            Some(stem) => attr_base.join(stem),
            None => attr_base.to_path_buf(),
        }
    };
    let scope = SynModDirScope {
        attr_base,
        inline_child_base: &inline_child_base,
    };

    scan_items(
        crate_root,
        file_path,
        &rel_file,
        scope,
        &parsed.items,
        mod_prefix,
        inherited_cfgs,
        cfg_filter,
        out,
        derive_sites,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn scan_items(
    crate_root: &Path,
    current_file: &Path,
    rel_file: &str,
    scope: SynModDirScope<'_>,
    items: &[Item],
    mod_prefix: &[String],
    inherited_cfgs: &[String],
    cfg_filter: &ActiveCfgFilter,
    out: &mut BTreeMap<String, SynFunctionInfo>,
    derive_sites: &mut Vec<DeriveSite>,
) -> Result<()> {
    for item in items {
        match item {
            Item::Fn(func) => {
                record_free_fn(func, rel_file, mod_prefix, inherited_cfgs, cfg_filter, out)?;
            }
            Item::Impl(item_impl) => {
                record_impl_fns(
                    item_impl,
                    rel_file,
                    mod_prefix,
                    inherited_cfgs,
                    cfg_filter,
                    out,
                )?;
            }
            Item::Struct(s) => {
                if !is_excluded_by_active_cfg(&s.attrs, cfg_filter) {
                    collect_derive_sites(
                        &s.attrs,
                        rel_file,
                        mod_prefix,
                        &ident_unraw(&s.ident),
                        derive_sites,
                    );
                }
            }
            Item::Enum(e) => {
                if !is_excluded_by_active_cfg(&e.attrs, cfg_filter) {
                    collect_derive_sites(
                        &e.attrs,
                        rel_file,
                        mod_prefix,
                        &ident_unraw(&e.ident),
                        derive_sites,
                    );
                }
            }
            Item::Mod(item_mod) => {
                scan_mod_item(
                    crate_root,
                    current_file,
                    rel_file,
                    scope,
                    item_mod,
                    mod_prefix,
                    inherited_cfgs,
                    cfg_filter,
                    out,
                    derive_sites,
                )?;
            }
            _ => {}
        }
    }
    Ok(())
}

pub(super) fn collect_derive_sites(
    attrs: &[Attribute],
    rel_file: &str,
    mod_prefix: &[String],
    type_ident: &str,
    derive_sites: &mut Vec<DeriveSite>,
) {
    let target_type_path = format!("{}::{type_ident}", mod_prefix.join("::"));
    for attr in attrs {
        if !path_is_unraw_ident(attr.path(), "derive") {
            continue;
        }
        let derived_traits = parse_derived_trait_names(attr);
        if derived_traits.is_empty() {
            continue;
        }
        let start = attr.span().start();
        let end = attr.span().end();
        derive_sites.push(DeriveSite {
            rel_file: rel_file.to_string(),
            start_line: start.line,
            start_col: start.column,
            end_line: end.line,
            end_col: end.column,
            target_type_path: target_type_path.clone(),
            target_type_short: type_ident.to_string(),
            derived_traits,
        });
    }
}

pub(super) fn parse_derived_trait_names(attr: &Attribute) -> BTreeSet<String> {
    let mut traits = BTreeSet::new();
    let Ok(parsed) = attr.parse_args_with(Punctuated::<syn::Path, Token![,]>::parse_terminated)
    else {
        return traits;
    };
    for path in parsed {
        let full = path
            .segments
            .iter()
            .map(|s| ident_unraw(&s.ident))
            .collect::<Vec<_>>()
            .join("::");
        if let Some(last) = path.segments.last() {
            traits.insert(ident_unraw(&last.ident));
        }
        if !full.is_empty() {
            traits.insert(full);
        }
    }
    traits
}

pub(super) fn insert_unique_syn_fn(
    out: &mut BTreeMap<String, SynFunctionInfo>,
    info: SynFunctionInfo,
) -> Result<()> {
    if let Some(prev) = out.get(&info.path) {
        bail!(
            "ambiguous duplicate Rust syn function/impl key `{}` at `{}:{}` (previously defined at `{}:{}`)",
            info.path,
            info.rel_file,
            info.line,
            prev.rel_file,
            prev.line
        );
    }
    out.insert(info.path.clone(), info);
    Ok(())
}

pub(super) fn record_free_fn(
    func: &ItemFn,
    rel_file: &str,
    mod_prefix: &[String],
    inherited_cfgs: &[String],
    cfg_filter: &ActiveCfgFilter,
    out: &mut BTreeMap<String, SynFunctionInfo>,
) -> Result<()> {
    if is_excluded_by_active_cfg(&func.attrs, cfg_filter) {
        return Ok(());
    }
    let cfgs = merge_cfgs(inherited_cfgs, &func.attrs);
    let fn_name = ident_unraw(&func.sig.ident);
    let path = format!("{}::{fn_name}", mod_prefix.join("::"));
    let start = func.sig.fn_token.span().start();
    insert_unique_syn_fn(
        out,
        SynFunctionInfo {
            path,
            rel_file: rel_file.to_string(),
            fn_name,
            is_inherent_impl: false,
            is_trait_impl: false,
            self_type: None,
            trait_path: None,
            line: start.line,
            col: start.column,
            is_public: matches!(func.vis, Visibility::Public(_)),
            cfg_attrs: cfgs,
        },
    )
}

pub(super) fn record_impl_fns(
    item_impl: &syn::ItemImpl,
    rel_file: &str,
    mod_prefix: &[String],
    inherited_cfgs: &[String],
    cfg_filter: &ActiveCfgFilter,
    out: &mut BTreeMap<String, SynFunctionInfo>,
) -> Result<()> {
    if is_excluded_by_active_cfg(&item_impl.attrs, cfg_filter) {
        return Ok(());
    }
    let ty_name = format_syn_type(&item_impl.self_ty);
    let trait_path = item_impl
        .trait_
        .as_ref()
        .map(|(_, path, _)| format_syn_trait_path(path));
    let is_trait_impl = trait_path.is_some();
    let impl_cfgs = merge_cfgs(inherited_cfgs, &item_impl.attrs);

    for member in &item_impl.items {
        let ImplItem::Fn(method) = member else {
            continue;
        };
        if is_excluded_by_active_cfg(&method.attrs, cfg_filter) {
            continue;
        }
        let cfgs = merge_cfgs(&impl_cfgs, &method.attrs);
        let fn_name = ident_unraw(&method.sig.ident);
        let path = match &trait_path {
            Some(tr) => format!(
                "{}::<{} as {tr}>::{fn_name}",
                mod_prefix.join("::"),
                ty_name
            ),
            None => format!("{}::{}::{fn_name}", mod_prefix.join("::"), ty_name),
        };
        let start = method.sig.fn_token.span().start();
        let is_public = if is_trait_impl {
            true
        } else {
            matches!(method.vis, Visibility::Public(_))
        };
        insert_unique_syn_fn(
            out,
            SynFunctionInfo {
                path,
                rel_file: rel_file.to_string(),
                fn_name,
                is_inherent_impl: !is_trait_impl,
                is_trait_impl,
                self_type: Some(ty_name.clone()),
                trait_path: trait_path.clone(),
                line: start.line,
                col: start.column,
                is_public,
                cfg_attrs: cfgs,
            },
        )?;
    }
    Ok(())
}

pub(super) fn format_syn_trait_path(path: &syn::Path) -> String {
    let segs: Vec<String> = path
        .segments
        .iter()
        .filter(|s| !matches!(s.ident.to_string().as_str(), "self" | "super" | "crate"))
        .map(format_syn_path_segment)
        .collect();
    if segs.is_empty() {
        path.segments
            .last()
            .map(format_syn_path_segment)
            .unwrap_or_default()
    } else {
        segs.join("::")
    }
}

pub(super) fn format_syn_path_segment(seg: &syn::PathSegment) -> String {
    let ident = ident_unraw(&seg.ident);
    match &seg.arguments {
        PathArguments::None => ident,
        PathArguments::AngleBracketed(ab) => {
            let args: Vec<String> = ab.args.iter().filter_map(format_generic_arg).collect();
            if args.is_empty() {
                ident
            } else {
                format!("{ident}<{}>", args.join(", "))
            }
        }
        PathArguments::Parenthesized(p) => {
            let ins: Vec<String> = p.inputs.iter().map(format_syn_type).collect();
            format!("{ident}({})", ins.join(", "))
        }
    }
}

pub(super) fn format_generic_arg(arg: &GenericArgument) -> Option<String> {
    match arg {
        GenericArgument::Type(t) => Some(format_syn_type(t)),
        GenericArgument::Const(_) => Some("_".to_string()),
        GenericArgument::AssocType(a) => Some(format!(
            "{}={}",
            ident_unraw(&a.ident),
            format_syn_type(&a.ty)
        )),
        _ => None,
    }
}

pub(super) fn format_syn_type(ty: &Type) -> String {
    match ty {
        Type::Path(tp) => format_syn_type_path(tp),
        Type::Reference(r) => {
            if r.mutability.is_some() {
                format!("&mut {}", format_syn_type(&r.elem))
            } else {
                format!("&{}", format_syn_type(&r.elem))
            }
        }
        Type::Slice(s) => format!("[{}]", format_syn_type(&s.elem)),
        Type::Array(a) => format!("[{}; _]", format_syn_type(&a.elem)),
        Type::Tuple(t) => {
            let elems: Vec<String> = t.elems.iter().map(format_syn_type).collect();
            format!("({})", elems.join(", "))
        }
        Type::Ptr(p) => {
            let kw = if p.mutability.is_some() {
                "mut"
            } else {
                "const"
            };
            format!("*{kw} {}", format_syn_type(&p.elem))
        }
        Type::Paren(p) => format_syn_type(&p.elem),
        Type::Group(g) => format_syn_type(&g.elem),
        _ => "<unsupported_self_ty>".to_string(),
    }
}

pub(super) fn format_syn_type_path(tp: &syn::TypePath) -> String {
    let segs: Vec<String> = tp
        .path
        .segments
        .iter()
        .map(format_syn_path_segment)
        .collect();
    let joined = segs.join("::");
    match &tp.qself {
        Some(qs) => format!("<{} as {joined}>", format_syn_type(&qs.ty)),
        None => joined,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn scan_mod_item(
    crate_root: &Path,
    current_file: &Path,
    rel_file: &str,
    scope: SynModDirScope<'_>,
    item_mod: &ItemMod,
    mod_prefix: &[String],
    inherited_cfgs: &[String],
    cfg_filter: &ActiveCfgFilter,
    out: &mut BTreeMap<String, SynFunctionInfo>,
    derive_sites: &mut Vec<DeriveSite>,
) -> Result<()> {
    if is_excluded_by_active_cfg(&item_mod.attrs, cfg_filter) {
        return Ok(());
    }
    let mod_name = ident_unraw(&item_mod.ident);
    let mut next_prefix = mod_prefix.to_vec();
    next_prefix.push(mod_name.clone());
    let next_cfgs = merge_cfgs(inherited_cfgs, &item_mod.attrs);

    if let Some((_, inline_items)) = &item_mod.content {
        let next_dir = match extract_active_path_attr(&item_mod.attrs, cfg_filter, &mod_name)? {
            Some(custom_rel) => {
                resolve_custom_mod_dir(crate_root, scope.attr_base, &mod_name, &custom_rel)?
            }
            None => scope.inline_child_base.join(&mod_name),
        };
        let child_scope = SynModDirScope {
            attr_base: &next_dir,
            inline_child_base: &next_dir,
        };
        return scan_items(
            crate_root,
            current_file,
            rel_file,
            child_scope,
            inline_items,
            &next_prefix,
            &next_cfgs,
            cfg_filter,
            out,
            derive_sites,
        );
    }

    let (child_file, child_is_mod_rs) = resolve_submodule_file(
        crate_root,
        current_file,
        scope,
        &mod_name,
        &item_mod.attrs,
        cfg_filter,
    )?;
    scan_rust_file(
        crate_root,
        &child_file,
        child_is_mod_rs,
        &next_prefix,
        &next_cfgs,
        cfg_filter,
        out,
        derive_sites,
    )
}

pub(super) fn resolve_custom_mod_dir(
    crate_root: &Path,
    attr_base: &Path,
    mod_name: &str,
    custom_rel: &str,
) -> Result<PathBuf> {
    if Path::new(custom_rel).is_absolute() {
        bail!(
            "module `{mod_name}` declared absolute `#[path = \"{custom_rel}\"]` outside crate root"
        );
    }
    let candidate = attr_base.join(custom_rel);
    let canon_root = fs::canonicalize(crate_root)
        .with_context(|| format!("canonicalize crate root {}", crate_root.display()))?;
    if let Ok(canon_cand) = fs::canonicalize(&candidate) {
        if !canon_cand.starts_with(&canon_root) {
            bail!(
                "module `{mod_name}` declared `#[path = \"{custom_rel}\"]` escaping crate root {}",
                canon_root.display()
            );
        }
        return Ok(canon_cand);
    }
    Ok(candidate)
}

pub(super) fn resolve_submodule_file(
    crate_root: &Path,
    parent_file: &Path,
    scope: SynModDirScope<'_>,
    mod_name: &str,
    attrs: &[Attribute],
    cfg_filter: &ActiveCfgFilter,
) -> Result<(PathBuf, bool)> {
    if let Some(custom_rel) = extract_active_path_attr(attrs, cfg_filter, mod_name)? {
        if Path::new(&custom_rel).is_absolute() {
            bail!(
                "module `{mod_name}` declared absolute `#[path = \"{custom_rel}\"]` outside crate root"
            );
        }
        let candidate = scope.attr_base.join(&custom_rel);
        let canon_root = fs::canonicalize(crate_root)
            .with_context(|| format!("canonicalize crate root {}", crate_root.display()))?;
        if let Ok(canon_cand) = fs::canonicalize(&candidate) {
            if !canon_cand.starts_with(&canon_root) {
                bail!(
                    "module `{mod_name}` declared `#[path = \"{custom_rel}\"]` escaping crate root {}",
                    canon_root.display()
                );
            }
            if canon_cand.is_file() {
                return Ok((canon_cand, true));
            }
        }
        bail!(
            "module `{mod_name}` declared `#[path = ...]` pointing to missing file {}",
            candidate.display()
        );
    }

    let direct = scope.inline_child_base.join(format!("{mod_name}.rs"));
    if direct.is_file() {
        return Ok((direct, false));
    }
    let nested = scope.inline_child_base.join(mod_name).join("mod.rs");
    if nested.is_file() {
        return Ok((nested, true));
    }
    bail!(
        "could not locate module `{mod_name}` from {} (tried {} and {})",
        parent_file.display(),
        direct.display(),
        nested.display()
    )
}

pub(super) fn extract_active_path_attr(
    attrs: &[Attribute],
    filter: &ActiveCfgFilter,
    mod_name: &str,
) -> Result<Option<String>> {
    let mut found = None;
    for attr in attrs {
        match classify_mod_path_attr(attr.path()) {
            ModPathAttrKind::Path => {
                found = Some(parse_syn_path_str(&attr.meta, mod_name)?);
            }
            ModPathAttrKind::CfgAttr => {
                if let Some(s) = extract_active_cfg_attr_path(&attr.meta, filter, mod_name, 0)? {
                    found = Some(s);
                }
            }
            ModPathAttrKind::Ambiguous(path_str) => {
                bail!(
                    "unsupported multi-segment or qualified path/cfg_attr attribute `#[{path_str}]` on module `{mod_name}`"
                );
            }
            ModPathAttrKind::Other => {}
        }
    }
    Ok(found)
}
