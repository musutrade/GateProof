use super::*;

pub(super) const MAX_CFG_ATTR_DEPTH: usize = 16;

pub(super) struct ModPathAttrs {
    pub(super) unconditional: Vec<String>,
    pub(super) conditional: Vec<String>,
}

/// Strip leading Rust raw-identifier prefix `r#` (per Rust Reference, `r#` is not part of the
/// identifier itself).
pub(crate) fn ident_unraw(ident: &syn::Ident) -> String {
    let raw = ident.to_string();
    raw.strip_prefix("r#").unwrap_or(&raw).to_string()
}

/// If `path` is a single unqualified segment with no generic arguments, return its unraw name.
pub(crate) fn path_single_unraw_ident(path: &syn::Path) -> Option<String> {
    if path.leading_colon.is_some() || path.segments.len() != 1 {
        return None;
    }
    let seg = path.segments.first()?;
    if !matches!(seg.arguments, syn::PathArguments::None) {
        return None;
    }
    Some(ident_unraw(&seg.ident))
}

pub(crate) fn path_is_unraw_ident(path: &syn::Path, expected: &str) -> bool {
    path_single_unraw_ident(path).as_deref() == Some(expected)
}

pub(super) fn format_syn_path_compact(path: &syn::Path) -> String {
    let prefix = if path.leading_colon.is_some() {
        "::"
    } else {
        ""
    };
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    format!("{prefix}{}", segs.join("::"))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ModPathAttrKind {
    Path,
    CfgAttr,
    Ambiguous(String),
    Other,
}

pub(crate) fn classify_mod_path_attr(path: &syn::Path) -> ModPathAttrKind {
    if let Some(id) = path_single_unraw_ident(path) {
        return match id.as_str() {
            "path" => ModPathAttrKind::Path,
            "cfg_attr" => ModPathAttrKind::CfgAttr,
            _ => ModPathAttrKind::Other,
        };
    }
    if path
        .segments
        .iter()
        .any(|seg| matches!(ident_unraw(&seg.ident).as_str(), "path" | "cfg_attr"))
    {
        return ModPathAttrKind::Ambiguous(format_syn_path_compact(path));
    }
    ModPathAttrKind::Other
}

pub(super) fn extract_mod_path_attr_values(
    attrs: &[syn::Attribute],
    label: &str,
) -> Result<ModPathAttrs, WorkspacePrepError> {
    let mut out = ModPathAttrs {
        unconditional: Vec::new(),
        conditional: Vec::new(),
    };
    for attr in attrs {
        extract_single_mod_path_attr(attr, label, &mut out)?;
    }
    Ok(out)
}

fn extract_single_mod_path_attr(
    attr: &syn::Attribute,
    label: &str,
    out: &mut ModPathAttrs,
) -> Result<(), WorkspacePrepError> {
    match classify_mod_path_attr(attr.path()) {
        ModPathAttrKind::Path => {
            out.unconditional
                .push(parse_path_meta_str(&attr.meta, label)?);
            Ok(())
        }
        ModPathAttrKind::CfgAttr => {
            extract_cfg_attr_meta(&attr.meta, label, 0, &mut out.conditional)
        }
        ModPathAttrKind::Ambiguous(path_str) => Err(WorkspacePrepError::escape(
            label,
            format!(
                "unsupported multi-segment or qualified path/cfg_attr attribute `#[{path_str}]` on `{label}`"
            ),
        )),
        ModPathAttrKind::Other => Ok(()),
    }
}

pub(super) fn extract_cfg_attr_meta(
    meta: &syn::Meta,
    label: &str,
    depth: usize,
    out: &mut Vec<String>,
) -> Result<(), WorkspacePrepError> {
    if depth >= MAX_CFG_ATTR_DEPTH {
        return Err(WorkspacePrepError::escape(
            label,
            format!("nested `#[cfg_attr]` depth limit exceeded on `{label}`"),
        ));
    }
    let items = parse_cfg_attr_items(meta, label)?;
    for inner in items.iter().skip(1) {
        extract_cfg_attr_inner_meta(inner, label, depth, out)?;
    }
    Ok(())
}

fn parse_cfg_attr_items(
    meta: &syn::Meta,
    label: &str,
) -> Result<syn::punctuated::Punctuated<syn::Meta, syn::Token![,]>, WorkspacePrepError> {
    let syn::Meta::List(list) = meta else {
        return Err(WorkspacePrepError::escape(
            label,
            format!("malformed `#[cfg_attr]` attribute on `{label}`"),
        ));
    };
    let items = list
        .parse_args_with(syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)
        .map_err(|e| {
            WorkspacePrepError::escape(
                label,
                format!("cannot statically parse `#[cfg_attr]` on `{label}`: {e}"),
            )
        })?;
    if items.is_empty() {
        return Err(WorkspacePrepError::escape(
            label,
            format!("empty `#[cfg_attr()]` attribute on `{label}`"),
        ));
    }
    Ok(items)
}

fn extract_cfg_attr_inner_meta(
    inner: &syn::Meta,
    label: &str,
    depth: usize,
    out: &mut Vec<String>,
) -> Result<(), WorkspacePrepError> {
    match classify_mod_path_attr(inner.path()) {
        ModPathAttrKind::Path => {
            out.push(parse_path_meta_str(inner, label)?);
            Ok(())
        }
        ModPathAttrKind::CfgAttr => extract_cfg_attr_meta(inner, label, depth + 1, out),
        ModPathAttrKind::Ambiguous(path_str) => Err(WorkspacePrepError::escape(
            label,
            format!(
                "unsupported multi-segment or qualified path/cfg_attr attribute `{path_str}` inside `#[cfg_attr]` on `{label}`"
            ),
        )),
        ModPathAttrKind::Other => Ok(()),
    }
}

pub(super) fn parse_path_meta_str(
    meta: &syn::Meta,
    label: &str,
) -> Result<String, WorkspacePrepError> {
    if let syn::Meta::NameValue(nv) = meta {
        if let syn::Expr::Lit(expr_lit) = &nv.value {
            if let syn::Lit::Str(lit_str) = &expr_lit.lit {
                return Ok(lit_str.value());
            }
        }
    }
    Err(WorkspacePrepError::escape(
        label,
        format!("unsupported non-literal `#[path]` attribute in `{label}`"),
    ))
}

pub(super) fn precheck_dir_tree_symlinks(
    dir: &Path,
    ws_root: &Path,
) -> Result<(), WorkspacePrepError> {
    let entries = fs::read_dir(dir).map_err(|e| {
        let msg = format!("failed to read directory {}: {e}", dir.display());
        WorkspacePrepError::resolution(Some(dir.display().to_string()), msg.clone(), msg)
    })?;
    for entry in entries {
        let entry = entry.map_err(|e| {
            let msg = format!("failed to read entry in {}: {e}", dir.display());
            WorkspacePrepError::resolution(Some(dir.display().to_string()), msg.clone(), msg)
        })?;
        precheck_dir_entry_symlink(&entry, ws_root)?;
    }
    Ok(())
}

fn precheck_dir_entry_symlink(
    entry: &fs::DirEntry,
    ws_root: &Path,
) -> Result<(), WorkspacePrepError> {
    let name = entry.file_name();
    let name_str = name.to_string_lossy();
    let path = entry.path();
    let ft = entry.file_type().map_err(|e| {
        let msg = format!("failed to stat {}: {e}", path.display());
        WorkspacePrepError::resolution(Some(path.display().to_string()), msg.clone(), msg)
    })?;
    if ft.is_symlink() {
        validate_symlink_stays_inside(&path, ws_root, &path.display().to_string())?;
    } else if ft.is_dir() && !should_skip_dir(&name_str, &path) {
        precheck_dir_tree_symlinks(&path, ws_root)?;
    }
    Ok(())
}
