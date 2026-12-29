use super::*;

pub(super) fn is_top_level_decl_start(trimmed: &str) -> bool {
    if trimmed == "mutual" {
        return true;
    }
    let rest = strip_decl_modifiers(trimmed);
    for kw in [
        "def",
        "abbrev",
        "theorem",
        "lemma",
        "structure",
        "inductive",
        "class",
        "instance",
        "impl_def",
        "axiom",
        "opaque",
    ] {
        if rest == kw || rest.starts_with(&format!("{kw} ")) {
            return true;
        }
    }
    false
}

pub(super) fn strip_decl_modifiers(mut s: &str) -> &str {
    loop {
        let mut changed = false;
        for modifier in [
            "private ",
            "protected ",
            "public ",
            "noncomputable ",
            "partial ",
            "unsafe ",
            "meta ",
            "local ",
            "scoped ",
        ] {
            if let Some(after) = s.strip_prefix(modifier) {
                s = after.trim_start();
                changed = true;
            }
        }
        if !changed {
            return s;
        }
    }
}

pub(super) fn update_block_comment_depth(line: &str, mut depth: usize) -> usize {
    let bytes = line.as_bytes();
    let mut i = 0;
    let mut in_string = false;
    while i < bytes.len() {
        if depth == 0 {
            if !in_string && bytes[i] == b'-' && bytes.get(i + 1) == Some(&b'-') {
                break;
            }
            if bytes[i] == b'"' {
                in_string = !in_string;
                i += 1;
                continue;
            }
            if in_string && bytes[i] == b'\\' {
                i += 2;
                continue;
            }
        }
        if !in_string && bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'-') {
            depth += 1;
            i += 2;
            continue;
        }
        if !in_string && depth > 0 && bytes[i] == b'-' && bytes.get(i + 1) == Some(&b'/') {
            depth -= 1;
            i += 2;
            continue;
        }
        i += 1;
    }
    depth
}

pub(super) fn build_decl_item(text: String, ns_prefix: &[String]) -> ModuleItem {
    let (rust_doc_path, source_file, source_line, source_col) = extract_doc_metadata(&text);
    let short_name = extract_decl_name(&text);
    let fqn = short_name.as_ref().map(|short| {
        if ns_prefix.is_empty() {
            short.clone()
        } else {
            format!("{}.{short}", ns_prefix.join("."))
        }
    });
    ModuleItem::Decl {
        text,
        short_name,
        fqn,
        rust_doc_path,
        source_file,
        source_line,
        source_col,
    }
}

pub(super) fn extract_doc_metadata(
    text: &str,
) -> (Option<String>, Option<String>, Option<usize>, Option<usize>) {
    let mut rust_doc_path = None;
    let mut source_file = None;
    let mut source_line = None;
    let mut source_col = None;
    for line in text.lines() {
        let trimmed = line.trim();
        if rust_doc_path.is_none() {
            if let Some(bracket_start) = trimmed.find('[') {
                if trimmed.starts_with("/--") || trimmed.starts_with("Trait ") {
                    if let Some(bracket_end) = trimmed[bracket_start + 1..].find(']') {
                        let candidate =
                            &trimmed[bracket_start + 1..bracket_start + 1 + bracket_end];
                        if candidate.contains("::") {
                            rust_doc_path = Some(candidate.to_string());
                        }
                    }
                }
            }
        }
        if source_file.is_none() {
            if let Some(pos) = trimmed.find("Source:") {
                if let Some(span) = crate::diagnostics::parse_aeneas_source_span(&trimmed[pos..]) {
                    source_file = Some(span.file);
                    source_line = span.line;
                    source_col = span.col;
                }
            }
        }
    }
    (rust_doc_path, source_file, source_line, source_col)
}

pub(super) fn extract_decl_name(block: &str) -> Option<String> {
    let lines: Vec<&str> = block.lines().collect();
    let (header_idx, first_slice, mut comment_depth) = find_decl_header(&lines)?;
    let mut tokens = Vec::new();
    for (offset, line) in lines[header_idx..].iter().enumerate() {
        let cleaned = if offset == 0 {
            first_slice.clone()
        } else {
            let mut buf = String::new();
            strip_comments_from_line(line, &mut comment_depth, &mut buf);
            buf
        };
        let t = cleaned.trim();
        if t.is_empty() {
            continue;
        }
        let s = if tokens.is_empty() {
            strip_decl_modifiers(strip_leading_attributes(t).unwrap_or(t))
        } else {
            t
        };
        for tok in s.split(|c: char| c.is_whitespace() || c == '(' || c == '{' || c == ':') {
            if !tok.is_empty() {
                tokens.push(tok.to_string());
            }
        }
        if tokens.len() >= 2 {
            break;
        }
    }
    match tokens.first().map(String::as_str) {
        Some(
            "def" | "abbrev" | "theorem" | "lemma" | "structure" | "inductive" | "class"
            | "impl_def" | "axiom" | "opaque",
        ) => tokens.get(1).cloned(),
        _ => None,
    }
}

pub(super) fn is_unnamed_allowed_decl(block: &str) -> bool {
    let lines: Vec<&str> = block.lines().collect();
    let Some((_, header, _)) = find_decl_header(&lines) else {
        return false;
    };
    let rest =
        strip_decl_modifiers(strip_leading_attributes(header.trim()).unwrap_or(header.trim()));
    rest == "mutual"
        || rest.starts_with("mutual ")
        || rest == "instance"
        || rest.starts_with("instance ")
        || rest.starts_with("instance:")
}

pub(super) fn find_decl_header(lines: &[&str]) -> Option<(usize, String, usize)> {
    let mut comment_depth = 0usize;
    let mut attr_depth = 0usize;
    for (idx, &line) in lines.iter().enumerate() {
        if comment_depth > 0 {
            if let Some(hdr) = strip_header_after_comment(line, &mut comment_depth, &mut attr_depth)
            {
                return Some((idx, hdr, comment_depth));
            }
            continue;
        }
        if attr_depth > 0 {
            if let Some(hdr) =
                advance_multiline_attr_header(line, &mut attr_depth, &mut comment_depth)
            {
                return Some((idx, hdr, comment_depth));
            }
            continue;
        }
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with("--") {
            continue;
        }
        if trimmed.starts_with("@[") {
            if let Some(hdr) = parse_attr_header_tail(trimmed, &mut attr_depth, &mut comment_depth)
            {
                return Some((idx, hdr, comment_depth));
            }
            continue;
        }
        if let Some(hdr) = strip_header_after_comment(trimmed, &mut comment_depth, &mut attr_depth)
        {
            return Some((idx, hdr, comment_depth));
        }
    }
    None
}

pub(super) fn strip_header_after_comment(
    line: &str,
    comment_depth: &mut usize,
    attr_depth: &mut usize,
) -> Option<String> {
    let mut cleaned = String::new();
    strip_comments_from_line(line, comment_depth, &mut cleaned);
    let trimmed = cleaned.trim();
    if trimmed.is_empty() {
        return None;
    }
    if trimmed.starts_with("@[") {
        let (rest, open_depth) = peel_complete_attributes(trimmed);
        if let Some(d) = open_depth {
            *attr_depth = d;
            return None;
        }
        return (!rest.is_empty()).then(|| rest.to_string());
    }
    Some(trimmed.to_string())
}

pub(super) fn advance_multiline_attr_header(
    line: &str,
    attr_depth: &mut usize,
    comment_depth: &mut usize,
) -> Option<String> {
    let (next_depth, tail_opt) = split_closing_attr_line(line, *attr_depth);
    *attr_depth = next_depth;
    if *attr_depth > 0 {
        return None;
    }
    parse_attr_header_tail(tail_opt.unwrap_or(""), attr_depth, comment_depth)
}

pub(super) fn parse_attr_header_tail(
    tail: &str,
    attr_depth: &mut usize,
    comment_depth: &mut usize,
) -> Option<String> {
    let (rest, open_depth) = peel_complete_attributes(tail);
    if let Some(d) = open_depth {
        *attr_depth = d;
        return None;
    }
    let mut cleaned = String::new();
    strip_comments_from_line(rest, comment_depth, &mut cleaned);
    let trimmed = cleaned.trim();
    (!trimmed.is_empty()).then(|| trimmed.to_string())
}

pub(super) fn render_ordered_modules(
    ordered_names: &[String],
    modules: &BTreeMap<String, ParsedLeanModule>,
    profile: RuntimeProfile,
    keep_trait_impls: bool,
    only_defs: &[String],
    derive_sites: &[DeriveSite],
) -> Result<AssembledExtraction> {
    let filter_set: BTreeSet<&str> = only_defs.iter().map(String::as_str).collect();
    let mut external_imports: Vec<String> = Vec::new();
    let mut seen_fqns: BTreeMap<String, String> = BTreeMap::new();
    let mut declarations: Vec<ExtractedLeanDecl> = Vec::new();
    let mut rendered_sections: Vec<String> = Vec::new();

    for mod_name in ordered_names {
        let parsed = &modules[mod_name];
        for imp in &parsed.external_imports {
            if !external_imports.contains(imp) {
                external_imports.push(imp.clone());
            }
        }
        let rendered = render_single_module(
            parsed,
            profile,
            keep_trait_impls,
            &filter_set,
            derive_sites,
            &mut seen_fqns,
            &mut declarations,
        )?;
        if !rendered.is_empty() {
            rendered_sections.push(rendered);
        }
    }

    Ok(AssembledExtraction {
        modules: ordered_names.to_vec(),
        external_imports,
        body: rendered_sections.join("\n\n"),
        declarations,
    })
}

pub(super) fn render_single_module(
    parsed: &ParsedLeanModule,
    profile: RuntimeProfile,
    keep_trait_impls: bool,
    only_defs: &BTreeSet<&str>,
    derive_sites: &[DeriveSite],
    seen_fqns: &mut BTreeMap<String, String>,
    declarations: &mut Vec<ExtractedLeanDecl>,
) -> Result<String> {
    let mut body_parts: Vec<String> = Vec::new();
    let mut kept_any_decl = false;

    let filter = ModuleRenderFilter {
        profile,
        keep_trait_impls,
        only_defs,
        derive_sites,
    };
    let mut accum = ModuleDeclAccum {
        seen_fqns,
        declarations,
    };

    for item in &parsed.items {
        if let Some(chunk) =
            render_module_item(item, &parsed.name, &filter, &mut accum, &mut kept_any_decl)?
        {
            body_parts.push(chunk);
        }
    }

    if !kept_any_decl {
        return Ok(String::new());
    }

    Ok(wrap_module_section(parsed, profile, &body_parts))
}

pub(super) struct ModuleRenderFilter<'a> {
    pub(super) profile: RuntimeProfile,
    pub(super) keep_trait_impls: bool,
    pub(super) only_defs: &'a BTreeSet<&'a str>,
    pub(super) derive_sites: &'a [DeriveSite],
}

pub(super) struct ModuleDeclAccum<'a> {
    pub(super) seen_fqns: &'a mut BTreeMap<String, String>,
    pub(super) declarations: &'a mut Vec<ExtractedLeanDecl>,
}

pub(super) struct DeclMetadata<'a> {
    pub(super) short_name: Option<&'a str>,
    pub(super) fqn: Option<&'a str>,
    pub(super) rust_doc_path: Option<&'a str>,
    pub(super) source_file: Option<&'a str>,
    pub(super) source_line: Option<usize>,
    pub(super) source_col: Option<usize>,
}

pub(super) fn render_module_item(
    item: &ModuleItem,
    mod_name: &str,
    filter: &ModuleRenderFilter<'_>,
    accum: &mut ModuleDeclAccum<'_>,
    kept_any_decl: &mut bool,
) -> Result<Option<String>> {
    match item {
        ModuleItem::Directive(line) => {
            Ok(directive_allowed_for_profile(line.trim(), filter.profile).then(|| line.clone()))
        }
        ModuleItem::ScopeLine(line) => Ok(Some(line.clone())),
        ModuleItem::Decl {
            text,
            short_name,
            fqn,
            rust_doc_path,
            source_file,
            source_line,
            source_col,
            ..
        } => {
            let meta = DeclMetadata {
                short_name: short_name.as_deref(),
                fqn: fqn.as_deref(),
                rust_doc_path: rust_doc_path.as_deref(),
                source_file: source_file.as_deref(),
                source_line: *source_line,
                source_col: *source_col,
            };
            if !should_keep_decl(&meta, filter) {
                return Ok(None);
            }
            if let Some(full_name) = meta.fqn {
                register_unique_decl(full_name, mod_name, &meta, accum)?;
            } else if !is_unnamed_allowed_decl(text) {
                let preview: String = text.trim().chars().take(120).collect();
                bail!(
                    "failed to extract declaration name in module `{mod_name}`; refusing unnamed declaration: `{preview}`"
                );
            }
            let cleaned = if filter.profile == RuntimeProfile::MinimalPrelude {
                strip_minimal_aeneas_attributes(text)
            } else {
                text.clone()
            };
            if cleaned.trim().is_empty() {
                return Ok(None);
            }
            *kept_any_decl = true;
            Ok(Some(cleaned))
        }
    }
}

pub(super) fn register_unique_decl(
    full_name: &str,
    mod_name: &str,
    meta: &DeclMetadata<'_>,
    accum: &mut ModuleDeclAccum<'_>,
) -> Result<()> {
    if let Some(prev_mod) = accum
        .seen_fqns
        .insert(full_name.to_string(), mod_name.to_string())
    {
        bail!(
            "ambiguous duplicate Lean declaration `{full_name}` defined in `{prev_mod}` and `{mod_name}`"
        );
    }
    accum.declarations.push(ExtractedLeanDecl {
        lean_fqn: full_name.to_string(),
        module_name: mod_name.to_string(),
        rust_doc_path: meta.rust_doc_path.map(str::to_string),
        source_file: meta.source_file.map(str::to_string),
        source_line: meta.source_line,
        source_col: meta.source_col,
    });
    Ok(())
}

pub(super) fn wrap_module_section(
    parsed: &ParsedLeanModule,
    profile: RuntimeProfile,
    body_parts: &[String],
) -> String {
    let sec_id = sanitize_section_ident(&parsed.name);
    let mut lines = Vec::new();
    lines.push(format!("{MODULE_MARKER_PREFIX} {}]", parsed.name));
    if parsed.noncomputable_section && profile == RuntimeProfile::AeneasCore {
        lines.push(format!("noncomputable section {sec_id}"));
    } else {
        lines.push(format!("section {sec_id}"));
    }
    for dir in &parsed.header_directives {
        if directive_allowed_for_profile(dir, profile) {
            lines.push(dir.clone());
        }
    }
    lines.push(String::new());
    lines.push(body_parts.join("\n\n"));
    lines.push(format!("end {sec_id}"));
    lines.join("\n")
}

pub(super) fn sanitize_section_ident(mod_name: &str) -> String {
    let mut out = String::from("__gp_mod_");
    for ch in mod_name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    out
}

pub(super) fn directive_allowed_for_profile(trimmed: &str, profile: RuntimeProfile) -> bool {
    if profile == RuntimeProfile::AeneasCore {
        return true;
    }
    if AENEAS_PRELUDE_OPEN_LINES.contains(&trimmed) {
        return false;
    }
    if trimmed.starts_with("set_option linter.") {
        return false;
    }
    true
}

pub(super) fn should_keep_decl(meta: &DeclMetadata<'_>, filter: &ModuleRenderFilter<'_>) -> bool {
    // Under `aeneas_core`, NEVER filter trait impls or `impl_def`.
    // Under `minimal_prelude`, ONLY filter a trait impl when verified `#[derive(...)]`
    // provenance confirms it was compiler-generated for that target type and trait.
    // Handwritten standard trait impls (e.g. `impl Default for Policy`) are NEVER blindly
    // dropped by name prefix.
    if filter.profile == RuntimeProfile::MinimalPrelude
        && !filter.keep_trait_impls
        && is_verified_derive_helper_decl(
            meta.rust_doc_path,
            meta.source_file,
            meta.source_line,
            meta.source_col,
            filter.derive_sites,
        )
    {
        return false;
    }
    if filter.only_defs.is_empty() {
        return true;
    }
    match (meta.short_name, meta.fqn) {
        (Some(s), Some(f)) => filter.only_defs.contains(s) || filter.only_defs.contains(f),
        (Some(s), None) => filter.only_defs.contains(s),
        _ => true,
    }
}

pub(super) fn is_verified_derive_helper_decl(
    rust_doc_path: Option<&str>,
    source_file: Option<&str>,
    source_line: Option<usize>,
    source_col: Option<usize>,
    derive_sites: &[DeriveSite],
) -> bool {
    if derive_sites.is_empty() {
        return false;
    }
    let (Some(doc), Some(file), Some(line)) = (rust_doc_path, source_file, source_line) else {
        return false;
    };
    derive_site_matches_doc(derive_sites, file, line, source_col, doc)
}

pub(super) fn strip_minimal_aeneas_attributes(block: &str) -> String {
    let mut kept = Vec::new();
    for line in block.lines() {
        if let Some(cleaned) = strip_discriminant_attr_from_line(line) {
            kept.push(cleaned);
        }
    }
    kept.join("\n")
}

pub(super) fn strip_discriminant_attr_from_line(line: &str) -> Option<String> {
    let indent_len = leading_indent(line);
    let trimmed = &line[indent_len..];
    let Some(after_open) = trimmed.strip_prefix("@[discriminant ") else {
        return Some(line.to_string());
    };
    let end_idx = find_matching_attr_close(after_open)?;
    let rest = after_open[end_idx + 1..].trim_start();
    if rest.is_empty() {
        None
    } else {
        Some(format!("{}{rest}", &line[..indent_len]))
    }
}

/// Clean a single Lean module string using the blank-line-safe, scope-preserving parser.
/// Preserves real `open`/`namespace` scopes and internal blank lines inside declarations.
pub fn clean_extracted_module(
    source: &str,
    crate_ns: &str,
    skip_core_derive_impls: bool,
    only_defs: &[String],
) -> String {
    clean_extracted_module_with_derives(source, crate_ns, skip_core_derive_impls, only_defs, &[])
}

pub fn clean_extracted_module_with_derives(
    source: &str,
    _crate_ns: &str,
    skip_core_derive_impls: bool,
    only_defs: &[String],
    derive_sites: &[DeriveSite],
) -> String {
    let Ok(parsed) = parse_lean_module("Module", source) else {
        return String::new();
    };
    let filter_set: BTreeSet<&str> = only_defs.iter().map(String::as_str).collect();
    let mut seen = BTreeMap::new();
    let mut decls = Vec::new();
    render_single_module(
        &parsed,
        RuntimeProfile::MinimalPrelude,
        !skip_core_derive_impls,
        &filter_set,
        derive_sites,
        &mut seen,
        &mut decls,
    )
    .unwrap_or_default()
}

/// Assemble the shared trusted `Model.lean` containing Prelude, extracted crate definitions,
/// and any protected shared specification helper files.
pub fn assemble_model_lean(
    prelude: &str,
    crate_ns: &str,
    extracted_body: &str,
    helpers: &[&str],
) -> String {
    assemble_model_lean_with_imports(
        prelude,
        crate_ns,
        extracted_body,
        &[],
        RuntimeProfile::MinimalPrelude,
        helpers,
    )
}

/// Assemble `Model.lean` while hoisting all required `import` directives to the top of the file
/// and preserving module-scoped `open`/`set_option`/`namespace` sections from `extracted_body`.
pub fn assemble_model_lean_with_imports(
    prelude: &str,
    crate_ns: &str,
    extracted_body: &str,
    external_imports: &[String],
    profile: RuntimeProfile,
    helpers: &[&str],
) -> String {
    assemble_model_lean_with_adapter(
        prelude,
        crate_ns,
        extracted_body,
        external_imports,
        profile,
        helpers,
        None,
    )
}

/// Assemble `Model.lean` with an optional audited restricted compatibility adapter placed at root
/// scope before `extracted_body` (only when `profile == RuntimeProfile::AeneasCore`).
pub fn assemble_model_lean_with_adapter(
    prelude: &str,
    crate_ns: &str,
    extracted_body: &str,
    external_imports: &[String],
    profile: RuntimeProfile,
    helpers: &[&str],
    compat_adapter: Option<&str>,
) -> String {
    let (imports, prelude_rest) = merge_model_imports(prelude, external_imports, profile);
    let mut parts = Vec::new();
    if !imports.is_empty() {
        let import_block: Vec<String> = imports.iter().map(|m| format!("import {m}")).collect();
        parts.push(import_block.join("\n"));
    }

    let trimmed_prelude = prelude_rest.trim_end();
    if !trimmed_prelude.is_empty() {
        parts.push(trimmed_prelude.to_string());
    }
    let active_adapter = (profile == RuntimeProfile::AeneasCore)
        .then_some(compat_adapter)
        .flatten()
        .map(str::trim)
        .filter(|s| !s.is_empty());
    push_assembled_body(
        &mut parts,
        trimmed_prelude,
        crate_ns,
        extracted_body.trim(),
        active_adapter,
    );
    for helper in helpers {
        let trimmed = helper.trim();
        if !trimmed.is_empty() {
            parts.push(trimmed.to_string());
        }
    }

    format!("{}\n", parts.join("\n\n"))
}

pub(super) fn merge_model_imports(
    prelude: &str,
    external_imports: &[String],
    profile: RuntimeProfile,
) -> (Vec<String>, String) {
    let (mut imports, rest) = split_prelude_imports(prelude);
    if profile == RuntimeProfile::AeneasCore {
        for imp in external_imports {
            if !imports.contains(imp) {
                imports.push(imp.clone());
            }
        }
    }
    (imports, rest)
}

pub(super) fn push_assembled_body(
    parts: &mut Vec<String>,
    trimmed_prelude: &str,
    crate_ns: &str,
    trimmed_body: &str,
    compat_adapter: Option<&str>,
) {
    let mut ns_open = prelude_leaves_namespace_open(trimmed_prelude, crate_ns);
    if let Some(adapter) = compat_adapter {
        if ns_open {
            parts.push(format!("end {crate_ns}"));
            ns_open = false;
        }
        parts.push(adapter.to_string());
    }
    if trimmed_body.starts_with(MODULE_MARKER_PREFIX) {
        if ns_open {
            parts.push(format!("end {crate_ns}"));
        }
        parts.push(trimmed_body.to_string());
    } else if ns_open {
        parts.push(format!("{trimmed_body}\n\nend {crate_ns}"));
    } else {
        parts.push(format!(
            "namespace {crate_ns}\n\n{trimmed_body}\n\nend {crate_ns}"
        ));
    }
}

pub(super) fn split_prelude_imports(prelude: &str) -> (Vec<String>, String) {
    let mut imports = Vec::new();
    let mut rest = Vec::new();
    for line in prelude.lines() {
        if let Some(imp) = parse_import_line(line.trim()) {
            if !imports.contains(&imp) {
                imports.push(imp);
            }
        } else {
            rest.push(line);
        }
    }
    (imports, rest.join("\n"))
}

pub fn assemble_verify_lean(
    prelude: &str,
    crate_ns: &str,
    extracted_body: &str,
    specs: &[String],
) -> String {
    let mut parts = vec![assemble_model_lean(prelude, crate_ns, extracted_body, &[])
        .trim_end()
        .to_string()];
    for spec in specs {
        let trimmed = spec.trim();
        if !trimmed.is_empty() {
            parts.push(trimmed.to_string());
        }
    }
    format!("{}\n", parts.join("\n\n"))
}

pub(super) fn prelude_leaves_namespace_open(prelude: &str, crate_ns: &str) -> bool {
    let open_line = format!("namespace {crate_ns}");
    let close_line = format!("end {crate_ns}");
    let mut is_open = false;
    for line in prelude.lines() {
        let trimmed = line.trim();
        if trimmed == open_line {
            is_open = true;
        } else if trimmed == close_line {
            is_open = false;
        }
    }
    is_open
}

pub fn crate_env_summary(env: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    let mut summary = BTreeMap::new();
    for key in ["XDG_CACHE_HOME", "XDG_DATA_HOME", "CARGO_BUILD_JOBS"] {
        if let Some(val) = env.get(key) {
            summary.insert(key.to_string(), val.clone());
        }
    }
    summary
}
