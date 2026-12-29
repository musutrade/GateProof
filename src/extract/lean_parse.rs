use super::*;

pub(super) fn discover_and_parse_modules(
    lean_root: &Path,
    extraction_dir: &Path,
) -> Result<BTreeMap<String, ParsedLeanModule>> {
    let mut initial_files = Vec::new();
    collect_lean_files_rec(extraction_dir, &mut initial_files)?;
    initial_files.sort();
    if initial_files.is_empty() {
        bail!(
            "no `.lean` module files found in {}",
            extraction_dir.display()
        );
    }

    let mut queue: Vec<(String, PathBuf)> = initial_files
        .into_iter()
        .map(|p| (lean_module_name_from_path(lean_root, &p), p))
        .collect();
    let mut parsed_map: BTreeMap<String, ParsedLeanModule> = BTreeMap::new();

    while let Some((mod_name, path)) = queue.pop() {
        if parsed_map.contains_key(&mod_name) {
            continue;
        }
        let raw = fs::read_to_string(&path)
            .with_context(|| format!("failed to read extracted Lean module {}", path.display()))?;
        let parsed = parse_lean_module(&mod_name, &raw)?;
        enqueue_local_imports(
            lean_root,
            &mod_name,
            &parsed.local_imports,
            &parsed_map,
            &mut queue,
        )?;
        parsed_map.insert(mod_name, parsed);
    }

    Ok(parsed_map)
}

fn enqueue_local_imports(
    lean_root: &Path,
    mod_name: &str,
    local_imports: &[String],
    parsed_map: &BTreeMap<String, ParsedLeanModule>,
    queue: &mut Vec<(String, PathBuf)>,
) -> Result<()> {
    for dep in local_imports {
        if parsed_map.contains_key(dep) {
            continue;
        }
        let dep_path = resolve_local_dep_path(lean_root, mod_name, dep)?;
        queue.push((dep.clone(), dep_path));
    }
    Ok(())
}

fn resolve_local_dep_path(lean_root: &Path, mod_name: &str, dep: &str) -> Result<PathBuf> {
    let dep_path = lean_path_from_module_name(lean_root, dep);
    let Some(dep_meta) = path_metadata_optional(&dep_path)? else {
        bail!(
            "missing dependency module `{dep}` imported by `{mod_name}` (expected {})",
            dep_path.display()
        );
    };
    if !dep_meta.is_file() {
        bail!(
            "dependency module path `{dep}` imported by `{mod_name}` is not a regular file ({})",
            dep_path.display()
        );
    }
    Ok(dep_path)
}

pub(super) fn collect_lean_files_rec(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    let entries = fs::read_dir(dir)
        .with_context(|| format!("failed to read Lean module directory {}", dir.display()))?;
    for entry in entries {
        let entry = entry
            .with_context(|| format!("failed to read directory entry under {}", dir.display()))?;
        collect_lean_entry(&entry, out)?;
    }
    Ok(())
}

fn collect_lean_entry(entry: &fs::DirEntry, out: &mut Vec<PathBuf>) -> Result<()> {
    let path = entry.path();
    let meta = fs::metadata(&path)
        .with_context(|| format!("failed to stat Lean module path {}", path.display()))?;
    if meta.is_dir() {
        collect_lean_files_rec(&path, out)?;
    } else if meta.is_file() && is_non_template_lean_name(&path) {
        out.push(path);
    }
    Ok(())
}

pub(super) fn lean_module_name_from_path(lean_root: &Path, path: &Path) -> String {
    let rel = path.strip_prefix(lean_root).unwrap_or(path);
    let no_ext = rel.with_extension("");
    no_ext
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join(".")
}

pub(super) fn lean_path_from_module_name(lean_root: &Path, mod_name: &str) -> PathBuf {
    let mut p = lean_root.to_path_buf();
    let parts: Vec<&str> = mod_name.split('.').collect();
    for (idx, seg) in parts.iter().enumerate() {
        if idx + 1 == parts.len() {
            p.push(format!("{seg}.lean"));
        } else {
            p.push(seg);
        }
    }
    p
}

pub(super) fn is_external_runtime_import(mod_name: &str) -> bool {
    let root = mod_name.split('.').next().unwrap_or("");
    EXTERNAL_RUNTIME_ROOTS.contains(&root)
}

type ModuleDepGraph = (BTreeMap<String, usize>, BTreeMap<String, Vec<String>>);

fn build_module_dep_graph(modules: &BTreeMap<String, ParsedLeanModule>) -> ModuleDepGraph {
    let mut in_degree: BTreeMap<String, usize> = BTreeMap::new();
    let mut dependents: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (name, m) in modules {
        in_degree.entry(name.clone()).or_insert(0);
        for dep in &m.local_imports {
            if modules.contains_key(dep) {
                *in_degree.entry(name.clone()).or_insert(0) += 1;
                dependents
                    .entry(dep.clone())
                    .or_default()
                    .push(name.clone());
            }
        }
    }
    (in_degree, dependents)
}

fn release_dependents(
    next: &str,
    dependents: &BTreeMap<String, Vec<String>>,
    in_degree: &mut BTreeMap<String, usize>,
    ready: &mut BTreeSet<String>,
) {
    let Some(children) = dependents.get(next) else {
        return;
    };
    for child in children {
        if let Some(deg) = in_degree.get_mut(child) {
            *deg = deg.saturating_sub(1);
            if *deg == 0 {
                ready.insert(child.clone());
            }
        }
    }
}

pub(super) fn topo_sort_modules(
    modules: &BTreeMap<String, ParsedLeanModule>,
) -> Result<Vec<String>> {
    let (mut in_degree, dependents) = build_module_dep_graph(modules);
    let mut ready: BTreeSet<String> = in_degree
        .iter()
        .filter(|&(_, &deg)| deg == 0)
        .map(|(k, _)| k.clone())
        .collect();
    let mut ordered = Vec::with_capacity(modules.len());

    while let Some(next) = ready.pop_first() {
        ordered.push(next.clone());
        release_dependents(&next, &dependents, &mut in_degree, &mut ready);
    }

    if ordered.len() != modules.len() {
        let stuck: Vec<String> = in_degree
            .into_iter()
            .filter_map(|(k, deg)| (deg > 0).then_some(k))
            .collect();
        bail!(
            "cyclic Lean module dependency detected involving: {}",
            stuck.join(", ")
        );
    }
    Ok(ordered)
}

#[derive(Debug, Clone)]
pub(super) enum ScopeFrame {
    Namespace(Vec<String>),
    Section(Option<String>),
}

pub(super) struct ModuleParseState {
    pub(super) module_name: String,
    pub(super) external_imports: Vec<String>,
    pub(super) local_imports: Vec<String>,
    pub(super) noncomputable_section: bool,
    pub(super) header_directives: Vec<String>,
    pub(super) items: Vec<ModuleItem>,
    pub(super) scope_stack: Vec<ScopeFrame>,
    pub(super) in_mutual: bool,
    pub(super) seen_body_item: bool,
    pub(super) pending_prefix: Vec<String>,
    pub(super) pending_attr_depth: usize,
    pub(super) active_decl: Option<ActiveDecl>,
    pub(super) block_comment_depth: usize,
}

pub(super) struct ActiveDecl {
    pub(super) lines: Vec<String>,
    pub(super) ns_prefix: Vec<String>,
    pub(super) indent: usize,
}

impl ModuleParseState {
    pub(super) fn new(module_name: &str) -> Self {
        Self {
            module_name: module_name.to_string(),
            external_imports: Vec::new(),
            local_imports: Vec::new(),
            noncomputable_section: false,
            header_directives: Vec::new(),
            items: Vec::new(),
            scope_stack: Vec::new(),
            in_mutual: false,
            seen_body_item: false,
            pending_prefix: Vec::new(),
            pending_attr_depth: 0,
            active_decl: None,
            block_comment_depth: 0,
        }
    }

    pub(super) fn active_ns_prefix(&self) -> Vec<String> {
        let mut out = Vec::new();
        for frame in &self.scope_stack {
            if let ScopeFrame::Namespace(parts) = frame {
                out.extend(parts.iter().cloned());
            }
        }
        out
    }

    pub(super) fn flush_active_decl(&mut self) {
        let Some(mut decl) = self.active_decl.take() else {
            return;
        };
        while decl
            .lines
            .last()
            .map(|l| l.trim().is_empty())
            .unwrap_or(false)
        {
            decl.lines.pop();
        }
        let text = decl.lines.join("\n");
        if text.trim().is_empty() {
            return;
        }
        let item = build_decl_item(text, &decl.ns_prefix);
        self.items.push(item);
    }
}

pub(super) fn parse_lean_module(module_name: &str, source: &str) -> Result<ParsedLeanModule> {
    let mut st = ModuleParseState::new(module_name);
    for line in source.lines() {
        process_lean_line(&mut st, line)?;
    }
    st.flush_active_decl();
    if st.block_comment_depth > 0 {
        bail!("unterminated block comment `/-` in module `{module_name}`");
    }
    if st.pending_attr_depth > 0 {
        bail!("unterminated attribute `@[` in module `{module_name}`");
    }
    ensure_no_unconsumed_pending(&mut st, "EOF")?;
    if !st.scope_stack.is_empty() {
        bail!(
            "unclosed namespace/section scope in module `{module_name}` ({} open frame(s))",
            st.scope_stack.len()
        );
    }
    Ok(ParsedLeanModule {
        name: st.module_name,
        external_imports: st.external_imports,
        local_imports: st.local_imports,
        noncomputable_section: st.noncomputable_section,
        header_directives: st.header_directives,
        items: st.items,
    })
}

pub(super) fn leading_indent(line: &str) -> usize {
    line.bytes()
        .take_while(|b| matches!(b, b' ' | b'\t'))
        .count()
}

pub(super) fn process_lean_line(st: &mut ModuleParseState, line: &str) -> Result<()> {
    let was_in_comment = st.block_comment_depth > 0;
    let delta_after = update_block_comment_depth(line, st.block_comment_depth);
    dispatch_lean_line(st, line, was_in_comment)?;
    st.block_comment_depth = delta_after;
    Ok(())
}

fn dispatch_lean_line(st: &mut ModuleParseState, line: &str, was_in_comment: bool) -> Result<()> {
    if was_in_comment {
        append_comment_continuation(st, line);
        return Ok(());
    }
    let indent = leading_indent(line);
    if st.pending_attr_depth > 0 {
        return handle_pending_attr_continuation(st, line, indent);
    }
    dispatch_active_lean_line(st, line, line.trim(), indent)
}

fn dispatch_active_lean_line(
    st: &mut ModuleParseState,
    line: &str,
    trimmed: &str,
    indent: usize,
) -> Result<()> {
    let col0 = indent == 0;
    if try_handle_col0_special(st, line, trimmed, col0) {
        return Ok(());
    }
    if try_handle_decl_or_prefix(st, line, trimmed, indent)? {
        return Ok(());
    }
    if can_handle_scope_or_directive(st, col0) && try_handle_scope_or_directive(st, line, trimmed)?
    {
        return Ok(());
    }
    handle_decl_or_body_line(st, line, trimmed, indent);
    Ok(())
}

fn try_handle_col0_special(
    st: &mut ModuleParseState,
    line: &str,
    trimmed: &str,
    col0: bool,
) -> bool {
    if !col0 {
        return false;
    }
    if handle_col0_header_or_import(st, trimmed) {
        return true;
    }
    if trimmed.starts_with("--") {
        handle_col0_line_comment(st, line);
        return true;
    }
    false
}

fn can_handle_scope_or_directive(st: &ModuleParseState, col0: bool) -> bool {
    !st.in_mutual && (col0 || st.active_decl.is_none())
}

pub(super) fn try_handle_decl_or_prefix(
    st: &mut ModuleParseState,
    line: &str,
    trimmed: &str,
    indent: usize,
) -> Result<bool> {
    if !st.in_mutual && trimmed.starts_with("@[") {
        st.flush_active_decl();
        handle_attr_tail(st, line, trimmed, indent)?;
        return Ok(true);
    }
    if !st.in_mutual && is_top_level_decl_start(trimmed) {
        start_new_decl(st, line, trimmed, indent);
        return Ok(true);
    }
    if is_block_comment_or_doc_start(trimmed) && can_start_prefix(st, indent) {
        if st.in_mutual {
            append_to_active_or_pending(st, line);
        } else {
            st.flush_active_decl();
            st.pending_prefix.push(line.to_string());
        }
        return Ok(true);
    }
    Ok(false)
}

pub(super) fn can_start_prefix(st: &ModuleParseState, indent: usize) -> bool {
    indent == 0
        || st.active_decl.is_none()
        || st
            .active_decl
            .as_ref()
            .map(|d| indent <= d.indent)
            .unwrap_or(true)
}

pub(super) fn handle_pending_attr_continuation(
    st: &mut ModuleParseState,
    line: &str,
    indent: usize,
) -> Result<()> {
    let (new_depth, tail_opt) = split_closing_attr_line(line, st.pending_attr_depth);
    st.pending_attr_depth = new_depth;
    if new_depth > 0 {
        st.pending_prefix.push(line.to_string());
        return Ok(());
    }
    let tail = tail_opt.unwrap_or("").trim();
    handle_attr_tail(st, line, tail, indent)
}

pub(super) fn handle_attr_tail(
    st: &mut ModuleParseState,
    line: &str,
    tail: &str,
    indent: usize,
) -> Result<()> {
    let (rest, open_depth) = peel_complete_attributes(tail);
    if let Some(depth) = open_depth {
        st.pending_prefix.push(line.to_string());
        st.pending_attr_depth = depth;
        return Ok(());
    }
    let stripped = strip_comments_only(rest);
    let clean_rest = stripped.trim();
    if clean_rest.is_empty() {
        st.pending_prefix.push(line.to_string());
        return Ok(());
    }
    if !st.in_mutual && is_top_level_decl_start(clean_rest) {
        start_new_decl(st, line, clean_rest, indent);
        return Ok(());
    }
    bail!(
        "unexpected trailing content after attribute in module `{}`: `{rest}`",
        st.module_name
    )
}

pub(super) fn peel_complete_attributes(mut s: &str) -> (&str, Option<usize>) {
    loop {
        s = s.trim_start();
        let Some(after_open) = s.strip_prefix("@[") else {
            return (s, None);
        };
        let Some(end_idx) = find_matching_attr_close(after_open) else {
            return ("", Some(update_attr_bracket_depth(s, 0)));
        };
        s = &after_open[end_idx + 1..];
    }
}

pub(super) fn split_closing_attr_line(line: &str, depth: usize) -> (usize, Option<&str>) {
    let (next_depth, close_idx) = scan_attr_brackets(line, depth, true);
    (next_depth, close_idx.map(|i| &line[i + 1..]))
}

pub(super) fn start_new_decl(st: &mut ModuleParseState, line: &str, trimmed: &str, indent: usize) {
    st.flush_active_decl();
    st.seen_body_item = true;
    let mut lines = std::mem::take(&mut st.pending_prefix);
    lines.push(line.to_string());
    if strip_leading_attributes(trimmed) == Some("mutual") {
        st.in_mutual = true;
    }
    st.active_decl = Some(ActiveDecl {
        lines,
        ns_prefix: st.active_ns_prefix(),
        indent,
    });
}

pub(super) fn ensure_no_unconsumed_pending(st: &mut ModuleParseState, context: &str) -> Result<()> {
    if st.pending_prefix.is_empty() {
        return Ok(());
    }
    let joined = st.pending_prefix.join("\n");
    let residual = strip_comments_only(&joined);
    let trimmed = residual.trim();
    if !trimmed.is_empty() {
        let preview: String = trimmed.chars().take(120).collect();
        bail!(
            "unconsumed attribute or declaration content before `{context}` in module `{}`: `{preview}`",
            st.module_name
        );
    }
    st.pending_prefix.clear();
    Ok(())
}

pub(super) fn strip_comments_only(src: &str) -> String {
    let mut out = String::new();
    let mut depth = 0usize;
    for line in src.lines() {
        strip_comments_from_line(line, &mut depth, &mut out);
        out.push('\n');
    }
    out
}

pub(super) fn flush_comment_span(
    line: &str,
    span_start: &mut Option<usize>,
    end: usize,
    out: &mut String,
) {
    if let Some(start) = span_start.take() {
        out.push_str(&line[start..end]);
    }
}

pub(super) fn strip_comments_from_line(line: &str, depth: &mut usize, out: &mut String) {
    let bytes = line.as_bytes();
    let mut i = 0;
    let mut span_start = (*depth == 0).then_some(0);
    while i < bytes.len() {
        let pair = (bytes[i], bytes.get(i + 1).copied());
        if *depth == 0 && pair == (b'-', Some(b'-')) {
            flush_comment_span(line, &mut span_start, i, out);
            return;
        }
        if pair == (b'/', Some(b'-')) {
            if *depth == 0 {
                flush_comment_span(line, &mut span_start, i, out);
                out.push(' ');
            }
            *depth += 1;
            i += 2;
        } else if *depth > 0 && pair == (b'-', Some(b'/')) {
            *depth -= 1;
            if *depth == 0 {
                out.push(' ');
                span_start = Some(i + 2);
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    flush_comment_span(line, &mut span_start, bytes.len(), out);
}

pub(super) fn append_comment_continuation(st: &mut ModuleParseState, line: &str) {
    if let Some(ref mut decl) = st.active_decl {
        decl.lines.push(line.to_string());
    } else if !st.pending_prefix.is_empty() {
        st.pending_prefix.push(line.to_string());
    }
}

pub(super) fn append_to_active_or_pending(st: &mut ModuleParseState, line: &str) {
    if let Some(ref mut decl) = st.active_decl {
        decl.lines.push(line.to_string());
    } else {
        st.pending_prefix.push(line.to_string());
    }
}

fn is_col0_module_header(trimmed: &str) -> bool {
    matches!(
        trimmed,
        "module" | "@[expose] public section" | "public section"
    )
}

fn record_parsed_import(st: &mut ModuleParseState, imp: String) {
    let target = if is_external_runtime_import(&imp) {
        &mut st.external_imports
    } else {
        &mut st.local_imports
    };
    if !target.contains(&imp) {
        target.push(imp);
    }
}

pub(super) fn handle_col0_header_or_import(st: &mut ModuleParseState, trimmed: &str) -> bool {
    if !st.seen_body_item && is_col0_module_header(trimmed) {
        return true;
    }
    if let Some(imp) = parse_import_line(trimmed) {
        record_parsed_import(st, imp);
        return true;
    }
    if !st.seen_body_item && trimmed == "noncomputable section" {
        st.noncomputable_section = true;
        return true;
    }
    false
}

pub(super) fn parse_import_line(trimmed: &str) -> Option<String> {
    let rest = trimmed
        .strip_prefix("public import ")
        .or_else(|| trimmed.strip_prefix("private import "))
        .or_else(|| trimmed.strip_prefix("import "))?;
    let mod_name = rest.split_whitespace().next()?;
    (!mod_name.is_empty()).then(|| mod_name.to_string())
}

pub(super) fn is_block_comment_or_doc_start(trimmed: &str) -> bool {
    trimmed.starts_with("/--") || trimmed.starts_with("/-")
}

pub(super) fn handle_col0_line_comment(st: &mut ModuleParseState, line: &str) {
    if let Some(ref mut decl) = st.active_decl {
        decl.lines.push(line.to_string());
    }
}

enum ScopeOrDirectiveKind<'a> {
    Namespace(&'a str),
    Section,
    End,
    Directive,
}

fn classify_scope_or_directive(trimmed: &str) -> Option<ScopeOrDirectiveKind<'_>> {
    if let Some(ns) = trimmed.strip_prefix("namespace ") {
        return Some(ScopeOrDirectiveKind::Namespace(ns));
    }
    if trimmed == "section" || trimmed.starts_with("section ") {
        return Some(ScopeOrDirectiveKind::Section);
    }
    if trimmed == "end" || trimmed.starts_with("end ") {
        return Some(ScopeOrDirectiveKind::End);
    }
    is_directive_line(trimmed).then_some(ScopeOrDirectiveKind::Directive)
}

pub(super) fn try_handle_scope_or_directive(
    st: &mut ModuleParseState,
    line: &str,
    trimmed: &str,
) -> Result<bool> {
    let Some(kind) = classify_scope_or_directive(trimmed) else {
        return Ok(false);
    };
    match kind {
        ScopeOrDirectiveKind::Namespace(ns) => handle_namespace_open(st, line, trimmed, ns)?,
        ScopeOrDirectiveKind::Section => handle_section_open(st, line, trimmed)?,
        ScopeOrDirectiveKind::End => handle_scope_end(st, line, trimmed)?,
        ScopeOrDirectiveKind::Directive => handle_directive_line(st, line, trimmed)?,
    }
    Ok(true)
}

fn handle_namespace_open(
    st: &mut ModuleParseState,
    line: &str,
    trimmed: &str,
    ns: &str,
) -> Result<()> {
    st.flush_active_decl();
    ensure_no_unconsumed_pending(st, trimmed)?;
    st.seen_body_item = true;
    let parts: Vec<String> = ns
        .trim()
        .split('.')
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .collect();
    if parts.is_empty() {
        bail!(
            "empty `namespace` declaration in module `{}`",
            st.module_name
        );
    }
    st.scope_stack.push(ScopeFrame::Namespace(parts));
    st.items.push(ModuleItem::ScopeLine(line.to_string()));
    Ok(())
}

fn handle_section_open(st: &mut ModuleParseState, line: &str, trimmed: &str) -> Result<()> {
    st.flush_active_decl();
    ensure_no_unconsumed_pending(st, trimmed)?;
    st.seen_body_item = true;
    let sec_name = trimmed
        .strip_prefix("section ")
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string);
    st.scope_stack.push(ScopeFrame::Section(sec_name));
    st.items.push(ModuleItem::ScopeLine(line.to_string()));
    Ok(())
}

fn handle_scope_end(st: &mut ModuleParseState, line: &str, trimmed: &str) -> Result<()> {
    st.flush_active_decl();
    ensure_no_unconsumed_pending(st, trimmed)?;
    pop_scope_frame(st, trimmed)?;
    st.items.push(ModuleItem::ScopeLine(line.to_string()));
    Ok(())
}

fn handle_directive_line(st: &mut ModuleParseState, line: &str, trimmed: &str) -> Result<()> {
    st.flush_active_decl();
    ensure_no_unconsumed_pending(st, trimmed)?;
    if !st.seen_body_item && st.scope_stack.is_empty() {
        st.header_directives.push(trimmed.to_string());
    } else {
        st.items.push(ModuleItem::Directive(line.to_string()));
    }
    Ok(())
}

pub(super) fn pop_scope_frame(st: &mut ModuleParseState, trimmed: &str) -> Result<()> {
    let Some(frame) = st.scope_stack.pop() else {
        bail!(
            "unbalanced `{trimmed}` with no matching namespace/section in module `{}`",
            st.module_name
        );
    };
    let end_name = trimmed.strip_prefix("end ").map(str::trim);
    validate_scope_close(&frame, end_name, &st.module_name)
}

fn validate_scope_close(
    frame: &ScopeFrame,
    end_name: Option<&str>,
    module_name: &str,
) -> Result<()> {
    match (frame, end_name) {
        (ScopeFrame::Namespace(parts), Some(given)) => {
            let expected = parts.join(".");
            if given != expected {
                bail!(
                    "mismatched `end {given}` for `namespace {expected}` in module `{module_name}`"
                );
            }
        }
        (ScopeFrame::Namespace(parts), None) => {
            bail!(
                "bare `end` cannot close `namespace {}` in module `{module_name}`",
                parts.join(".")
            );
        }
        (ScopeFrame::Section(Some(sec)), Some(given)) if sec != given => {
            bail!("mismatched `end {given}` for `section {sec}` in module `{module_name}`");
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn is_directive_line(trimmed: &str) -> bool {
    trimmed.starts_with("open ")
        || trimmed.starts_with("set_option ")
        || trimmed.starts_with("universe ")
        || trimmed.starts_with("variable ")
        || trimmed.starts_with("attribute ")
}

pub(super) fn handle_decl_or_body_line(
    st: &mut ModuleParseState,
    line: &str,
    trimmed: &str,
    indent: usize,
) {
    if st.in_mutual {
        handle_mutual_body_line(st, line, trimmed, indent);
        return;
    }
    if let Some(ref mut decl) = st.active_decl {
        decl.lines.push(line.to_string());
    } else if !trimmed.is_empty() {
        st.pending_prefix.push(line.to_string());
    }
}

fn handle_mutual_body_line(st: &mut ModuleParseState, line: &str, trimmed: &str, indent: usize) {
    let mutual_indent = st.active_decl.as_ref().map(|d| d.indent).unwrap_or(0);
    if let Some(ref mut decl) = st.active_decl {
        decl.lines.push(line.to_string());
    }
    if indent <= mutual_indent && trimmed == "end" {
        st.in_mutual = false;
        st.flush_active_decl();
    }
}

pub(super) fn strip_leading_attributes(s: &str) -> Option<&str> {
    let (rest, open_depth) = peel_complete_attributes(s);
    open_depth.is_none().then_some(rest)
}

fn step_attr_string_byte(bytes: &[u8], i: usize, in_string: &mut bool) -> usize {
    if bytes[i] == b'\\' {
        return i + 2;
    }
    if bytes[i] == b'"' {
        *in_string = false;
    }
    i + 1
}

fn scan_attr_brackets(line: &str, mut depth: usize, stop_at_zero: bool) -> (usize, Option<usize>) {
    let bytes = line.as_bytes();
    let mut in_string = false;
    let mut i = 0;
    while i < bytes.len() {
        if in_string {
            i = step_attr_string_byte(bytes, i, &mut in_string);
            continue;
        }
        match bytes[i] {
            b'"' => in_string = true,
            b'[' => depth += 1,
            b']' => {
                depth = depth.saturating_sub(1);
                if stop_at_zero && depth == 0 {
                    return (0, Some(i));
                }
            }
            _ => {}
        }
        i += 1;
    }
    (depth, None)
}

pub(super) fn find_matching_attr_close(s: &str) -> Option<usize> {
    scan_attr_brackets(s, 1, true).1
}

pub(super) fn update_attr_bracket_depth(line: &str, depth: usize) -> usize {
    scan_attr_brackets(line, depth, false).0
}
