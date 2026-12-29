use super::*;

pub(super) fn update_user_scope_stack(trimmed: &str, state: &mut CompatScanState) -> bool {
    if trimmed == "namespace" {
        state.active_cmd = ActiveUserCmd::PendingNamespace;
        state.weak_ns.clear();
        return true;
    }
    if let Some(rest) = strip_kw_ws(trimmed, "namespace") {
        push_namespace_ident(rest, &mut state.scope_stack);
        state.active_cmd = ActiveUserCmd::None;
        state.weak_ns.clear();
        return true;
    }
    if trimmed == "section" || strip_kw_ws(trimmed, "section").is_some() {
        let name = strip_kw_ws(trimmed, "section")
            .and_then(|r| r.split_whitespace().next())
            .map(str::to_string);
        state.scope_stack.push(UserScopeEntry::Section(name));
        state.active_cmd = ActiveUserCmd::None;
        state.weak_ns.clear();
        return true;
    }
    if trimmed == "end" || strip_kw_ws(trimmed, "end").is_some() {
        pop_user_scope(trimmed, &mut state.scope_stack);
        state.active_cmd = ActiveUserCmd::None;
        state.weak_ns.clear();
        return true;
    }
    false
}

pub(super) fn pop_user_scope(trimmed: &str, scope_stack: &mut Vec<UserScopeEntry>) {
    let end_name = trimmed
        .strip_prefix("end")
        .and_then(|r| r.split_whitespace().next());
    let Some(name) = end_name else {
        scope_stack.pop();
        return;
    };
    if let Some(UserScopeEntry::Section(Some(sec))) = scope_stack.last() {
        if sec == name {
            scope_stack.pop();
            return;
        }
    }
    let end_segs: Vec<&str> = name.split('.').filter(|s| !s.is_empty()).collect();
    if let Some(UserScopeEntry::Namespace(parts)) = scope_stack.last_mut() {
        if parts.len() > end_segs.len() {
            parts.truncate(parts.len() - end_segs.len());
            return;
        }
    }
    scope_stack.pop();
}

pub(super) fn strip_leading_in_prefixes(mut s: &str) -> &str {
    loop {
        let starts_cmd = s.starts_with("open ")
            || s.starts_with("set_option ")
            || s.starts_with("variable ")
            || s.starts_with("universe ")
            || s.starts_with("attribute ");
        if !starts_cmd {
            return s;
        }
        let Some(pos) = s.find(" in ") else {
            return s;
        };
        s = s[pos + 4..].trim_start();
    }
}

pub(super) fn check_compat_alias_target(
    file_label: &str,
    line_num: usize,
    stage: DiagnosticStage,
    kw: &str,
    raw_name: &str,
    ns_stack: &[String],
    diags: &mut Vec<StructuredDiagnostic>,
) {
    let normalized = normalize_lean_decl_id(raw_name);
    let cleaned = normalized.strip_prefix("_root_.").unwrap_or(normalized);
    let fqn = if normalized.starts_with("_root_.") || ns_stack.is_empty() {
        cleaned.to_string()
    } else {
        format!("{}.{cleaned}", ns_stack.join("."))
    };
    if is_forbidden_compat_alias_fqn(cleaned) || is_forbidden_compat_alias_fqn(&fqn) {
        diags.push(compat_injection_diag(
            file_label,
            line_num,
            stage,
            &format!("{kw} {fqn}"),
        ));
    }
}

pub(super) fn normalize_lean_decl_id(raw: &str) -> &str {
    let without_univ = raw.split(".{").next().unwrap_or(raw);
    without_univ.trim_end_matches('.')
}

pub(super) fn is_forbidden_compat_alias_fqn(fqn: &str) -> bool {
    fqn == "CoreModels.core.cmp.Ord.clamp"
        || fqn == "core.cmp.Ord.clamp"
        || fqn.ends_with(".core.cmp.Ord.clamp")
        || fqn == "GateProbesCompat"
        || fqn.starts_with("GateProbesCompat.")
}

pub(super) fn line_mentions_forbidden_compat_symbol(after: &str) -> bool {
    after.contains("CoreModels.core.cmp.Ord.clamp")
        || after.contains("core.cmp.Ord.clamp")
        || after.contains("GateProbesCompat")
}

pub(super) fn compat_injection_diag(
    file_label: &str,
    line_num: usize,
    stage: DiagnosticStage,
    symbol: &str,
) -> StructuredDiagnostic {
    StructuredDiagnostic {
        stage,
        category: RootCauseCategory::ForbiddenConstruct,
        message: format!(
            "user Lean file `{file_label}` at line {line_num} attempts to inject restricted compatibility alias `{symbol}` (forbidden outside audited built-in adapter)"
        ),
        span: Some(SourceSpan {
            file: file_label.to_string(),
            line: Some(line_num),
            col: None,
            end_line: None,
            end_col: None,
        }),
        exit_code: None,
        symbol: Some(symbol.to_string()),
    }
}

pub(super) fn forbidden_diag(
    file_label: &str,
    line_num: usize,
    stage: DiagnosticStage,
    kw: &str,
) -> StructuredDiagnostic {
    StructuredDiagnostic {
        stage,
        category: RootCauseCategory::ForbiddenConstruct,
        message: format!(
            "forbidden Lean construct `{kw}` found in `{file_label}` at line {line_num}"
        ),
        span: Some(SourceSpan {
            file: file_label.to_string(),
            line: Some(line_num),
            col: None,
            end_line: None,
            end_col: None,
        }),
        exit_code: None,
        symbol: Some(kw.to_string()),
    }
}

pub(super) fn line_has_word_construct(line: &str, kw: &str) -> bool {
    let trimmed = line.trim();
    !trimmed.is_empty() && !trimmed.starts_with("#print axioms") && contains_lean_word(trimmed, kw)
}

pub(super) fn line_has_decl_construct(line: &str, kw: &str) -> bool {
    let trimmed = line.trim();
    if trimmed.is_empty() || trimmed.starts_with("#print axioms") {
        return false;
    }
    has_decl_keyword(trimmed, kw)
}

pub(super) fn strip_decl_modifiers_loop(mut rest: &str) -> &str {
    loop {
        let mut changed = false;
        for &modifier in DECL_MODIFIERS {
            if rest == modifier {
                return "";
            }
            if let Some(after) = strip_kw_ws(rest, modifier) {
                rest = after;
                changed = true;
            }
        }
        if !changed {
            return rest;
        }
    }
}

pub(super) fn has_decl_keyword(trimmed: &str, kw: &str) -> bool {
    let rest = strip_decl_modifiers_loop(trimmed);
    rest == kw || strip_kw_ws(rest, kw).is_some()
}

pub(super) fn contains_lean_word(text: &str, word: &str) -> bool {
    text.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|tok| tok == word)
}

/// Recursively inspect EVERY `.lean` file under `extraction_dir` (including nested
/// `*_Template.lean` files BEFORE template filtering) and any sibling `Assumptions/**/*.lean`
/// directory for unproved `axiom`, `opaque`, `sorry`, or `admit` declarations—including
/// multi-line/wrapped or attribute-prefixed forms. Propagates filesystem/read errors fail-closed.
pub fn detect_external_template_axioms(extraction_dir: &Path) -> Result<Vec<StructuredDiagnostic>> {
    let mut lean_files = Vec::new();
    collect_all_lean_files_strict(extraction_dir, &mut lean_files)?;
    if let Some(parent) = extraction_dir.parent() {
        let assumptions = parent.join("Assumptions");
        if let Some(meta) = path_metadata_optional(&assumptions)? {
            if meta.is_dir() {
                collect_all_lean_files_strict(&assumptions, &mut lean_files)?;
            } else {
                anyhow::bail!(
                    "expected Lean Assumptions path {} to be a directory",
                    assumptions.display()
                );
            }
        }
    }
    lean_files.sort();
    lean_files.dedup();

    let label_root = extraction_dir.parent().unwrap_or(extraction_dir);
    let mut diags = Vec::new();
    for path in lean_files {
        let content = fs::read_to_string(&path).with_context(|| {
            format!(
                "failed to read extracted Lean file {} during external stub audit",
                path.display()
            )
        })?;
        let label = path
            .strip_prefix(label_root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        collect_external_decl_diags(&label, &content, &mut diags);
    }
    Ok(diags)
}

pub(super) fn path_metadata_optional(path: &Path) -> Result<Option<fs::Metadata>> {
    match fs::metadata(path) {
        Ok(meta) => Ok(Some(meta)),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(err) => {
            Err(err).with_context(|| format!("failed to access metadata for {}", path.display()))
        }
    }
}

pub(super) fn collect_all_lean_files_strict(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    let entries = fs::read_dir(dir)
        .with_context(|| format!("failed to read Lean extraction directory {}", dir.display()))?;
    for entry in entries {
        let entry = entry.with_context(|| {
            format!(
                "failed to read directory entry under Lean extraction directory {}",
                dir.display()
            )
        })?;
        let path = entry.path();
        let meta = fs::metadata(&path)
            .with_context(|| format!("failed to stat extracted Lean path {}", path.display()))?;
        if meta.is_dir() {
            collect_all_lean_files_strict(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("lean") {
            out.push(path);
        }
    }
    Ok(())
}

fn advance_pending_external_decl(
    label: &str,
    decl_trimmed: &str,
    pending_kw: &mut Option<(&'static str, usize)>,
    diags: &mut Vec<StructuredDiagnostic>,
) {
    if let Some((_kw, kw_line)) = *pending_kw {
        if let Some(sym) = first_lean_decl_token(decl_trimmed) {
            diags.push(external_decl_diag(label, kw_line, sym));
            *pending_kw = None;
        }
    }
}

fn record_external_decl_start(
    label: &str,
    line_num: usize,
    decl_trimmed: &str,
    pending_kw: &mut Option<(&'static str, usize)>,
    diags: &mut Vec<StructuredDiagnostic>,
) {
    if pending_kw.is_some() {
        return;
    }
    if let Some((kw, sym_opt)) = parse_external_decl_start(decl_trimmed) {
        if let Some(sym) = sym_opt {
            diags.push(external_decl_diag(label, line_num, sym));
        } else {
            *pending_kw = Some((kw, line_num));
        }
    }
}

pub(super) fn collect_external_decl_diags(
    label: &str,
    content: &str,
    diags: &mut Vec<StructuredDiagnostic>,
) {
    let stripped = strip_lean_comments_and_strings_preserving_lines(content);
    let attr_stripped = strip_lean_attributes_preserving_lines(&stripped);
    let mut pending_kw: Option<(&'static str, usize)> = None;

    for (idx, (raw_line, decl_line)) in stripped.lines().zip(attr_stripped.lines()).enumerate() {
        let line_num = idx + 1;
        let decl_trimmed = decl_line.trim();
        let raw_trimmed = raw_line.trim();

        advance_pending_external_decl(label, decl_trimmed, &mut pending_kw, diags);
        record_external_decl_start(label, line_num, decl_trimmed, &mut pending_kw, diags);

        if !raw_trimmed.starts_with("#print axioms") {
            if let Some(hole) = find_hole_keyword(raw_trimmed) {
                diags.push(external_hole_diag(label, line_num, hole));
            }
        }
    }

    if let Some((kw, kw_line)) = pending_kw {
        diags.push(external_decl_diag(label, kw_line, kw.to_string()));
    }
}

pub(super) fn find_hole_keyword(trimmed: &str) -> Option<&'static str> {
    if contains_lean_word(trimmed, "sorry") {
        Some("sorry")
    } else if contains_lean_word(trimmed, "admit") {
        Some("admit")
    } else {
        None
    }
}

pub(super) fn external_decl_diag(
    label: &str,
    line_num: usize,
    symbol: String,
) -> StructuredDiagnostic {
    StructuredDiagnostic {
        stage: DiagnosticStage::Assemble,
        category: RootCauseCategory::MissingExternalDef,
        message: format!(
            "extracted Lean file `{label}` declares unproved external symbol `{symbol}` at line {line_num}; external stubs cannot be treated as verified"
        ),
        span: Some(SourceSpan {
            file: label.to_string(),
            line: Some(line_num),
            col: None,
            end_line: None,
            end_col: None,
        }),
        exit_code: None,
        symbol: Some(symbol),
    }
}

pub(super) fn external_hole_diag(label: &str, line_num: usize, kw: &str) -> StructuredDiagnostic {
    StructuredDiagnostic {
        stage: DiagnosticStage::Assemble,
        category: RootCauseCategory::MissingExternalDef,
        message: format!(
            "extracted Lean file `{label}` contains unproved `{kw}` hole at line {line_num}; external stubs cannot be treated as verified"
        ),
        span: Some(SourceSpan {
            file: label.to_string(),
            line: Some(line_num),
            col: None,
            end_line: None,
            end_col: None,
        }),
        exit_code: None,
        symbol: Some(kw.to_string()),
    }
}

pub(super) fn parse_external_decl_start(trimmed: &str) -> Option<(&'static str, Option<String>)> {
    let rest = strip_decl_modifiers_loop(trimmed);
    for kw in ["axiom", "opaque"] {
        if rest == kw {
            return Some((kw, None));
        }
        if let Some(after) = rest.strip_prefix(&format!("{kw} ")) {
            return Some((kw, first_lean_decl_token(after)));
        }
    }
    None
}

pub(super) fn first_lean_decl_token(s: &str) -> Option<String> {
    let raw = s
        .trim_start()
        .split(|c: char| c.is_whitespace() || c == '(' || c == '{' || c == '[' || c == ':')
        .next()?;
    let tok = normalize_lean_decl_id(raw);
    (!tok.is_empty()).then(|| tok.to_string())
}

pub(super) fn strip_lean_attributes_preserving_lines(stripped: &str) -> String {
    let chars: Vec<char> = stripped.chars().collect();
    let mut out = String::with_capacity(stripped.len());
    let mut idx = 0;
    while idx < chars.len() {
        if chars[idx] == '@' && chars.get(idx + 1) == Some(&'[') {
            idx = skip_balanced_attr(&chars, idx + 2, &mut out);
        } else {
            out.push(chars[idx]);
            idx += 1;
        }
    }
    out
}

pub(super) fn skip_balanced_attr(chars: &[char], mut idx: usize, out: &mut String) -> usize {
    let mut depth = 1usize;
    out.push(' ');
    while idx < chars.len() && depth > 0 {
        match chars[idx] {
            '[' => depth += 1,
            ']' => depth -= 1,
            '\n' => out.push('\n'),
            _ => {}
        }
        idx += 1;
    }
    out.push(' ');
    idx
}

pub(super) fn strip_lean_comments_and_strings_preserving_lines(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut idx = 0;

    while idx < chars.len() {
        if chars[idx] == '-' && chars.get(idx + 1) == Some(&'-') {
            while idx < chars.len() && chars[idx] != '\n' {
                idx += 1;
            }
        } else if chars[idx] == '/' && chars.get(idx + 1) == Some(&'-') {
            idx = skip_nested_block_comment(&chars, idx, &mut out);
        } else if chars[idx] == '"' {
            idx = skip_string_preserving_newlines(&chars, idx, &mut out);
        } else {
            out.push(chars[idx]);
            idx += 1;
        }
    }
    out
}

pub(super) fn skip_nested_block_comment(chars: &[char], start: usize, out: &mut String) -> usize {
    let mut depth = 1usize;
    let mut idx = start + 2;
    // Emit a lexical space separator so `axiom/-comment-/ext` never glues into `axiomext`.
    out.push(' ');
    while idx < chars.len() && depth > 0 {
        if chars[idx] == '/' && chars.get(idx + 1) == Some(&'-') {
            depth += 1;
            idx += 2;
        } else if chars[idx] == '-' && chars.get(idx + 1) == Some(&'/') {
            depth -= 1;
            idx += 2;
        } else {
            if chars[idx] == '\n' {
                out.push('\n');
            }
            idx += 1;
        }
    }
    out.push(' ');
    idx
}

pub(super) fn skip_string_preserving_newlines(
    chars: &[char],
    start: usize,
    out: &mut String,
) -> usize {
    let mut idx = start + 1;
    out.push(' ');
    while idx < chars.len() {
        if chars[idx] == '\\' {
            idx = (idx + 2).min(chars.len());
        } else if chars[idx] == '"' {
            return idx + 1;
        } else {
            if chars[idx] == '\n' {
                out.push('\n');
            }
            idx += 1;
        }
    }
    idx
}
