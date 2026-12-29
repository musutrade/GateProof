use super::*;

fn classify_sorry_ax_error(
    trimmed: &str,
    span: Option<SourceSpan>,
    exit_code: Option<i32>,
    stage_hint: DiagnosticStage,
) -> StructuredDiagnostic {
    let is_print_axioms_info =
        trimmed.starts_with("info:") || trimmed.contains("depends on axioms:");
    StructuredDiagnostic {
        stage: stage_hint,
        category: if is_print_axioms_info {
            RootCauseCategory::LeanElaborationError
        } else {
            RootCauseCategory::ForbiddenAxiom
        },
        message: trimmed.to_string(),
        span,
        exit_code,
        symbol: Some("sorryAx".to_string()),
    }
}

fn is_lean_error_line(trimmed: &str) -> bool {
    trimmed.contains(": error:") || trimmed.contains(": error(") || trimmed.starts_with("error:")
}

pub(super) fn classify_lean_keyword_error(
    trimmed: &str,
    span: Option<SourceSpan>,
    exit_code: Option<i32>,
    stage_hint: DiagnosticStage,
) -> Option<StructuredDiagnostic> {
    if trimmed.contains("statement do not match") {
        return Some(StructuredDiagnostic {
            stage: stage_hint,
            category: RootCauseCategory::StatementMismatch,
            message: trimmed.to_string(),
            span,
            exit_code,
            symbol: None,
        });
    }
    if trimmed.contains("unpermitted axiom")
        || (trimmed.contains("Axiom '") && trimmed.contains("is not permitted"))
    {
        return Some(StructuredDiagnostic {
            stage: stage_hint,
            category: RootCauseCategory::ForbiddenAxiom,
            message: trimmed.to_string(),
            span,
            exit_code,
            symbol: None,
        });
    }
    if trimmed.contains("sorryAx") {
        return Some(classify_sorry_ax_error(
            trimmed, span, exit_code, stage_hint,
        ));
    }
    is_lean_error_line(trimmed).then(|| StructuredDiagnostic {
        stage: stage_hint,
        category: RootCauseCategory::LeanElaborationError,
        message: trimmed.to_string(),
        span,
        exit_code,
        symbol: None,
    })
}

pub(super) fn extract_missing_symbol(line: &str) -> Option<String> {
    for prefix in [
        "unknown identifier ",
        "Unknown identifier ",
        "unknown constant ",
        "Unknown constant ",
        "unknown namespace ",
        "Unknown namespace ",
        "unknown tactic ",
        "Unknown tactic ",
        "unknown attribute ",
        "Unknown attribute ",
        "The environment does not contain ",
        "Invalid field ",
    ] {
        if let Some(sym) = extract_quoted_after(line, prefix) {
            return Some(sym);
        }
    }
    None
}

pub(super) fn extract_quoted_after(line: &str, marker: &str) -> Option<String> {
    let pos = line.find(marker)?;
    let rest = &line[pos + marker.len()..];
    let quote = rest.chars().next()?;
    if !matches!(quote, '\'' | '`' | '"') {
        return None;
    }
    let after = &rest[quote.len_utf8()..];
    let end = after.find(quote)?;
    let sym = after[..end].trim();
    (!sym.is_empty()).then(|| sym.to_string())
}

pub(super) fn parse_lean_location_span(line: &str) -> Option<SourceSpan> {
    let trimmed = line.strip_prefix("error: ").unwrap_or(line);
    let first_colon = trimmed.find(':')?;
    let file = trimmed[..first_colon].trim();
    if file.is_empty() || file.contains(' ') {
        return None;
    }
    let rest = &trimmed[first_colon + 1..];
    let mut parts = rest.splitn(3, ':');
    let line_num: usize = parts.next()?.parse().ok()?;
    let col_num: usize = parts.next()?.parse().ok()?;
    Some(SourceSpan {
        file: file.to_string(),
        line: Some(line_num),
        col: Some(col_num),
        end_line: None,
        end_col: None,
    })
}

/// Detect forbidden proof/soundness holes (`sorry`, `sorryAx`, `admit`, `axiom`, `opaque`,
/// `native_decide`) in Lean model or solution files, ignoring comments and string literals.
/// Note: NEVER run this on the ephemeral `Challenge.lean` file synthesized inside TempDir.
pub fn detect_forbidden_lean_constructs(
    file_label: &str,
    source: &str,
    stage: DiagnosticStage,
) -> Vec<StructuredDiagnostic> {
    let stripped = strip_lean_comments_and_strings_preserving_lines(source);
    let attr_stripped = strip_lean_attributes_preserving_lines(&stripped);
    let mut diags = Vec::new();
    for (idx, (raw_line, decl_line)) in stripped.lines().zip(attr_stripped.lines()).enumerate() {
        for kw in ["sorry", "sorryAx", "admit", "native_decide"] {
            if line_has_word_construct(raw_line, kw) {
                diags.push(forbidden_diag(file_label, idx + 1, stage, kw));
            }
        }
        for kw in ["axiom", "opaque"] {
            if line_has_decl_construct(decl_line, kw) {
                diags.push(forbidden_diag(file_label, idx + 1, stage, kw));
            }
        }
    }
    diags
}

pub(super) const NAMED_DECL_KEYWORDS: &[&str] = &[
    "def",
    "abbrev",
    "theorem",
    "lemma",
    "inductive",
    "structure",
    "class",
    "axiom",
    "opaque",
];

pub(super) const META_OR_INSTANCE_KEYWORDS: &[&str] = &[
    "instance",
    "attribute",
    "export",
    "macro",
    "macro_rules",
    "syntax",
    "elab",
    "elab_rules",
    "notation",
    "prefix",
    "infix",
    "infixl",
    "infixr",
    "postfix",
];

pub(super) const NEUTRAL_CMD_PREFIXES: &[&str] = &[
    "import ",
    "open ",
    "variable ",
    "universe ",
    "set_option ",
    "#print ",
    "#check ",
    "#eval ",
    "mutual",
    "run_cmd",
];

pub(super) enum UserScopeEntry {
    Namespace(Vec<String>),
    Section(Option<String>),
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub(super) enum ActiveUserCmd {
    #[default]
    None,
    PendingNamespace,
    PendingWeakNsIdent,
    PendingWeakNsCmd,
    PendingDeclName(&'static str, usize),
    MetaOrInstance(&'static str),
}

#[derive(Default)]
pub(super) struct CompatScanState {
    pub(super) scope_stack: Vec<UserScopeEntry>,
    pub(super) weak_ns: Vec<String>,
    pub(super) active_cmd: ActiveUserCmd,
}

/// Reject user-supplied Lean files (`prelude`, `helpers`, `specs`/`Solution.lean`, and their
/// actual concatenated compilation scopes) that attempt to inject or forge compatibility aliases
/// (`CoreModels.core.cmp.Ord.clamp`, `core.cmp.Ord.clamp`, or `GateProbesCompat.*`) outside the
/// plugin's audited built-in adapter path. Normalizes Lean guillemet escapes (`«...»`), checks
/// `GateProbesCompat` before stripping `@[...]` attributes, tracks multi-line `namespace`,
/// `with_weak_namespace`, declarations, and precedence-suffixed meta/notation/instance commands,
/// while allowing legitimate proof references such as `simp [..., core.cmp.Ord.clamp]`.
pub fn detect_user_compat_alias_injection(
    file_label: &str,
    source: &str,
    stage: DiagnosticStage,
) -> Vec<StructuredDiagnostic> {
    let stripped = strip_lean_comments_and_strings_preserving_lines(source);
    let unescaped = strip_lean_guillemets(&stripped);
    let mut diags = Vec::new();
    for (idx, raw_line) in unescaped.lines().enumerate() {
        if raw_line.contains("GateProbesCompat") {
            diags.push(compat_injection_diag(
                file_label,
                idx + 1,
                stage,
                "GateProbesCompat",
            ));
        }
    }
    let attr_stripped = strip_lean_attributes_preserving_lines(&unescaped);
    let mut state = CompatScanState::default();

    for (idx, decl_line) in attr_stripped.lines().enumerate() {
        let line_num = idx + 1;
        let line_indented = decl_line.starts_with(char::is_whitespace);
        for (seg_idx, segment) in decl_line.split(';').enumerate() {
            let trimmed = segment.trim();
            if trimmed.is_empty() {
                continue;
            }
            let is_indented = line_indented && seg_idx == 0;
            scan_compat_segment(
                file_label,
                line_num,
                stage,
                trimmed,
                is_indented,
                &mut state,
                &mut diags,
            );
        }
    }
    diags
}

pub(super) fn scan_compat_segment(
    file_label: &str,
    line_num: usize,
    stage: DiagnosticStage,
    trimmed: &str,
    is_indented: bool,
    state: &mut CompatScanState,
    diags: &mut Vec<StructuredDiagnostic>,
) {
    if state.active_cmd == ActiveUserCmd::PendingNamespace {
        push_namespace_ident(trimmed, &mut state.scope_stack);
        state.active_cmd = ActiveUserCmd::None;
        state.weak_ns.clear();
        return;
    }
    let segment = match resolve_pending_weak_ns_ident(trimmed, state) {
        Some(rest) => rest,
        None => return,
    };
    let after_in = strip_leading_in_prefixes(segment);
    let Some(cmd_segment) = consume_with_weak_namespace(after_in, state) else {
        return;
    };
    if update_user_scope_stack(cmd_segment, state) {
        return;
    }
    let active_ns = active_namespace_segments(&state.scope_stack, &state.weak_ns);
    process_compat_alias_segment(
        &CompatSegmentCtx {
            file_label,
            line_num,
            stage,
            trimmed: cmd_segment,
            is_indented,
            active_ns: &active_ns,
        },
        state,
        diags,
    );
}

pub(super) fn resolve_pending_weak_ns_ident<'a>(
    trimmed: &'a str,
    state: &mut CompatScanState,
) -> Option<&'a str> {
    if state.active_cmd != ActiveUserCmd::PendingWeakNsIdent {
        return Some(trimmed);
    }
    let (ns, rest) = split_first_ws_token(trimmed);
    state.weak_ns.extend(split_ns_parts(ns));
    state.active_cmd = ActiveUserCmd::PendingWeakNsCmd;
    (!rest.is_empty()).then_some(rest)
}

pub(super) fn consume_with_weak_namespace<'a>(
    mut s: &'a str,
    state: &mut CompatScanState,
) -> Option<&'a str> {
    loop {
        if s == "with_weak_namespace" {
            if state.active_cmd != ActiveUserCmd::PendingWeakNsCmd {
                state.weak_ns.clear();
            }
            state.active_cmd = ActiveUserCmd::PendingWeakNsIdent;
            return None;
        }
        let Some(tail) = strip_kw_ws(s, "with_weak_namespace") else {
            return Some(s);
        };
        if state.active_cmd != ActiveUserCmd::PendingWeakNsCmd {
            state.weak_ns.clear();
        }
        let (ns, rest) = split_first_ws_token(tail);
        state.weak_ns.extend(split_ns_parts(ns));
        let next = strip_leading_in_prefixes(rest);
        if next.is_empty() {
            state.active_cmd = ActiveUserCmd::PendingWeakNsCmd;
            return None;
        }
        state.active_cmd = ActiveUserCmd::PendingWeakNsCmd;
        s = next;
    }
}

pub(super) fn split_first_ws_token(s: &str) -> (&str, &str) {
    let trimmed = s.trim_start();
    match trimmed.find(char::is_whitespace) {
        Some(pos) => (&trimmed[..pos], trimmed[pos..].trim_start()),
        None => (trimmed, ""),
    }
}

pub(super) fn split_ns_parts(ns: &str) -> Vec<String> {
    ns.split('.')
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .collect()
}

pub(super) fn push_namespace_ident(trimmed: &str, scope_stack: &mut Vec<UserScopeEntry>) {
    let (ns, _) = split_first_ws_token(trimmed);
    let parts = split_ns_parts(ns);
    if !parts.is_empty() {
        scope_stack.push(UserScopeEntry::Namespace(parts));
    }
}

pub(super) fn strip_kw_ws<'a>(s: &'a str, kw: &str) -> Option<&'a str> {
    let after = s.strip_prefix(kw)?;
    after
        .starts_with(char::is_whitespace)
        .then(|| after.trim_start())
}

pub(super) fn strip_lean_guillemets(src: &str) -> String {
    src.chars().filter(|&c| c != '«' && c != '»').collect()
}

pub(super) const DECL_MODIFIERS: &[&str] = &[
    "private",
    "protected",
    "noncomputable",
    "unsafe",
    "partial",
    "nonrec",
    "public",
    "meta",
    "local",
    "scoped",
];

pub(super) struct CompatSegmentCtx<'a> {
    pub(super) file_label: &'a str,
    pub(super) line_num: usize,
    pub(super) stage: DiagnosticStage,
    pub(super) trimmed: &'a str,
    pub(super) is_indented: bool,
    pub(super) active_ns: &'a [String],
}

fn handle_mutual_segment(state: &mut CompatScanState) {
    let entry = if state.active_cmd == ActiveUserCmd::PendingWeakNsCmd && !state.weak_ns.is_empty()
    {
        UserScopeEntry::Namespace(std::mem::take(&mut state.weak_ns))
    } else {
        state.weak_ns.clear();
        UserScopeEntry::Section(None)
    };
    state.scope_stack.push(entry);
    state.active_cmd = ActiveUserCmd::None;
}

fn handle_named_decl_segment(
    ctx: &CompatSegmentCtx<'_>,
    kw: &'static str,
    tail: &str,
    state: &mut CompatScanState,
    diags: &mut Vec<StructuredDiagnostic>,
) {
    let effective_ns = active_ns_for_new_cmd(ctx.active_ns, state);
    if tail.is_empty() {
        state.active_cmd = ActiveUserCmd::PendingDeclName(kw, ctx.line_num);
        return;
    }
    if let Some(tok) = first_lean_decl_token(tail) {
        check_compat_alias_target(
            ctx.file_label,
            ctx.line_num,
            ctx.stage,
            kw,
            &tok,
            &effective_ns,
            diags,
        );
    }
    state.active_cmd = ActiveUserCmd::None;
    state.weak_ns.clear();
}

pub(super) fn process_compat_alias_segment(
    ctx: &CompatSegmentCtx<'_>,
    state: &mut CompatScanState,
    diags: &mut Vec<StructuredDiagnostic>,
) {
    let rest = strip_decl_modifiers_loop(ctx.trimmed);
    if rest.is_empty() {
        return;
    }
    if rest == "mutual" {
        handle_mutual_segment(state);
        return;
    }
    if let Some((kw, tail)) = match_keyword_prefix(rest, META_OR_INSTANCE_KEYWORDS, true) {
        let effective_ns = active_ns_for_new_cmd(ctx.active_ns, state);
        state.active_cmd = ActiveUserCmd::MetaOrInstance(kw);
        check_meta_command_segment(
            ctx.file_label,
            ctx.line_num,
            ctx.stage,
            kw,
            tail,
            &effective_ns,
            diags,
        );
        return;
    }
    if let Some((kw, tail)) = match_keyword_prefix(rest, NAMED_DECL_KEYWORDS, false) {
        handle_named_decl_segment(ctx, kw, tail, state, diags);
        return;
    }
    if !ctx.is_indented
        && !rest.ends_with(" in")
        && NEUTRAL_CMD_PREFIXES.iter().any(|p| rest.starts_with(p))
    {
        state.active_cmd = ActiveUserCmd::None;
        state.weak_ns.clear();
        return;
    }
    handle_compat_continuation(
        ctx.file_label,
        ctx.line_num,
        ctx.stage,
        ctx.trimmed,
        ctx.active_ns,
        state,
        diags,
    );
}

pub(super) fn active_ns_for_new_cmd(
    active_ns: &[String],
    state: &mut CompatScanState,
) -> Vec<String> {
    if state.active_cmd == ActiveUserCmd::PendingWeakNsCmd {
        return active_ns.to_vec();
    }
    state.weak_ns.clear();
    active_namespace_segments(&state.scope_stack, &[])
}

pub(super) fn handle_compat_continuation(
    file_label: &str,
    line_num: usize,
    stage: DiagnosticStage,
    trimmed: &str,
    active_ns: &[String],
    state: &mut CompatScanState,
    diags: &mut Vec<StructuredDiagnostic>,
) {
    match state.active_cmd {
        ActiveUserCmd::None
        | ActiveUserCmd::PendingNamespace
        | ActiveUserCmd::PendingWeakNsIdent => {}
        ActiveUserCmd::PendingWeakNsCmd => {
            if !trimmed.ends_with(" in") {
                state.active_cmd = ActiveUserCmd::None;
                state.weak_ns.clear();
            }
        }
        ActiveUserCmd::PendingDeclName(kw, kw_line) => {
            if let Some(tok) = first_lean_decl_token(trimmed) {
                check_compat_alias_target(file_label, kw_line, stage, kw, &tok, active_ns, diags);
                state.active_cmd = ActiveUserCmd::None;
                state.weak_ns.clear();
            }
        }
        ActiveUserCmd::MetaOrInstance(kw) => {
            check_meta_command_segment(file_label, line_num, stage, kw, trimmed, active_ns, diags);
        }
    }
}

fn is_keyword_boundary(after: &str, allow_colon_suffix: bool) -> bool {
    let basic = after.starts_with(char::is_whitespace)
        || matches!(after.as_bytes().first(), Some(b'[' | b'(' | b'{'));
    basic || (allow_colon_suffix && matches!(after.as_bytes().first(), Some(b':' | b'"')))
}

pub(super) fn match_keyword_prefix<'a>(
    rest: &'a str,
    keywords: &[&'static str],
    allow_colon_suffix: bool,
) -> Option<(&'static str, &'a str)> {
    for &kw in keywords {
        if rest == kw {
            return Some((kw, ""));
        }
        if let Some(after) = rest.strip_prefix(kw) {
            if is_keyword_boundary(after, allow_colon_suffix) {
                return Some((kw, after.trim_start()));
            }
        }
    }
    None
}

pub(super) fn check_meta_command_segment(
    file_label: &str,
    line_num: usize,
    stage: DiagnosticStage,
    kw: &str,
    tail: &str,
    active_ns: &[String],
    diags: &mut Vec<StructuredDiagnostic>,
) {
    if tail.is_empty() {
        return;
    }
    if line_mentions_forbidden_compat_symbol(tail)
        || meta_tail_targets_ord_clamp_in_ns(tail, active_ns)
    {
        diags.push(compat_injection_diag(file_label, line_num, stage, kw));
        return;
    }
    if kw == "instance" {
        if let Some(tok) = first_lean_decl_token(tail) {
            check_compat_alias_target(file_label, line_num, stage, kw, &tok, active_ns, diags);
        }
    }
}

pub(super) fn meta_tail_targets_ord_clamp_in_ns(tail: &str, active_ns: &[String]) -> bool {
    let ns_joined = active_ns.join(".");
    let in_ord_ns = ns_joined == "CoreModels.core.cmp.Ord"
        || ns_joined == "core.cmp.Ord"
        || ns_joined.ends_with(".core.cmp.Ord");
    in_ord_ns && contains_lean_word(tail, "clamp")
}

pub(super) fn active_namespace_segments(
    scope_stack: &[UserScopeEntry],
    weak_ns: &[String],
) -> Vec<String> {
    let mut segs = Vec::new();
    for entry in scope_stack {
        if let UserScopeEntry::Namespace(parts) = entry {
            segs.extend(parts.iter().cloned());
        }
    }
    segs.extend(weak_ns.iter().cloned());
    segs
}
