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

enum CommentScanStep {
    StopLine,
    Advance(usize),
}

fn step_outside_block_comment(
    bytes: &[u8],
    i: usize,
    in_string: &mut bool,
) -> Option<CommentScanStep> {
    if !*in_string && bytes[i] == b'-' && bytes.get(i + 1) == Some(&b'-') {
        return Some(CommentScanStep::StopLine);
    }
    if bytes[i] == b'"' {
        *in_string = !*in_string;
        return Some(CommentScanStep::Advance(i + 1));
    }
    if *in_string && bytes[i] == b'\\' {
        return Some(CommentScanStep::Advance(i + 2));
    }
    None
}

fn step_block_comment_delims(bytes: &[u8], i: usize, depth: &mut usize) -> usize {
    if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'-') {
        *depth += 1;
        return i + 2;
    }
    if *depth > 0 && bytes[i] == b'-' && bytes.get(i + 1) == Some(&b'/') {
        *depth -= 1;
        return i + 2;
    }
    i + 1
}

pub(super) fn update_block_comment_depth(line: &str, mut depth: usize) -> usize {
    let bytes = line.as_bytes();
    let mut i = 0;
    let mut in_string = false;
    while i < bytes.len() {
        if depth == 0 {
            match step_outside_block_comment(bytes, i, &mut in_string) {
                Some(CommentScanStep::StopLine) => break,
                Some(CommentScanStep::Advance(next)) => {
                    i = next;
                    continue;
                }
                None => {}
            }
        }
        i = if !in_string {
            step_block_comment_delims(bytes, i, &mut depth)
        } else {
            i + 1
        };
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

fn extract_rust_doc_path_line(trimmed: &str) -> Option<String> {
    if !(trimmed.starts_with("/--") || trimmed.starts_with("Trait ")) {
        return None;
    }
    let bracket_start = trimmed.find('[')?;
    let bracket_end = trimmed[bracket_start + 1..].find(']')?;
    let candidate = &trimmed[bracket_start + 1..bracket_start + 1 + bracket_end];
    candidate.contains("::").then(|| candidate.to_string())
}

fn extract_source_span_line(trimmed: &str) -> Option<crate::diagnostics::SourceSpan> {
    let pos = trimmed.find("Source:")?;
    crate::diagnostics::parse_aeneas_source_span(&trimmed[pos..])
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
            rust_doc_path = extract_rust_doc_path_line(trimmed);
        }
        if source_file.is_none() {
            if let Some(span) = extract_source_span_line(trimmed) {
                source_file = Some(span.file);
                source_line = span.line;
                source_col = span.col;
            }
        }
    }
    (rust_doc_path, source_file, source_line, source_col)
}

fn is_named_decl_keyword(kw: &str) -> bool {
    matches!(
        kw,
        "def"
            | "abbrev"
            | "theorem"
            | "lemma"
            | "structure"
            | "inductive"
            | "class"
            | "impl_def"
            | "axiom"
            | "opaque"
    )
}

fn collect_decl_header_tokens(
    line: &str,
    offset: usize,
    first_slice: &str,
    comment_depth: &mut usize,
    tokens: &mut Vec<String>,
) {
    let cleaned = if offset == 0 {
        first_slice.to_string()
    } else {
        let mut buf = String::new();
        strip_comments_from_line(line, comment_depth, &mut buf);
        buf
    };
    let t = cleaned.trim();
    if t.is_empty() {
        return;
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
}

pub(super) fn extract_decl_name(block: &str) -> Option<String> {
    let lines: Vec<&str> = block.lines().collect();
    let (header_idx, first_slice, mut comment_depth) = find_decl_header(&lines)?;
    let mut tokens = Vec::new();
    for (offset, line) in lines[header_idx..].iter().enumerate() {
        collect_decl_header_tokens(line, offset, &first_slice, &mut comment_depth, &mut tokens);
        if tokens.len() >= 2 {
            break;
        }
    }
    tokens
        .first()
        .filter(|kw| is_named_decl_keyword(kw.as_str()))
        .and_then(|_| tokens.get(1).cloned())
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

fn step_normal_header_line(
    line: &str,
    comment_depth: &mut usize,
    attr_depth: &mut usize,
) -> Option<String> {
    let trimmed = line.trim();
    if trimmed.is_empty() || trimmed.starts_with("--") {
        return None;
    }
    if trimmed.starts_with("@[") {
        return parse_attr_header_tail(trimmed, attr_depth, comment_depth);
    }
    strip_header_after_comment(trimmed, comment_depth, attr_depth)
}

fn step_decl_header_line(
    line: &str,
    comment_depth: &mut usize,
    attr_depth: &mut usize,
) -> Option<String> {
    if *comment_depth > 0 {
        return strip_header_after_comment(line, comment_depth, attr_depth);
    }
    if *attr_depth > 0 {
        return advance_multiline_attr_header(line, attr_depth, comment_depth);
    }
    step_normal_header_line(line, comment_depth, attr_depth)
}

pub(super) fn find_decl_header(lines: &[&str]) -> Option<(usize, String, usize)> {
    let mut comment_depth = 0usize;
    let mut attr_depth = 0usize;
    for (idx, &line) in lines.iter().enumerate() {
        if let Some(hdr) = step_decl_header_line(line, &mut comment_depth, &mut attr_depth) {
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
