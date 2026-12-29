use crate::process::CommandOutput;
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StageStatus {
    Passed,
    Failed,
    NotRun,
    NotApplicable,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StageOutcome {
    pub status: StageStatus,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub exit_code: Option<i32>,
    pub count: usize,
    pub passed_count: usize,
    pub failed_count: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

impl StageOutcome {
    pub fn not_run() -> Self {
        Self {
            status: StageStatus::NotRun,
            exit_code: None,
            count: 0,
            passed_count: 0,
            failed_count: 0,
            detail: None,
        }
    }

    pub fn not_run_with_detail(detail: impl Into<String>) -> Self {
        Self {
            status: StageStatus::NotRun,
            exit_code: None,
            count: 0,
            passed_count: 0,
            failed_count: 0,
            detail: Some(detail.into()),
        }
    }

    pub fn not_applicable(detail: impl Into<String>) -> Self {
        Self {
            status: StageStatus::NotApplicable,
            exit_code: None,
            count: 0,
            passed_count: 0,
            failed_count: 0,
            detail: Some(detail.into()),
        }
    }

    pub fn passed(exit_code: Option<i32>, count: usize, detail: Option<String>) -> Self {
        Self {
            status: StageStatus::Passed,
            exit_code,
            count,
            passed_count: count,
            failed_count: 0,
            detail,
        }
    }

    pub fn failed(
        exit_code: Option<i32>,
        count: usize,
        passed_count: usize,
        failed_count: usize,
        detail: Option<String>,
    ) -> Self {
        Self {
            status: StageStatus::Failed,
            exit_code,
            count,
            passed_count,
            failed_count,
            detail,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StageBreakdown {
    pub extract: StageOutcome,
    pub assemble: StageOutcome,
    pub lean: StageOutcome,
    pub lean_kernel: StageOutcome,
    pub nanoda_kernel: StageOutcome,
    pub unmapped: StageOutcome,
}

impl StageBreakdown {
    pub fn not_run_all(needs_lean_kernel: bool, needs_nanoda: bool, needs_coverage: bool) -> Self {
        Self {
            extract: StageOutcome::not_run(),
            assemble: StageOutcome::not_run(),
            lean: StageOutcome::not_run(),
            lean_kernel: if needs_lean_kernel {
                StageOutcome::not_run()
            } else {
                StageOutcome::not_applicable(
                    "lightweight mode is diagnostic-only and does not run comparator/kernel verification",
                )
            },
            nanoda_kernel: if needs_nanoda {
                StageOutcome::not_run()
            } else {
                StageOutcome::not_applicable("nanoda external kernel applies only to critical mode")
            },
            unmapped: if needs_coverage {
                StageOutcome::not_run()
            } else {
                StageOutcome::not_applicable(
                    "obligation coverage applies only when enabled in strict/critical mode",
                )
            },
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DiagnosticStage {
    Preflight,
    Baseline,
    RuntimeProfile,
    Extract,
    Assemble,
    Lean,
    LeanKernel,
    NanodaKernel,
    Coverage,
    Callsite,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RootCauseCategory {
    MissingTool,
    BaselineViolation,
    RuntimeBundleIncomplete,
    RuntimeDigestMismatch,
    RuntimeImportError,
    CacheIntegrityError,
    WorkspaceBoundaryEscape,
    MissingWorkspaceDependency,
    LockfileError,
    UnsupportedDependency,
    UnsupportedFeatureOrCfg,
    WorkspaceResolutionError,
    UnsupportedFloatExpr,
    AeneasExtractError,
    CharonExtractError,
    ExtractTimeout,
    MissingExternalDef,
    MissingRuntimeSymbol,
    AssemblyError,
    LeanElaborationError,
    StatementMismatch,
    ForbiddenAxiom,
    ForbiddenConstruct,
    KernelRejected,
    NanodaRejected,
    UnmappedFunction,
    UngroundedMapping,
    UnextractedFunction,
    StaleObligation,
    InvalidWaiver,
    TranslationJsonError,
    UnregisteredCallsite,
    MissingCallsite,
    ArgRoleMismatch,
    UnsupportedCallConstruct,
    PanicInsteadOfReject,
    StaleReceipt,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceSpan {
    pub file: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub col: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub end_line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub end_col: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructuredDiagnostic {
    pub stage: DiagnosticStage,
    pub category: RootCauseCategory,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub exit_code: Option<i32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub symbol: Option<String>,
}

/// Classify `cargo-hax` / Charon / Aeneas extraction errors while preserving Rust source spans
/// and distinguishing specific float translation failures (`> 0.` / float constants in Aeneas)
/// without generalizing to all float syntax.
pub fn classify_extract_diagnostics(
    out: &CommandOutput,
    crate_dir: Option<&Path>,
) -> Vec<StructuredDiagnostic> {
    if out.timed_out {
        return vec![StructuredDiagnostic {
            stage: DiagnosticStage::Extract,
            category: RootCauseCategory::ExtractTimeout,
            message: "cargo-hax extraction timed out".to_string(),
            span: None,
            exit_code: Some(out.exit_code),
            symbol: None,
        }];
    }
    if out.exit_code == 0 {
        return Vec::new();
    }

    let combined = out.combined();
    let mut diags = parse_aeneas_errors(&combined, out.exit_code, crate_dir);
    if diags.is_empty() {
        diags.push(fallback_extract_diagnostic(&combined, out.exit_code));
    }
    diags
}

fn parse_aeneas_errors(
    combined: &str,
    exit_code: i32,
    crate_dir: Option<&Path>,
) -> Vec<StructuredDiagnostic> {
    let lines: Vec<&str> = combined.lines().collect();
    let mut diags = Vec::new();
    let mut idx = 0;

    while idx < lines.len() {
        let trimmed = strip_aeneas_prefix(lines[idx]);
        if let Some(err_msg) = trimmed.strip_prefix("[Error]") {
            let msg = err_msg.trim();
            let span = lines
                .get(idx + 1)
                .map(|next| strip_aeneas_prefix(next))
                .and_then(|clean| parse_aeneas_source_span(&clean));
            let symbol = find_nearby_aeneas_pattern(&lines, idx);
            let category = classify_aeneas_error_category(msg, span.as_ref(), crate_dir);
            diags.push(StructuredDiagnostic {
                stage: DiagnosticStage::Extract,
                category,
                message: msg.to_string(),
                span,
                exit_code: Some(exit_code),
                symbol,
            });
        }
        idx += 1;
    }

    diags
}

fn strip_aeneas_prefix(line: &str) -> String {
    let no_ansi = strip_ansi_escapes(line);
    let trimmed = no_ansi.trim();
    if let Some(pos) = trimmed.find("aeneas > ") {
        trimmed[pos + "aeneas > ".len()..].trim().to_string()
    } else {
        trimmed.to_string()
    }
}

fn strip_ansi_escapes(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\x1b' && chars.peek() == Some(&'[') {
            chars.next();
            for next in chars.by_ref() {
                if next.is_ascii_alphabetic() {
                    break;
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// Parse Aeneas span lines such as `Source: 'src/lib.rs', lines 5:4-5:12`.
pub fn parse_aeneas_source_span(line: &str) -> Option<SourceSpan> {
    let rest = line
        .strip_prefix("Source:")
        .or_else(|| line.strip_prefix("Definition span:"))?
        .trim();
    let after_open = rest.strip_prefix('\'')?;
    let end_quote = after_open.find('\'')?;
    let file = after_open[..end_quote].replace('\\', "/");
    let tail = after_open[end_quote + 1..].trim();
    let lines_part = tail
        .strip_prefix(',')
        .map(str::trim)
        .and_then(|s| s.strip_prefix("lines "))?;
    parse_line_range(&file, lines_part)
}

fn parse_line_range(file: &str, range: &str) -> Option<SourceSpan> {
    let range_tok = range.split_whitespace().next()?;
    let (start_s, end_s) = range_tok.split_once('-')?;
    let (line, col) = parse_line_col(start_s)?;
    let (end_line, end_col) = parse_line_col(end_s)?;
    Some(SourceSpan {
        file: file.to_string(),
        line: Some(line),
        col: Some(col),
        end_line: Some(end_line),
        end_col: Some(end_col),
    })
}

fn parse_line_col(s: &str) -> Option<(usize, usize)> {
    let (l, c) = s.trim().split_once(':')?;
    Some((l.parse().ok()?, c.parse().ok()?))
}

fn find_nearby_aeneas_pattern(lines: &[&str], err_idx: usize) -> Option<String> {
    let end = (err_idx + 8).min(lines.len());
    for line in &lines[err_idx..end] {
        let clean = strip_aeneas_prefix(line);
        if let Some(rest) = clean.strip_prefix("Name pattern:") {
            let trimmed = rest.trim().trim_matches('\'');
            if !trimmed.is_empty() {
                return Some(trimmed.to_string());
            }
        }
    }
    None
}

fn classify_aeneas_error_category(
    msg: &str,
    span: Option<&SourceSpan>,
    crate_dir: Option<&Path>,
) -> RootCauseCategory {
    let lower = msg.to_ascii_lowercase();
    if lower.contains("float") {
        return RootCauseCategory::UnsupportedFloatExpr;
    }
    if lower.contains("improperly typed constant value")
        && span_looks_like_float_expr(span, crate_dir)
    {
        return RootCauseCategory::UnsupportedFloatExpr;
    }
    RootCauseCategory::AeneasExtractError
}

fn span_looks_like_float_expr(span: Option<&SourceSpan>, crate_dir: Option<&Path>) -> bool {
    let (Some(span), Some(root)) = (span, crate_dir) else {
        return false;
    };
    let Ok(src) = fs::read_to_string(root.join(&span.file)) else {
        return false;
    };
    let Some(snippet) = extract_span_text(&src, span) else {
        return false;
    };
    contains_float_literal_token(&snippet) || contains_float_type_token(&snippet)
}

fn extract_span_text(src: &str, span: &SourceSpan) -> Option<String> {
    let start_line = span.line?.checked_sub(1)?;
    let end_line = span.end_line.unwrap_or(span.line?).saturating_sub(1);
    let lines: Vec<&str> = src.lines().collect();
    if start_line >= lines.len() {
        return None;
    }
    let last = end_line.min(lines.len() - 1);
    if start_line == last {
        return Some(slice_single_line(lines[start_line], span.col, span.end_col));
    }
    Some(slice_multiline_span(&lines, start_line, last, span))
}

fn slice_multiline_span(
    lines: &[&str],
    start_line: usize,
    last: usize,
    span: &SourceSpan,
) -> String {
    let mut parts = Vec::new();
    for (idx, line) in lines.iter().enumerate().take(last + 1).skip(start_line) {
        if idx == start_line {
            parts.push(slice_from_col(line, span.col));
        } else if idx == last {
            parts.push(slice_to_col(line, span.end_col));
        } else {
            parts.push((*line).to_string());
        }
    }
    parts.join("\n")
}

fn slice_single_line(line: &str, col: Option<usize>, end_col: Option<usize>) -> String {
    let chars: Vec<char> = line.chars().collect();
    let s = col.unwrap_or(0).min(chars.len());
    let e = end_col.unwrap_or(chars.len()).min(chars.len());
    if s < e {
        chars[s..e].iter().collect()
    } else {
        line.to_string()
    }
}

fn slice_from_col(line: &str, col: Option<usize>) -> String {
    let chars: Vec<char> = line.chars().collect();
    let s = col.unwrap_or(0).min(chars.len());
    chars[s..].iter().collect()
}

fn slice_to_col(line: &str, end_col: Option<usize>) -> String {
    let chars: Vec<char> = line.chars().collect();
    let e = end_col.unwrap_or(chars.len()).min(chars.len());
    chars[..e].iter().collect()
}

fn contains_float_type_token(snippet: &str) -> bool {
    snippet
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|tok| tok == "f32" || tok == "f64")
}

fn contains_float_literal_token(line: &str) -> bool {
    let bytes = line.as_bytes();
    for (idx, b) in bytes.iter().enumerate() {
        if *b == b'.' && is_float_dot_at(bytes, idx) {
            return true;
        }
        if matches!(*b, b'f' | b'F') && is_float_suffix_at(bytes, idx) {
            return true;
        }
    }
    false
}

fn is_float_dot_at(bytes: &[u8], idx: usize) -> bool {
    let prev_digit = idx > 0 && bytes[idx - 1].is_ascii_digit();
    let next_ok = idx + 1 >= bytes.len()
        || (!bytes[idx + 1].is_ascii_alphabetic()
            && bytes[idx + 1] != b'.'
            && bytes[idx + 1] != b'_');
    prev_digit && next_ok
}

fn is_float_suffix_at(bytes: &[u8], idx: usize) -> bool {
    let prev_ok = idx > 0 && (bytes[idx - 1].is_ascii_digit() || bytes[idx - 1] == b'_');
    let tail = &bytes[idx..];
    prev_ok && (tail.starts_with(b"f32") || tail.starts_with(b"f64"))
}

fn fallback_extract_diagnostic(combined: &str, exit_code: i32) -> StructuredDiagnostic {
    let lower = combined.to_ascii_lowercase();
    let category = if lower.contains("aeneas exited") {
        RootCauseCategory::AeneasExtractError
    } else if lower.contains("charon") || lower.contains("rustc") || lower.contains("error[e") {
        RootCauseCategory::CharonExtractError
    } else {
        RootCauseCategory::AeneasExtractError
    };
    let summary_line = combined
        .lines()
        .map(str::trim)
        .find(|l| l.starts_with("error:") || l.contains("[Error]"))
        .unwrap_or("cargo-hax extraction failed")
        .to_string();
    StructuredDiagnostic {
        stage: DiagnosticStage::Extract,
        category,
        message: summary_line,
        span: None,
        exit_code: Some(exit_code),
        symbol: None,
    }
}

/// Classify Lean / `lake comparator` diagnostics into structured root-cause categories,
/// distinguishing missing runtime modules, missing symbols, statement mismatches, and axioms.
pub fn classify_lean_diagnostics(
    output: &str,
    exit_code: Option<i32>,
    stage_hint: DiagnosticStage,
) -> Vec<StructuredDiagnostic> {
    let mut diags = Vec::new();
    for line in output.lines() {
        if let Some(diag) = classify_lean_line(line, exit_code, stage_hint) {
            diags.push(diag);
        }
    }
    diags
}

fn classify_lean_line(
    line: &str,
    exit_code: Option<i32>,
    stage_hint: DiagnosticStage,
) -> Option<StructuredDiagnostic> {
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return None;
    }
    let span = parse_lean_location_span(trimmed);
    if let Some(sym) = extract_quoted_after(trimmed, "unknown module prefix ") {
        return Some(StructuredDiagnostic {
            stage: DiagnosticStage::RuntimeProfile,
            category: RootCauseCategory::RuntimeImportError,
            message: trimmed.to_string(),
            span,
            exit_code,
            symbol: Some(sym),
        });
    }
    if let Some(sym) = extract_missing_symbol(trimmed) {
        return Some(StructuredDiagnostic {
            stage: stage_hint,
            category: RootCauseCategory::MissingRuntimeSymbol,
            message: trimmed.to_string(),
            span,
            exit_code,
            symbol: Some(sym),
        });
    }
    classify_lean_keyword_error(trimmed, span, exit_code, stage_hint)
}

mod compat_guard;
pub use compat_guard::*;
mod external_templates;
pub use external_templates::*;

#[cfg(test)]
mod tests;
