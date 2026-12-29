use super::inventory::CallsiteDependencyGraph;
use super::roles::{CallsiteEvaluationReport, CallsiteObligationSpec};
use super::CALLSITE_DIAGNOSTICS_SCHEMA;
use crate::cli::VerificationMode;
use crate::comparator::ComparatorReport;
use crate::diagnostics::{DiagnosticStage, SourceSpan};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DiagnosticAttribution {
    Passed,
    PrimaryFailure,
    BlockedByDependency,
    NotRun,
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum KernelRunState {
    Accepted,
    Rejected,
    NotRun,
    NotApplicable,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoremDiagnostic {
    pub theorem: String,
    pub attribution: DiagnosticAttribution,
    pub stage: DiagnosticStage,
    pub reason: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
    pub lean_kernel_state: KernelRunState,
    pub nanoda_kernel_state: KernelRunState,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub blocked_by: Vec<String>,
    #[serde(default)]
    pub synthetic_sorry_isolated: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallsiteDiagnostic {
    pub obligation_id: String,
    pub entry: String,
    pub caller: String,
    pub callee: String,
    pub branch_path_signature: String,
    pub ordinal_in_branch: usize,
    pub theorem: String,
    pub attribution: DiagnosticAttribution,
    pub stage: DiagnosticStage,
    pub reason: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
    pub lean_kernel_state: KernelRunState,
    pub nanoda_kernel_state: KernelRunState,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub blocked_by: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GroupDiagnosticsReport {
    pub schema: String,
    pub whole_group_passed: bool,
    pub failure_summary: String,
    pub primary_failure_count: usize,
    pub blocked_by_dependency_count: usize,
    pub not_run_count: usize,
    pub unknown_count: usize,
    pub lean_kernel_state: KernelRunState,
    pub nanoda_kernel_state: KernelRunState,
    pub theorem_diagnostics: Vec<TheoremDiagnostic>,
    pub callsite_diagnostics: Vec<CallsiteDiagnostic>,
}

pub struct GroupDiagnosticsInput<'a> {
    pub mode: VerificationMode,
    pub required_theorems: &'a [String],
    pub proved_theorems: &'a BTreeSet<String>,
    pub comparator: Option<&'a ComparatorReport>,
    pub solution_compile_output: &'a str,
    pub solution_sources: &'a [(String, String)],
    pub dep_graph: Option<&'a CallsiteDependencyGraph>,
    pub callsite_specs: &'a [CallsiteObligationSpec],
    pub callsite_eval: Option<&'a CallsiteEvaluationReport>,
    pub whole_group_passed: bool,
}

/// Detect Lean error-recovery synthetic `sorryAx` / `declaration uses 'sorry'` lines that arise
/// only after an earlier compilation error, so they are isolated from real kernel verdicts.
pub fn isolate_synthetic_sorry_lines(
    compile_output: &str,
    lean_build_passed: bool,
) -> BTreeSet<String> {
    isolate_synthetic_sorry_lines_with_sources(compile_output, lean_build_passed, &[])
}

/// Detect Lean error-recovery synthetic `sorryAx` / `declaration uses 'sorry'` lines using both
/// inline quoted declaration names and `file:line:col: warning:` span mapping against
/// `solution_sources` (matching real Lean 4.36 warnings such as
/// `Solution/Guarded.lean:8:8: warning: declaration uses 'sorry'`).
pub fn isolate_synthetic_sorry_lines_with_sources(
    compile_output: &str,
    lean_build_passed: bool,
    solution_sources: &[(String, String)],
) -> BTreeSet<String> {
    if lean_build_passed {
        return BTreeSet::new();
    }
    let thm_spans = index_theorem_line_ranges(solution_sources);
    collect_isolated_sorries(compile_output, &thm_spans)
}

fn collect_isolated_sorries(
    compile_output: &str,
    thm_spans: &BTreeMap<String, TheoremLineRange>,
) -> BTreeSet<String> {
    let mut isolated = BTreeSet::new();
    for line in compile_output.lines() {
        let trimmed = line.trim();
        if !is_synthetic_sorry_warning_line(trimmed) {
            continue;
        }
        if let Some(thm) = extract_quoted_decl_name(trimmed) {
            isolated.insert(thm);
        } else if let Some(parsed) = parse_lean_diag_line(trimmed, ": warning:") {
            if let Some(thm) = match_error_to_theorem(&parsed, thm_spans) {
                isolated.insert(thm);
            }
        }
    }
    isolated
}

fn is_synthetic_sorry_warning_line(trimmed: &str) -> bool {
    trimmed.contains("declaration uses 'sorry'")
        || trimmed.contains("uses 'sorryAx'")
        || (trimmed.contains("sorryAx") && trimmed.contains("warning:"))
}

fn extract_quoted_decl_name(line: &str) -> Option<String> {
    let mut rest = line;
    while let Some(start) = rest.find('\'') {
        let after_start = &rest[start + 1..];
        let end = after_start.find('\'')?;
        let name = &after_start[..end];
        if !name.is_empty() && name != "sorry" && name != "sorryAx" {
            return Some(name.to_string());
        }
        rest = &after_start[end + 1..];
    }
    None
}

/// Build structured per-theorem & per-callsite diagnostics while preserving whole-group
/// fail-closed blocking. Distinguishes `primary_failure`, `blocked_by_dependency`, `not_run`,
/// and `unknown`, isolates Lean error-recovery `sorryAx`, and explicitly records unexecuted
/// kernels as `not_run`.
pub fn build_group_diagnostics(input: &GroupDiagnosticsInput<'_>) -> GroupDiagnosticsReport {
    let (lean_k_state, nanoda_k_state) = resolve_kernel_states(input.mode, input.comparator);
    let lean_build_passed = input.comparator.is_some_and(|c| c.lean_build_passed);
    let thm_spans = index_theorem_line_ranges(input.solution_sources);
    let isolated_sorries = if lean_build_passed {
        BTreeSet::new()
    } else {
        collect_isolated_sorries(input.solution_compile_output, &thm_spans)
    };
    let compile_errs = parse_lean_compile_errors(input.solution_compile_output);
    let direct_thm_errs = map_errors_to_theorems(&compile_errs, &thm_spans, input.comparator);

    let theorem_diagnostics = attribute_theorems(
        input,
        lean_k_state,
        nanoda_k_state,
        &direct_thm_errs,
        &isolated_sorries,
    );
    let callsite_diagnostics =
        attribute_callsites(input, lean_k_state, nanoda_k_state, &theorem_diagnostics);

    summarize_group_diagnostics(
        input.whole_group_passed,
        lean_k_state,
        nanoda_k_state,
        theorem_diagnostics,
        callsite_diagnostics,
    )
}

fn resolve_kernel_states(
    mode: VerificationMode,
    comparator: Option<&ComparatorReport>,
) -> (KernelRunState, KernelRunState) {
    let Some(cmp) = comparator else {
        let nanoda = if mode == VerificationMode::Critical {
            KernelRunState::NotRun
        } else {
            KernelRunState::NotApplicable
        };
        return (KernelRunState::NotRun, nanoda);
    };
    let lean_state = if cmp.lean_kernel_accepted {
        KernelRunState::Accepted
    } else if cmp.lean_kernel_ran {
        KernelRunState::Rejected
    } else {
        KernelRunState::NotRun
    };
    let nanoda_state = if mode != VerificationMode::Critical {
        KernelRunState::NotApplicable
    } else if cmp.nanoda_kernel_accepted == Some(true) {
        KernelRunState::Accepted
    } else if cmp.nanoda_kernel_ran {
        KernelRunState::Rejected
    } else {
        KernelRunState::NotRun
    };
    (lean_state, nanoda_state)
}

#[derive(Debug, Clone)]
struct ParsedCompileError {
    file: String,
    line: Option<usize>,
    col: Option<usize>,
    message: String,
}

fn parse_lean_compile_errors(output: &str) -> Vec<ParsedCompileError> {
    let mut errs = Vec::new();
    for line in output.lines() {
        let trimmed = line.trim();
        if let Some(parsed) = parse_lean_error_line(trimmed) {
            errs.push(parsed);
        }
    }
    errs
}

fn parse_lean_error_line(line: &str) -> Option<ParsedCompileError> {
    parse_lean_diag_line(line, ": error:")
}

fn parse_lean_diag_line(line: &str, marker: &str) -> Option<ParsedCompileError> {
    let marker_pos = line.find(marker)?;
    let loc = &line[..marker_pos];
    let msg = line[marker_pos + marker.len()..].trim().to_string();
    let mut parts = loc.rsplitn(3, ':');
    let col = parts.next()?.parse::<usize>().ok()?;
    let line_num = parts.next()?.parse::<usize>().ok()?;
    let file = parts.next()?.trim().replace('\\', "/");
    Some(ParsedCompileError {
        file,
        line: Some(line_num),
        col: Some(col),
        message: msg,
    })
}

#[derive(Debug, Clone)]
struct TheoremLineRange {
    file: String,
    start_line: usize,
    end_line: usize,
}

fn index_theorem_line_ranges(sources: &[(String, String)]) -> BTreeMap<String, TheoremLineRange> {
    let mut ranges = BTreeMap::new();
    for (file, content) in sources {
        collect_file_theorem_ranges(file, content, &mut ranges);
    }
    ranges
}

fn collect_file_theorem_ranges(
    file: &str,
    content: &str,
    out: &mut BTreeMap<String, TheoremLineRange>,
) {
    let lines: Vec<&str> = content.lines().collect();
    let mut starts: Vec<(String, usize)> = Vec::new();
    for (idx, line) in lines.iter().enumerate() {
        if let Some(name) = parse_theorem_decl_name(line.trim()) {
            starts.push((name, idx + 1));
        }
    }
    for (i, (name, start_line)) in starts.iter().enumerate() {
        let end_line = starts
            .get(i + 1)
            .map(|(_, next_s)| next_s.saturating_sub(1))
            .unwrap_or(lines.len().max(*start_line));
        out.insert(
            name.clone(),
            TheoremLineRange {
                file: file.replace('\\', "/"),
                start_line: *start_line,
                end_line,
            },
        );
    }
}

fn parse_theorem_decl_name(trimmed: &str) -> Option<String> {
    let stripped = strip_leading_attrs(trimmed);
    let rest = stripped
        .strip_prefix("theorem ")
        .or_else(|| stripped.strip_prefix("lemma "))?;
    let name: String = rest
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '.' || *c == '\'')
        .collect();
    (!name.is_empty()).then_some(name)
}

fn strip_leading_attrs(mut s: &str) -> &str {
    loop {
        if let Some(after) = s.strip_prefix("@[") {
            if let Some(close) = after.find(']') {
                s = after[close + 1..].trim_start();
                continue;
            }
        }
        return s;
    }
}

fn map_errors_to_theorems(
    compile_errs: &[ParsedCompileError],
    thm_spans: &BTreeMap<String, TheoremLineRange>,
    comparator: Option<&ComparatorReport>,
) -> BTreeMap<String, (DiagnosticStage, String, Option<SourceSpan>)> {
    let mut direct = BTreeMap::new();
    for err in compile_errs {
        if let Some(thm) = match_error_to_theorem(err, thm_spans) {
            direct.entry(thm).or_insert_with(|| {
                (
                    DiagnosticStage::Lean,
                    err.message.clone(),
                    Some(SourceSpan {
                        file: err.file.clone(),
                        line: err.line,
                        col: err.col,
                        end_line: None,
                        end_col: None,
                    }),
                )
            });
        }
    }
    if let Some(cmp) = comparator {
        for err_msg in &cmp.errors {
            for thm in thm_spans.keys() {
                if err_msg.contains(thm.as_str()) {
                    direct
                        .entry(thm.clone())
                        .or_insert_with(|| (DiagnosticStage::LeanKernel, err_msg.clone(), None));
                }
            }
        }
    }
    direct
}

fn match_error_to_theorem(
    err: &ParsedCompileError,
    thm_spans: &BTreeMap<String, TheoremLineRange>,
) -> Option<String> {
    let err_line = err.line?;
    for (name, range) in thm_spans {
        let file_matches = err.file == range.file || err.file.ends_with(&range.file);
        if file_matches && err_line >= range.start_line && err_line <= range.end_line {
            return Some(name.clone());
        }
    }
    None
}

fn attribute_theorems(
    input: &GroupDiagnosticsInput<'_>,
    lean_k_state: KernelRunState,
    nanoda_k_state: KernelRunState,
    direct_errs: &BTreeMap<String, (DiagnosticStage, String, Option<SourceSpan>)>,
    isolated_sorries: &BTreeSet<String>,
) -> Vec<TheoremDiagnostic> {
    let primary_set: BTreeSet<String> = determine_primary_theorems(input, direct_errs);
    let mut out = Vec::with_capacity(input.required_theorems.len());
    for thm in input.required_theorems {
        let diag = build_single_theorem_diag(
            thm,
            input,
            lean_k_state,
            nanoda_k_state,
            direct_errs,
            &primary_set,
            isolated_sorries,
        );
        out.push(diag);
    }
    out
}

fn determine_primary_theorems(
    input: &GroupDiagnosticsInput<'_>,
    direct_errs: &BTreeMap<String, (DiagnosticStage, String, Option<SourceSpan>)>,
) -> BTreeSet<String> {
    let dep_map = input.dep_graph.map(|g| &g.theorem_deps);
    let mut primaries = BTreeSet::new();
    for thm in direct_errs.keys() {
        let blocked_by_failed_dep = dep_map.is_some_and(|deps| {
            deps.get(thm)
                .is_some_and(|ds| ds.iter().any(|d| direct_errs.contains_key(d)))
        });
        if !blocked_by_failed_dep {
            primaries.insert(thm.clone());
        }
    }
    primaries
}

fn build_single_theorem_diag(
    thm: &str,
    input: &GroupDiagnosticsInput<'_>,
    lean_k_state: KernelRunState,
    nanoda_k_state: KernelRunState,
    direct_errs: &BTreeMap<String, (DiagnosticStage, String, Option<SourceSpan>)>,
    primary_set: &BTreeSet<String>,
    isolated_sorries: &BTreeSet<String>,
) -> TheoremDiagnostic {
    let sorry_isolated = isolated_sorries.contains(thm);
    if input.proved_theorems.contains(thm) && !sorry_isolated {
        return TheoremDiagnostic {
            theorem: thm.to_string(),
            attribution: DiagnosticAttribution::Passed,
            stage: DiagnosticStage::LeanKernel,
            reason: "verified by required kernel(s)".to_string(),
            span: None,
            lean_kernel_state: lean_k_state,
            nanoda_kernel_state: nanoda_k_state,
            blocked_by: Vec::new(),
            synthetic_sorry_isolated: false,
        };
    }
    let failed_deps = find_failed_theorem_deps(thm, input.dep_graph, direct_errs, primary_set);
    if !failed_deps.is_empty() && !primary_set.contains(thm) {
        return TheoremDiagnostic {
            theorem: thm.to_string(),
            attribution: DiagnosticAttribution::BlockedByDependency,
            stage: DiagnosticStage::Lean,
            reason: format!(
                "blocked by upstream failure in dependency theorem(s): {}",
                failed_deps.join(", ")
            ),
            span: None,
            lean_kernel_state: lean_k_state,
            nanoda_kernel_state: nanoda_k_state,
            blocked_by: failed_deps,
            synthetic_sorry_isolated: sorry_isolated,
        };
    }
    if let Some((stage, msg, span)) = direct_errs.get(thm) {
        return TheoremDiagnostic {
            theorem: thm.to_string(),
            attribution: DiagnosticAttribution::PrimaryFailure,
            stage: *stage,
            reason: msg.clone(),
            span: span.clone(),
            lean_kernel_state: lean_k_state,
            nanoda_kernel_state: nanoda_k_state,
            blocked_by: Vec::new(),
            synthetic_sorry_isolated: sorry_isolated,
        };
    }
    unmapped_theorem_diag(
        thm,
        input,
        lean_k_state,
        nanoda_k_state,
        primary_set,
        sorry_isolated,
    )
}

fn unmapped_theorem_diag(
    thm: &str,
    input: &GroupDiagnosticsInput<'_>,
    lean_k_state: KernelRunState,
    nanoda_k_state: KernelRunState,
    primary_set: &BTreeSet<String>,
    sorry_isolated: bool,
) -> TheoremDiagnostic {
    let (attribution, stage, reason) = if input.comparator.is_none() {
        (
            DiagnosticAttribution::NotRun,
            DiagnosticStage::Extract,
            "comparator and kernels did not run (earlier stage failed)".to_string(),
        )
    } else if !primary_set.is_empty() {
        (
            DiagnosticAttribution::NotRun,
            DiagnosticStage::LeanKernel,
            "not verified by kernels because group build failed on another primary target"
                .to_string(),
        )
    } else {
        (
            DiagnosticAttribution::Unknown,
            DiagnosticStage::Lean,
            "group verification failed without attributable per-theorem span".to_string(),
        )
    };
    TheoremDiagnostic {
        theorem: thm.to_string(),
        attribution,
        stage,
        reason,
        span: None,
        lean_kernel_state: lean_k_state,
        nanoda_kernel_state: nanoda_k_state,
        blocked_by: Vec::new(),
        synthetic_sorry_isolated: sorry_isolated,
    }
}

fn find_failed_theorem_deps(
    thm: &str,
    dep_graph: Option<&CallsiteDependencyGraph>,
    direct_errs: &BTreeMap<String, (DiagnosticStage, String, Option<SourceSpan>)>,
    primary_set: &BTreeSet<String>,
) -> Vec<String> {
    let Some(graph) = dep_graph else {
        return Vec::new();
    };
    let mut visited = BTreeSet::new();
    let mut stack: Vec<String> = graph
        .theorem_deps
        .get(thm)
        .map(|s| s.iter().cloned().collect())
        .unwrap_or_default();
    let mut blockers = BTreeSet::new();
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur.clone()) {
            continue;
        }
        if primary_set.contains(&cur) || direct_errs.contains_key(&cur) {
            blockers.insert(cur.clone());
        }
        if let Some(next) = graph.theorem_deps.get(&cur) {
            stack.extend(next.iter().cloned());
        }
    }
    blockers.into_iter().collect()
}

fn attribute_callsites(
    input: &GroupDiagnosticsInput<'_>,
    lean_k_state: KernelRunState,
    nanoda_k_state: KernelRunState,
    thm_diags: &[TheoremDiagnostic],
) -> Vec<CallsiteDiagnostic> {
    let thm_map: BTreeMap<&str, &TheoremDiagnostic> =
        thm_diags.iter().map(|d| (d.theorem.as_str(), d)).collect();
    let eval_map: BTreeMap<&str, &super::roles::CallsiteObligationResult> = input
        .callsite_eval
        .map(|ev| {
            ev.obligations
                .iter()
                .map(|o| (o.obligation_id.as_str(), o))
                .collect()
        })
        .unwrap_or_default();

    input
        .callsite_specs
        .iter()
        .map(|spec| {
            build_single_callsite_diag(
                spec,
                eval_map.get(spec.obligation_id.as_str()).copied(),
                thm_map.get(spec.theorem.as_str()).copied(),
                spec.callee_theorem
                    .as_deref()
                    .and_then(|ct| thm_map.get(ct).copied()),
                lean_k_state,
                nanoda_k_state,
            )
        })
        .collect()
}

fn build_single_callsite_diag(
    spec: &CallsiteObligationSpec,
    eval_res: Option<&super::roles::CallsiteObligationResult>,
    thm_diag: Option<&TheoremDiagnostic>,
    callee_thm_diag: Option<&TheoremDiagnostic>,
    lean_k_state: KernelRunState,
    nanoda_k_state: KernelRunState,
) -> CallsiteDiagnostic {
    if let Some(res) = eval_res {
        if !res.matched_in_candidate || !res.arg_roles_ok {
            return make_callsite_diag(
                spec,
                DiagnosticAttribution::PrimaryFailure,
                DiagnosticStage::Callsite,
                res.violations.join("; "),
                lean_k_state,
                nanoda_k_state,
                Vec::new(),
            );
        }
    }
    if let Some(cd) = callee_thm_diag {
        if cd.attribution == DiagnosticAttribution::PrimaryFailure {
            return make_callsite_diag(
                spec,
                DiagnosticAttribution::BlockedByDependency,
                cd.stage,
                format!("blocked by callee theorem `{}` failure", cd.theorem),
                lean_k_state,
                nanoda_k_state,
                vec![cd.theorem.clone()],
            );
        }
    }
    if let Some(td) = thm_diag {
        return make_callsite_diag(
            spec,
            td.attribution,
            td.stage,
            td.reason.clone(),
            td.lean_kernel_state,
            td.nanoda_kernel_state,
            td.blocked_by.clone(),
        );
    }
    make_callsite_diag(
        spec,
        DiagnosticAttribution::Unknown,
        DiagnosticStage::Callsite,
        "missing theorem diagnostic evidence for callsite obligation".to_string(),
        lean_k_state,
        nanoda_k_state,
        Vec::new(),
    )
}

fn make_callsite_diag(
    spec: &CallsiteObligationSpec,
    attribution: DiagnosticAttribution,
    stage: DiagnosticStage,
    reason: String,
    lean_kernel_state: KernelRunState,
    nanoda_kernel_state: KernelRunState,
    blocked_by: Vec<String>,
) -> CallsiteDiagnostic {
    CallsiteDiagnostic {
        obligation_id: spec.obligation_id.clone(),
        entry: spec.entry.clone(),
        caller: spec.caller.clone(),
        callee: spec.callee.clone(),
        branch_path_signature: spec.branch_path_signature.clone(),
        ordinal_in_branch: spec.ordinal_in_branch,
        theorem: spec.theorem.clone(),
        attribution,
        stage,
        reason,
        span: None,
        lean_kernel_state,
        nanoda_kernel_state,
        blocked_by,
    }
}

fn summarize_group_diagnostics(
    whole_group_passed: bool,
    lean_kernel_state: KernelRunState,
    nanoda_kernel_state: KernelRunState,
    theorem_diagnostics: Vec<TheoremDiagnostic>,
    callsite_diagnostics: Vec<CallsiteDiagnostic>,
) -> GroupDiagnosticsReport {
    let mut primary = 0usize;
    let mut blocked = 0usize;
    let mut not_run = 0usize;
    let mut unknown = 0usize;
    for d in &theorem_diagnostics {
        match d.attribution {
            DiagnosticAttribution::PrimaryFailure => primary += 1,
            DiagnosticAttribution::BlockedByDependency => blocked += 1,
            DiagnosticAttribution::NotRun => not_run += 1,
            DiagnosticAttribution::Unknown => unknown += 1,
            DiagnosticAttribution::Passed => {}
        }
    }
    let failure_summary = if whole_group_passed {
        "whole contract group passed".to_string()
    } else {
        format!(
            "whole contract group failed closed (primary={primary}, blocked_by_dependency={blocked}, not_run={not_run}, unknown={unknown})"
        )
    };
    GroupDiagnosticsReport {
        schema: CALLSITE_DIAGNOSTICS_SCHEMA.to_string(),
        whole_group_passed,
        failure_summary,
        primary_failure_count: primary,
        blocked_by_dependency_count: blocked,
        not_run_count: not_run,
        unknown_count: unknown,
        lean_kernel_state,
        nanoda_kernel_state,
        theorem_diagnostics,
        callsite_diagnostics,
    }
}
