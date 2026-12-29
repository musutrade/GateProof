use super::*;

/// Generate `Challenge.lean` solely inside the ephemeral temp directory (`:= by sorry` never
/// enters git-tracked `proofs/` files) and emit kernel-elaborated `GATE_TYPE_CONSTS` for each
/// declared theorem so obligation grounding relies on elaborated Lean types rather than text tokens.
pub fn render_ephemeral_challenge(contract: &ResolvedContract, crate_ns: &str) -> String {
    render_ephemeral_challenge_for_profile(contract, crate_ns, RuntimeProfile::MinimalPrelude)
}

pub fn render_ephemeral_challenge_for_profile(
    contract: &ResolvedContract,
    crate_ns: &str,
    profile: RuntimeProfile,
) -> String {
    let mut lines = vec![
        "import Model".to_string(),
        "import Lean.Elab.Command".to_string(),
    ];
    if profile == RuntimeProfile::AeneasCore {
        lines.push("open CoreModels Aeneas".to_string());
        lines.push("open Aeneas.Std hiding namespace core alloc".to_string());
        lines.push("open RustM ControlFlow Error".to_string());
        lines.push("open Std.Do".to_string());
    }
    lines.push(String::new());
    for (idx, thm) in contract.theorems.iter().enumerate() {
        lines.push(format!("section Challenge_{idx}"));
        let opens = if thm.open_namespaces.is_empty() {
            vec![crate_ns.to_string()]
        } else {
            thm.open_namespaces.clone()
        };
        for ns in opens {
            if !ns.trim().is_empty() {
                lines.push(format!("open {}", ns.trim()));
            }
        }
        lines.push(format!("{} := by sorry", thm.statement.trim()));
        lines.push(format!("end Challenge_{idx}"));
        lines.push(String::new());
    }

    let names_list = contract
        .theorems
        .iter()
        .map(|t| format!("`{}", t.name.trim()))
        .collect::<Vec<_>>()
        .join(", ");
    lines.push("run_cmd do".to_string());
    lines.push("  let env ← Lean.getEnv".to_string());
    lines.push(format!("  for n in [{names_list}] do"));
    lines.push("    if let some info := env.find? n then".to_string());
    lines.push("      let cs := info.type.getUsedConstants.toList.map toString".to_string());
    lines.push(
        "      Lean.logInfo s!\"GATE_TYPE_CONSTS {n} [{String.intercalate \", \" cs}]\""
            .to_string(),
    );
    lines.push(String::new());
    lines.join("\n")
}

pub fn render_solution_module(spec_texts: &[String]) -> String {
    render_solution_module_for_profile(spec_texts, RuntimeProfile::MinimalPrelude)
}

pub fn render_solution_module_for_profile(
    spec_texts: &[String],
    profile: RuntimeProfile,
) -> String {
    let mut header = vec!["import Model".to_string()];
    if profile == RuntimeProfile::AeneasCore {
        header.push("open CoreModels Aeneas".to_string());
        header.push("open Aeneas.Std hiding namespace core alloc".to_string());
        header.push("open RustM ControlFlow Error".to_string());
        header.push("open Std.Do".to_string());
    }
    let mut parts = vec![header.join("\n")];
    for spec in spec_texts {
        let trimmed = spec.trim();
        if !trimmed.is_empty() {
            parts.push(trimmed.to_string());
        }
    }
    format!("{}\n", parts.join("\n\n"))
}

#[cfg(test)]
pub(super) fn evaluate_comparator_output(
    out: CommandOutput,
    contract: &ResolvedContract,
    mode: VerificationMode,
    runtime_profile: RuntimeProfile,
    model_lean_sha256: String,
) -> ComparatorOutcome {
    evaluate_comparator_output_with_challenge(
        out,
        "",
        contract,
        mode,
        runtime_profile,
        model_lean_sha256,
    )
}

#[cfg(test)]
pub(super) fn evaluate_comparator_output_with_challenge(
    out: CommandOutput,
    challenge_output: &str,
    contract: &ResolvedContract,
    mode: VerificationMode,
    runtime_profile: RuntimeProfile,
    model_lean_sha256: String,
) -> ComparatorOutcome {
    let combined = out.combined();
    let inferred_build_ok = combined.contains("Running Lean default kernel on solution")
        || combined.contains("Running nanoda kernel on solution")
        || combined.contains("Lean default kernel accepts the solution")
        || combined.contains("Your solution is okay!")
        || combined.contains("statement do not match")
        || combined.contains("unpermitted axiom")
        || combined.contains("not found in environment");
    let cmp_ref = inferred_build_ok.then_some(&out);
    evaluate_comparator_output_with_build(ComparatorEvalInput {
        diagnostic_output: out.clone(),
        cmp_out: cmp_ref,
        fresh_lean_output: &combined,
        challenge_output,
        lean_build_passed: inferred_build_ok,
        contract,
        mode,
        runtime_profile,
        model_lean_sha256,
    })
}

pub(super) struct ComparatorEvalInput<'a> {
    pub(super) diagnostic_output: CommandOutput,
    pub(super) cmp_out: Option<&'a CommandOutput>,
    pub(super) fresh_lean_output: &'a str,
    pub(super) challenge_output: &'a str,
    pub(super) lean_build_passed: bool,
    pub(super) contract: &'a ResolvedContract,
    pub(super) mode: VerificationMode,
    pub(super) runtime_profile: RuntimeProfile,
    pub(super) model_lean_sha256: String,
}

pub(super) fn evaluate_comparator_output_with_build(
    eval: ComparatorEvalInput<'_>,
) -> ComparatorOutcome {
    let ComparatorEvalInput {
        diagnostic_output,
        cmp_out,
        fresh_lean_output,
        challenge_output,
        lean_build_passed,
        contract,
        mode,
        runtime_profile,
        model_lean_sha256,
    } = eval;
    // Kernel verdict signals MUST be parsed exclusively from this run's real `lake comparator`
    // output (`cmp_out`), never from cached `Model.lean` compile logs (`diagnostic_output`).
    let (
        lean_ok,
        solution_okay,
        nanoda_ok,
        lean_kernel_ran,
        nanoda_kernel_ran,
        mut errors,
        cmp_combined,
    ) = parse_live_kernel_verdict(cmp_out, &diagnostic_output, mode);
    let external_kernels = if mode == VerificationMode::Critical {
        vec!["nanoda_bin".to_string()]
    } else {
        Vec::new()
    };

    let fresh_and_cmp = if cmp_combined.is_empty() {
        fresh_lean_output.to_string()
    } else if fresh_lean_output.is_empty() {
        cmp_combined.clone()
    } else {
        format!("{fresh_lean_output}\n{cmp_combined}")
    };
    let printed_axioms = parse_printed_axioms(&fresh_and_cmp);
    let elaborated_type_constants = match parse_gate_type_constants(challenge_output) {
        Ok(map) => map,
        Err(err) => {
            errors.push(err.to_string());
            BTreeMap::new()
        }
    };
    let all_accepted = errors.is_empty();

    let mut theorems = Vec::new();
    let mut proved = BTreeSet::new();
    for thm in &contract.theorems {
        let (printed_name, axioms) = lookup_printed(&printed_axioms, &thm.name);
        let verified = all_accepted;
        if verified {
            proved.insert(thm.name.clone());
        }
        theorems.push(TheoremReport {
            theorem: thm.name.clone(),
            printed_name,
            axioms,
            forbidden_axioms: Vec::new(),
            verified,
        });
    }

    if !all_accepted && errors.is_empty() {
        errors.push("lake comparator rejected candidate solution".to_string());
    }
    let counterexamples = extract_counterexamples(&fresh_and_cmp);

    let report = ComparatorReport {
        enabled: true,
        mode,
        runtime_profile,
        sandbox: "bwrap".to_string(),
        external_kernels,
        exit_code: Some(cmp_out.map_or(diagnostic_output.exit_code, |c| c.exit_code)),
        lean_build_passed,
        lean_kernel_ran,
        lean_kernel_accepted: lean_ok,
        nanoda_kernel_ran,
        nanoda_kernel_accepted: nanoda_ok,
        solution_okay,
        model_lean_sha256,
        errors,
    };

    ComparatorOutcome {
        command_output: diagnostic_output,
        report,
        theorems,
        proved_theorems: proved,
        elaborated_type_constants,
        counterexamples,
        static_diagnostics: Vec::new(),
        model_cache_report: CacheLayerReport::disabled(),
        cache_integrity_error: None,
        submodule_layout: None,
        solution_compile_output: String::new(),
        solution_sources: Vec::new(),
        stage_timings: SixStageTimings::default(),
        incremental_plan: None,
    }
}

pub(super) type KernelVerdictParts = (bool, bool, Option<bool>, bool, bool, Vec<String>, String);

pub(super) fn parse_live_kernel_verdict(
    cmp_out: Option<&CommandOutput>,
    diagnostic_output: &CommandOutput,
    mode: VerificationMode,
) -> KernelVerdictParts {
    let Some(cmp) = cmp_out else {
        let nanoda_ok = (mode == VerificationMode::Critical).then_some(false);
        let diag_combined = diagnostic_output.combined();
        let errors =
            collect_comparator_errors(diagnostic_output, &diag_combined, false, nanoda_ok, false);
        return (false, false, nanoda_ok, false, false, errors, String::new());
    };
    let cmp_combined = cmp.combined();
    let lean_ok = cmp_combined.contains("Lean default kernel accepts the solution");
    let solution_okay = cmp_combined.contains("Your solution is okay!");
    let nanoda_ok = (mode == VerificationMode::Critical)
        .then(|| cmp_combined.contains("nanoda kernel accepts the solution"));
    let lean_kernel_ran = lean_ok
        || cmp_combined.contains("Running Lean default kernel on solution")
        || cmp_combined.contains("Lean default kernel rejected the solution")
        || cmp_combined.contains("Error while interacting with Lean default kernel");
    let nanoda_kernel_ran = mode == VerificationMode::Critical
        && (nanoda_ok == Some(true)
            || cmp_combined.contains("Running nanoda kernel on solution")
            || cmp_combined.contains("nanoda kernel rejected the solution")
            || cmp_combined.contains("Error while interacting with nanoda kernel"));
    let errors = collect_comparator_errors(cmp, &cmp_combined, lean_ok, nanoda_ok, solution_okay);
    (
        lean_ok,
        solution_okay,
        nanoda_ok,
        lean_kernel_ran,
        nanoda_kernel_ran,
        errors,
        cmp_combined,
    )
}

/// Parse `GATE_TYPE_CONSTS <theorem> [c1, c2, ...]` info lines emitted ONLY during controlled
/// `Challenge.lean` elaboration. Rejects duplicate theorem keys fail-closed and ignores any
/// non-Challenge output (since callers pass only the isolated `Challenge.lean` compile log).
pub fn parse_gate_type_constants(
    challenge_output: &str,
) -> Result<BTreeMap<String, BTreeSet<String>>> {
    let mut map = BTreeMap::new();
    for line in challenge_output.lines() {
        let Some(pos) = line.find("GATE_TYPE_CONSTS ") else {
            continue;
        };
        let prefix = &line[..pos];
        if !prefix.trim().is_empty() && !prefix.contains("Challenge.lean:") {
            continue;
        }
        let rest = &line[pos + "GATE_TYPE_CONSTS ".len()..];
        let Some((name_part, bracket_part)) = rest.split_once(" [") else {
            continue;
        };
        let Some(inside) = bracket_part.strip_suffix(']') else {
            continue;
        };
        let theorem = name_part.trim();
        if theorem.is_empty() {
            continue;
        }
        let consts: BTreeSet<String> = inside
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .collect();
        if map.contains_key(theorem) {
            bail!(
                "duplicate `GATE_TYPE_CONSTS` entry for theorem `{theorem}` in Challenge elaboration output"
            );
        }
        map.insert(theorem.to_string(), consts);
    }
    Ok(map)
}

pub(super) fn collect_comparator_errors(
    out: &CommandOutput,
    combined: &str,
    lean_ok: bool,
    nanoda_ok: Option<bool>,
    solution_okay: bool,
) -> Vec<String> {
    let mut errors = Vec::new();
    if out.timed_out {
        errors.push("lake comparator timed out".to_string());
    }
    if out.exit_code != 0 {
        errors.push(format!("lake comparator failed (exit {})", out.exit_code));
    }
    for line in combined.lines() {
        let trimmed = line.trim();
        if is_comparator_error_line(trimmed) {
            errors.push(trimmed.to_string());
        }
    }
    append_kernel_verdict_errors(lean_ok, nanoda_ok, solution_okay, &mut errors);
    errors
}

fn is_comparator_error_line(trimmed: &str) -> bool {
    trimmed.starts_with("error:")
        || trimmed.contains("statement do not match")
        || trimmed.contains("not found in environment")
        || trimmed.contains("unpermitted axiom")
}

fn append_kernel_verdict_errors(
    lean_ok: bool,
    nanoda_ok: Option<bool>,
    solution_okay: bool,
    errors: &mut Vec<String>,
) {
    if !lean_ok {
        errors.push("Lean default kernel did not confirm acceptance of solution".to_string());
    }
    if nanoda_ok == Some(false) {
        errors.push(
            "external kernel `nanoda_bin` did not confirm acceptance of solution".to_string(),
        );
    }
    if !solution_okay {
        errors.push("lake comparator did not emit `Your solution is okay!`".to_string());
    }
}

pub(super) fn lookup_printed(
    printed: &BTreeMap<String, Vec<String>>,
    theorem: &str,
) -> (Option<String>, Vec<String>) {
    if let Some(ax) = printed.get(theorem) {
        return (Some(theorem.to_string()), ax.clone());
    }
    let suffix = format!(".{theorem}");
    for (k, v) in printed {
        if k.ends_with(&suffix) {
            return (Some(k.clone()), v.clone());
        }
    }
    (None, Vec::new())
}
