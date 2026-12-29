use super::*;

/// Cross-check `syn` functions, Charon `.llbc` functions & call graph, contract obligations/waivers,
/// baseline-approved mappings, and Lean-elaborated theorem-type constants.
///
/// Clearly distinguishes:
/// - **contract registration**: function mapped in contract and present in both `syn` and `.llbc`;
/// - **structural grounding**: `baseline_approved` (registered in host-pinned baseline AND directly
///   bound to the target function/impl's Lean-elaborated type constant) or `direct_elaborated_type_reference`
///   / `transitive_llbc_call` evidenced by exact Lean-elaborated constant references in `Challenge`
///   theorem types and Charon `.llbc` call-graph edges (never text tokens, comments, strings, or
///   short method-name fuzzy matches);
/// - **theorem verification**: mapped contract theorems accepted by `lake comparator` (+ `nanoda_bin`).
///
/// Mappings without verified elaborated-constant grounding are NEVER auto-passed and are emitted
/// in `pending_obligations` for independent arbitration.
pub fn evaluate_obligation_coverage(input: &CoverageEvalInput<'_>) -> CoverageReport {
    let now = current_unix_secs();
    let all_names: BTreeSet<String> = input
        .syn_fns
        .keys()
        .chain(input.llbc_fns.keys())
        .cloned()
        .collect();

    let mut summary = CoverageSummary {
        discovered_syn_functions: input.syn_fns.len(),
        discovered_llbc_functions: input.llbc_fns.len(),
        skipped_derived_helper_impls: input.skipped_derived_helper_impls.len(),
        ..CoverageSummary::default()
    };
    let mut records = Vec::new();
    let mut pending = Vec::new();
    let mut errors = Vec::new();

    let mut accum = EvalAccum {
        summary: &mut summary,
        pending: &mut pending,
        errors: &mut errors,
    };

    for name in &all_names {
        let syn_info = input.syn_fns.get(name);
        let in_llbc = input.llbc_fns.contains_key(name);
        let record = classify_function(name, syn_info, in_llbc, input, now, &mut accum);
        records.push(record);
    }

    check_stale_obligations(
        input.contract,
        &all_names,
        &mut summary,
        &mut pending,
        &mut errors,
    );

    CoverageReport {
        enabled: true,
        passed: pending.is_empty() && errors.is_empty(),
        scope_note: "Structural obligation coverage only: verifies contract registration and exact Lean-elaborated theorem-type / Charon LLBC call-graph linkage across free functions, inherent impls, and business trait impls; Lean/nanoda kernels verify declared theorem statements, not unstated business semantics.".to_string(),
        llbc_path: input.llbc_path.map(|p| p.display().to_string()),
        summary,
        functions: records,
        skipped_derived_helper_impls: input.skipped_derived_helper_impls.to_vec(),
        pending_obligations: pending,
        errors,
    }
}

pub(super) struct EvalAccum<'a> {
    pub(super) summary: &'a mut CoverageSummary,
    pub(super) pending: &'a mut Vec<PendingObligation>,
    pub(super) errors: &'a mut Vec<String>,
}

pub(super) struct FnCandidateMeta<'a> {
    pub(super) name: &'a str,
    pub(super) lean_const: Option<String>,
    pub(super) source: &'a str,
    pub(super) file: Option<String>,
    pub(super) line: Option<usize>,
    pub(super) col: Option<usize>,
    pub(super) is_public: Option<bool>,
    pub(super) cfg_attrs: Vec<String>,
}

pub(super) fn classify_function(
    name: &str,
    syn_info: Option<&SynFunctionInfo>,
    in_llbc: bool,
    input: &CoverageEvalInput<'_>,
    now: i64,
    accum: &mut EvalAccum<'_>,
) -> FunctionCoverageRecord {
    let source = match (syn_info.is_some(), in_llbc) {
        (true, true) => "both",
        (true, false) => "syn_only",
        (false, true) => "llbc_only",
        (false, false) => "none",
    };
    let lean_const = input.lean_const_by_function.get(name).cloned();
    let file = syn_info
        .map(|s| s.rel_file.clone())
        .or_else(|| input.llbc_fns.get(name).and_then(|l| l.rel_file.clone()));
    let line = syn_info
        .map(|s| s.line)
        .or_else(|| input.llbc_fns.get(name).and_then(|l| l.line));
    let col = syn_info
        .map(|s| s.col)
        .or_else(|| input.llbc_fns.get(name).and_then(|l| l.col));
    let is_public = syn_info.map(|s| s.is_public);
    let cfg_attrs = syn_info.map(|s| s.cfg_attrs.clone()).unwrap_or_default();

    let meta = FnCandidateMeta {
        name,
        lean_const,
        source,
        file,
        line,
        col,
        is_public,
        cfg_attrs,
    };

    if source == "syn_only" {
        return handle_syn_only(meta, input.contract, now, accum);
    }
    if source == "llbc_only" {
        accum.summary.llbc_only_functions += 1;
    }

    if let Some(waiver) = input.contract.waivers.get(name) {
        return handle_waived_fn(meta, waiver, now, accum);
    }

    if let Some(mapped) = input.contract.obligations.get(name) {
        return handle_mapped_fn(meta, mapped, input, accum);
    }

    let FnCandidateMeta {
        name,
        lean_const,
        source,
        file,
        line,
        col,
        is_public,
        cfg_attrs,
    } = meta;
    accum.summary.unmapped_functions += 1;
    let reason = format!(
        "discovered function `{name}` ({source}) has no theorem obligation mapping or approved waiver"
    );
    accum.errors.push(reason.clone());
    accum.pending.push(PendingObligation {
        function: name.to_string(),
        file: file.clone(),
        line,
        col,
        source: source.to_string(),
        reason,
        cfg_attrs: cfg_attrs.clone(),
        mapped_theorems: Vec::new(),
    });
    FunctionCoverageRecord {
        function: name.to_string(),
        lean_const,
        source: source.to_string(),
        file,
        line,
        col,
        is_public,
        cfg_attrs,
        mapped_theorems: Vec::new(),
        registration_status: "unmapped".to_string(),
        mapping_grounding: "none".to_string(),
        theorem_verification_status: "unverified".to_string(),
    }
}

pub(super) fn handle_mapped_fn(
    meta: FnCandidateMeta<'_>,
    mapped: &[String],
    input: &CoverageEvalInput<'_>,
    accum: &mut EvalAccum<'_>,
) -> FunctionCoverageRecord {
    let FnCandidateMeta {
        name,
        lean_const,
        source,
        file,
        line,
        col,
        is_public,
        cfg_attrs,
    } = meta;
    let summary = &mut *accum.summary;
    let pending = &mut *accum.pending;
    let errors = &mut *accum.errors;
    summary.registered_mapped_functions += 1;
    let all_theorems_ok =
        !mapped.is_empty() && mapped.iter().all(|t| input.proved_theorems.contains(t));
    let grounding = evaluate_mapping_grounding(name, mapped, input);

    if grounding == "ungrounded_pending_arbitration" {
        summary.ungrounded_mappings += 1;
        let reason = if all_theorems_ok {
            format!(
                "mapping for `{name}` -> {mapped:?} has no verified Lean-elaborated theorem-type constant binding to this exact function/impl; requires independent arbitration"
            )
        } else {
            format!(
                "mapping for `{name}` -> {mapped:?} could not establish Lean-elaborated theorem-type or LLBC call-graph grounding (e.g. Model/Challenge failed before elaboration) and mapped theorem(s) failed verification"
            )
        };
        errors.push(reason.clone());
        pending.push(PendingObligation {
            function: name.to_string(),
            file: file.clone(),
            line,
            col,
            source: source.to_string(),
            reason,
            cfg_attrs: cfg_attrs.clone(),
            mapped_theorems: mapped.to_vec(),
        });
        return FunctionCoverageRecord {
            function: name.to_string(),
            lean_const,
            source: source.to_string(),
            file,
            line,
            col,
            is_public,
            cfg_attrs,
            mapped_theorems: mapped.to_vec(),
            registration_status: "mapped_ungrounded".to_string(),
            mapping_grounding: grounding,
            theorem_verification_status: if all_theorems_ok {
                "pending_arbitration"
            } else {
                "failed"
            }
            .to_string(),
        };
    }

    if !all_theorems_ok {
        summary.mapped_theorem_failed_functions += 1;
        pending.push(PendingObligation {
            function: name.to_string(),
            file: file.clone(),
            line,
            col,
            source: source.to_string(),
            reason: "mapped contract theorem(s) failed comparator/kernel verification".to_string(),
            cfg_attrs: cfg_attrs.clone(),
            mapped_theorems: mapped.to_vec(),
        });
        return FunctionCoverageRecord {
            function: name.to_string(),
            lean_const,
            source: source.to_string(),
            file,
            line,
            col,
            is_public,
            cfg_attrs,
            mapped_theorems: mapped.to_vec(),
            registration_status: "mapped".to_string(),
            mapping_grounding: grounding,
            theorem_verification_status: "failed".to_string(),
        };
    }

    summary.contract_covered_theorems_verified_functions += 1;
    FunctionCoverageRecord {
        function: name.to_string(),
        lean_const,
        source: source.to_string(),
        file,
        line,
        col,
        is_public,
        cfg_attrs,
        mapped_theorems: mapped.to_vec(),
        registration_status: "mapped".to_string(),
        mapping_grounding: grounding,
        theorem_verification_status: "contract_theorems_verified".to_string(),
    }
}

fn evaluate_baseline_grounding(
    base_thms: &[String],
    mapped_theorems: &[String],
    func_path: &str,
    input: &CoverageEvalInput<'_>,
) -> String {
    let base_all_direct = !base_thms.is_empty()
        && base_thms
            .iter()
            .all(|thm| theorem_directly_references_fn(thm, func_path, input));
    let cand_all_direct = !mapped_theorems.is_empty()
        && mapped_theorems
            .iter()
            .all(|thm| theorem_directly_references_fn(thm, func_path, input));
    if base_all_direct && cand_all_direct {
        "baseline_approved".to_string()
    } else {
        "ungrounded_pending_arbitration".to_string()
    }
}

fn evaluate_candidate_grounding(
    mapped_theorems: &[String],
    func_path: &str,
    input: &CoverageEvalInput<'_>,
) -> String {
    let mut has_transitive = false;
    for thm_name in mapped_theorems {
        let Some(elaborated_consts) = input.elaborated_type_constants.get(thm_name.as_str()) else {
            continue;
        };
        let referenced_fns = find_elaborated_local_fns(
            elaborated_consts,
            input.llbc_fns,
            input.lean_const_by_function,
        );
        if referenced_fns.contains(func_path) {
            return "direct_elaborated_type_reference".to_string();
        }
        if any_fn_reaches_target(&referenced_fns, func_path, input.llbc_fns) {
            has_transitive = true;
        }
    }
    if has_transitive {
        "transitive_llbc_call".to_string()
    } else {
        "ungrounded_pending_arbitration".to_string()
    }
}

pub(super) fn evaluate_mapping_grounding(
    func_path: &str,
    mapped_theorems: &[String],
    input: &CoverageEvalInput<'_>,
) -> String {
    // Fail-closed: a synthetic trait impl key (lacking a real Rust `syn` match in `all_fns`)
    // MUST NEVER be accepted as baseline_approved, direct, or transitive coverage, even if a
    // contract explicitly maps the synthetic key to a proved theorem.
    if input
        .llbc_fns
        .get(func_path)
        .map(|l| l.synthetic_trait_impl)
        .unwrap_or(false)
    {
        return "ungrounded_pending_arbitration".to_string();
    }

    // Hardened baseline path: for ANY function registered in `baseline.obligations`, EVERY
    // baseline-registered theorem and every mapped theorem MUST directly bind to this target
    // function/impl's real Lean elaborated type constant. Appending extra theorems in the
    // candidate NEVER relaxes a baseline function to fall back to `transitive_llbc_call`.
    if let Some(base_thms) = input
        .baseline_contract
        .and_then(|base| base.obligations.get(func_path))
    {
        return evaluate_baseline_grounding(base_thms, mapped_theorems, func_path, input);
    }

    evaluate_candidate_grounding(mapped_theorems, func_path, input)
}

pub(super) fn theorem_directly_references_fn(
    thm_name: &str,
    func_path: &str,
    input: &CoverageEvalInput<'_>,
) -> bool {
    let Some(elaborated_consts) = input.elaborated_type_constants.get(thm_name) else {
        return false;
    };
    let referenced_fns = find_elaborated_local_fns(
        elaborated_consts,
        input.llbc_fns,
        input.lean_const_by_function,
    );
    referenced_fns.contains(func_path)
}

pub(super) fn find_elaborated_local_fns(
    elaborated_consts: &BTreeSet<String>,
    llbc_fns: &BTreeMap<String, LlbcFunctionInfo>,
    lean_const_by_function: &BTreeMap<String, String>,
) -> BTreeSet<String> {
    let mut matched = BTreeSet::new();
    for fn_path in llbc_fns.keys() {
        let lean_const = if let Some(explicit) = lean_const_by_function.get(fn_path) {
            explicit.clone()
        } else if fn_path.contains(" as ") {
            // Trait impls MUST have an exact aligned Lean constant; never guess by short name.
            continue;
        } else {
            fn_path.replace("::", ".")
        };
        if elaborated_consts.contains(&lean_const) {
            matched.insert(fn_path.clone());
        }
    }
    matched
}

pub(super) fn any_fn_reaches_target(
    starts: &BTreeSet<String>,
    target: &str,
    llbc_fns: &BTreeMap<String, LlbcFunctionInfo>,
) -> bool {
    let mut visited = BTreeSet::new();
    let mut queue: VecDeque<String> = starts.iter().cloned().collect();
    while let Some(curr) = queue.pop_front() {
        if !visited.insert(curr.clone()) {
            continue;
        }
        if curr == target {
            return true;
        }
        if let Some(info) = llbc_fns.get(&curr) {
            for callee in &info.direct_callees {
                if !visited.contains(callee) {
                    queue.push_back(callee.clone());
                }
            }
        }
    }
    false
}

pub(super) fn handle_syn_only(
    meta: FnCandidateMeta<'_>,
    contract: &ResolvedContract,
    now: i64,
    accum: &mut EvalAccum<'_>,
) -> FunctionCoverageRecord {
    let FnCandidateMeta {
        name,
        lean_const,
        file,
        line,
        col,
        is_public,
        cfg_attrs,
        ..
    } = meta;
    let summary = &mut *accum.summary;
    let pending = &mut *accum.pending;
    let errors = &mut *accum.errors;
    if let Some(waiver) = contract.waivers.get(name) {
        if validate_waiver_runtime(waiver, now).is_none() {
            summary.waived_functions += 1;
            return FunctionCoverageRecord {
                function: name.to_string(),
                lean_const,
                source: "syn_only".to_string(),
                file,
                line,
                col,
                is_public,
                cfg_attrs,
                mapped_theorems: Vec::new(),
                registration_status: "waived".to_string(),
                mapping_grounding: "baseline_waiver".to_string(),
                theorem_verification_status: "waived".to_string(),
            };
        }
        summary.invalid_waivers += 1;
    }
    summary.syn_only_unextracted_functions += 1;
    let mapped = contract.obligations.get(name).cloned().unwrap_or_default();
    let reason = format!(
        "function `{name}` exists in Rust source (`syn`) but was NOT extracted into Charon `.llbc` (possible cfg/namespace exclusion); cannot be silently counted as proven"
    );
    errors.push(reason.clone());
    pending.push(PendingObligation {
        function: name.to_string(),
        file: file.clone(),
        line,
        col,
        source: "syn_only".to_string(),
        reason,
        cfg_attrs: cfg_attrs.clone(),
        mapped_theorems: mapped.clone(),
    });
    FunctionCoverageRecord {
        function: name.to_string(),
        lean_const,
        source: "syn_only".to_string(),
        file,
        line,
        col,
        is_public,
        cfg_attrs,
        mapped_theorems: mapped,
        registration_status: "syn_only_unextracted".to_string(),
        mapping_grounding: "none".to_string(),
        theorem_verification_status: "blocked_unextracted".to_string(),
    }
}

pub(super) fn handle_waived_fn(
    meta: FnCandidateMeta<'_>,
    waiver: &crate::contract::FunctionWaiver,
    now: i64,
    accum: &mut EvalAccum<'_>,
) -> FunctionCoverageRecord {
    let FnCandidateMeta {
        name,
        lean_const,
        source,
        file,
        line,
        col,
        is_public,
        cfg_attrs,
    } = meta;
    let summary = &mut *accum.summary;
    let pending = &mut *accum.pending;
    let errors = &mut *accum.errors;
    if let Some(err) = validate_waiver_runtime(waiver, now) {
        summary.invalid_waivers += 1;
        errors.push(err.clone());
        pending.push(PendingObligation {
            function: name.to_string(),
            file: file.clone(),
            line,
            col,
            source: source.to_string(),
            reason: err,
            cfg_attrs: cfg_attrs.clone(),
            mapped_theorems: Vec::new(),
        });
        return FunctionCoverageRecord {
            function: name.to_string(),
            lean_const,
            source: source.to_string(),
            file,
            line,
            col,
            is_public,
            cfg_attrs,
            mapped_theorems: Vec::new(),
            registration_status: "waiver_rejected".to_string(),
            mapping_grounding: "none".to_string(),
            theorem_verification_status: "unverified".to_string(),
        };
    }
    summary.waived_functions += 1;
    FunctionCoverageRecord {
        function: name.to_string(),
        lean_const,
        source: source.to_string(),
        file,
        line,
        col,
        is_public,
        cfg_attrs,
        mapped_theorems: Vec::new(),
        registration_status: "waived".to_string(),
        mapping_grounding: "baseline_waiver".to_string(),
        theorem_verification_status: "waived".to_string(),
    }
}

pub(super) fn check_stale_obligations(
    contract: &ResolvedContract,
    discovered: &BTreeSet<String>,
    summary: &mut CoverageSummary,
    pending: &mut Vec<PendingObligation>,
    errors: &mut Vec<String>,
) {
    for (func, thms) in &contract.obligations {
        if !discovered.contains(func) {
            summary.stale_obligations += 1;
            let reason = format!(
                "contract obligation `{func}` was not found in either Rust `syn` scan or Charon `.llbc`"
            );
            errors.push(reason.clone());
            pending.push(PendingObligation {
                function: func.clone(),
                file: None,
                line: None,
                col: None,
                source: "contract_only".to_string(),
                reason,
                cfg_attrs: Vec::new(),
                mapped_theorems: thms.clone(),
            });
        }
    }
}
