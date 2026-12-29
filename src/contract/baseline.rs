use super::*;

pub(super) fn resolve_manifest_paths(
    base_dir: &Path,
    configured: &Option<PathBuf>,
) -> (PathBuf, String) {
    let rel = configured
        .clone()
        .unwrap_or_else(|| PathBuf::from("Cargo.toml"));
    let abs = if rel.is_absolute() {
        rel.clone()
    } else {
        base_dir.join(&rel)
    };
    let rel_str = rel.to_string_lossy().replace('\\', "/");
    (abs, rel_str)
}

pub(super) fn load_optional_snapshot(
    base_dir: &Path,
    path: Option<&Path>,
) -> Result<Option<ProtectedFileSnapshot>> {
    let Some(p) = path else {
        return Ok(None);
    };
    Ok(Some(load_snapshot(base_dir, p)?))
}

pub(super) fn load_snapshots(
    base_dir: &Path,
    paths: &[PathBuf],
) -> Result<Vec<ProtectedFileSnapshot>> {
    paths.iter().map(|p| load_snapshot(base_dir, p)).collect()
}

pub(super) fn load_snapshot(base_dir: &Path, path: &Path) -> Result<ProtectedFileSnapshot> {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        base_dir.join(path)
    };
    let content = fs::read_to_string(&abs)
        .with_context(|| format!("failed to read protected Lean file {}", abs.display()))?;
    let rel = abs
        .strip_prefix(base_dir)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/");
    Ok(ProtectedFileSnapshot {
        rel_path: rel,
        abs_path: abs,
        sha256: sha256_bytes(content.as_bytes()),
        content,
    })
}

pub(super) fn resolve_contract_specs_with_modules(
    base_dir: &Path,
    lean: &LeanConfig,
    spec_modules: &[crate::callsite::SpecModuleDecl],
) -> Result<Vec<PathBuf>> {
    let has_lean_specs = lean.spec.is_some() || !lean.specs.is_empty();
    if has_lean_specs && !spec_modules.is_empty() {
        bail!(
            "formal contract cannot specify both `[lean].spec`/`[lean].specs` and `[[spec_modules]]`; declare spec files in one place"
        );
    }
    let mut specs = Vec::new();
    if let Some(single) = &lean.spec {
        specs.push(resolve_rel(base_dir, single));
    }
    for path in &lean.specs {
        specs.push(resolve_rel(base_dir, path));
    }
    if !spec_modules.is_empty() {
        for m in spec_modules {
            specs.push(resolve_rel(base_dir, &m.file));
        }
    }
    if specs.is_empty() {
        bail!("formal contract must declare at least one Lean spec file under `[lean].specs` or `[[spec_modules]]`");
    }
    Ok(specs)
}

pub(super) fn resolve_rel(base: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        base.join(path)
    }
}

/// Enforce monotonic anti-downgrade rules comparing candidate contract against a host-pinned
/// trusted baseline contract. Rejects mode downgrade, runtime profile downgrade/tampering,
/// Prelude/helper tampering, scope narrowing, axiom widening, theorem removal/weakening,
/// obligation removal, and PR self-approved new waivers.
pub fn verify_against_baseline(
    baseline: &ResolvedContract,
    candidate_mode: VerificationMode,
    candidate: Option<&ResolvedContract>,
) -> BaselineAudit {
    let effective_profile = candidate
        .map(|c| c.runtime.profile)
        .unwrap_or(RuntimeProfile::MinimalPrelude);
    verify_against_baseline_with_profile(baseline, candidate_mode, effective_profile, candidate)
}

#[derive(Debug, Clone, Default)]
pub struct EffectiveBuildFlags<'a> {
    pub features: &'a [String],
    pub no_default_features: bool,
    pub cfg: &'a [String],
    pub require_lockfile: bool,
}

pub fn verify_against_baseline_with_profile(
    baseline: &ResolvedContract,
    candidate_mode: VerificationMode,
    effective_profile: RuntimeProfile,
    candidate: Option<&ResolvedContract>,
) -> BaselineAudit {
    let empty_build = EffectiveBuildFlags::default();
    let eff = candidate
        .map(|c| EffectiveBuildFlags {
            features: &c.features,
            no_default_features: c.no_default_features,
            cfg: &c.cfg,
            require_lockfile: c.require_lockfile,
        })
        .unwrap_or(empty_build);
    verify_against_baseline_with_build(baseline, candidate_mode, effective_profile, &eff, candidate)
}

pub fn verify_against_baseline_with_build(
    baseline: &ResolvedContract,
    candidate_mode: VerificationMode,
    effective_profile: RuntimeProfile,
    effective_build: &EffectiveBuildFlags<'_>,
    candidate: Option<&ResolvedContract>,
) -> BaselineAudit {
    let mut violations = Vec::new();

    if candidate_mode < baseline.mode {
        violations.push(format!(
            "verification mode downgraded from trusted baseline `{}` to `{}`",
            baseline.mode, candidate_mode
        ));
    }
    if effective_profile < baseline.runtime.profile {
        violations.push(format!(
            "runtime profile downgraded from trusted baseline `{}` to `{}`",
            baseline.runtime.profile, effective_profile
        ));
    }

    let Some(cand) = candidate else {
        violations.push(
            "candidate is missing a strict/critical formal contract required by trusted baseline"
                .to_string(),
        );
        return BaselineAudit {
            baseline_attested: true,
            baseline_contract_sha256: Some(baseline.contract_sha256.clone()),
            candidate_contract_sha256: None,
            passed: false,
            violations,
        };
    };

    if cand.mode < baseline.mode {
        violations.push(format!(
            "candidate formal contract mode `{}` is weaker than trusted baseline `{}`",
            cand.mode, baseline.mode
        ));
    }

    check_runtime_against_baseline(baseline, cand, &mut violations);
    check_axioms_and_scope(baseline, cand, effective_build, &mut violations);
    check_prelude_and_helpers(baseline, cand, &mut violations);
    check_theorems_and_obligations(baseline, cand, &mut violations);
    crate::callsite::check_callsite_policy_against_baseline(
        &baseline.callsite_policy,
        &cand.callsite_policy,
        &baseline.callsites,
        &cand.callsites,
        &baseline.spec_modules,
        &cand.spec_modules,
        &mut violations,
    );
    check_waivers_against_baseline(baseline, cand, &mut violations);

    BaselineAudit {
        baseline_attested: true,
        baseline_contract_sha256: Some(baseline.contract_sha256.clone()),
        candidate_contract_sha256: Some(cand.contract_sha256.clone()),
        passed: violations.is_empty(),
        violations,
    }
}

pub(super) fn check_runtime_against_baseline(
    baseline: &ResolvedContract,
    cand: &ResolvedContract,
    violations: &mut Vec<String>,
) {
    let base_rt = &baseline.runtime;
    let cand_rt = &cand.runtime;
    if cand_rt.profile < base_rt.profile {
        violations.push(format!(
            "candidate contract runtime_profile `{}` downgraded from trusted baseline `{}`",
            cand_rt.profile, base_rt.profile
        ));
    }
    check_pinned_opt(
        "runtime manifest_sha256",
        base_rt.pinned_manifest_sha256.as_deref(),
        cand_rt.pinned_manifest_sha256.as_deref(),
        violations,
    );
    check_pinned_opt(
        "runtime bundle_sha256",
        base_rt.pinned_bundle_sha256.as_deref(),
        cand_rt.pinned_bundle_sha256.as_deref(),
        violations,
    );
    check_pinned_opt(
        "runtime lean_version",
        base_rt.pinned_lean_version.as_deref(),
        cand_rt.pinned_lean_version.as_deref(),
        violations,
    );
    check_pinned_opt(
        "runtime aeneas_version",
        base_rt.pinned_aeneas_version.as_deref(),
        cand_rt.pinned_aeneas_version.as_deref(),
        violations,
    );
    check_pinned_opt(
        "runtime hax_lean_version",
        base_rt.pinned_hax_lean_version.as_deref(),
        cand_rt.pinned_hax_lean_version.as_deref(),
        violations,
    );
    check_pinned_opt(
        "runtime tool_lock sha256",
        base_rt.tool_lock_sha256.as_deref(),
        cand_rt.tool_lock_sha256.as_deref(),
        violations,
    );
    if cand_rt.native_clamp_adapter != base_rt.native_clamp_adapter {
        if base_rt.native_clamp_adapter {
            violations.push(
                "runtime `native_clamp_adapter` disabled relative to trusted baseline".to_string(),
            );
        } else {
            violations.push(
                "runtime `native_clamp_adapter` enabled without approval in trusted baseline"
                    .to_string(),
            );
        }
    }
    check_pinned_opt(
        "runtime native_clamp_adapter_sha256",
        base_rt.native_clamp_adapter_sha256.as_deref(),
        cand_rt.native_clamp_adapter_sha256.as_deref(),
        violations,
    );
    check_monotonic_list(
        "runtime required_modules",
        &base_rt.required_modules,
        &cand_rt.required_modules,
        violations,
    );
    check_monotonic_list(
        "runtime required_packages",
        &base_rt.required_packages,
        &cand_rt.required_packages,
        violations,
    );
    check_monotonic_list(
        "runtime required_symbols",
        &base_rt.required_symbols,
        &cand_rt.required_symbols,
        violations,
    );
}

pub(super) fn check_pinned_opt(
    label: &str,
    base_val: Option<&str>,
    cand_val: Option<&str>,
    violations: &mut Vec<String>,
) {
    if let Some(expected) = base_val {
        if cand_val != Some(expected) {
            violations.push(format!(
                "{label} modified or removed relative to trusted baseline (expected `{expected}`, got `{}`)",
                cand_val.unwrap_or("<none>")
            ));
        }
    }
}

pub(super) fn check_monotonic_list(
    label: &str,
    base_items: &[String],
    cand_items: &[String],
    violations: &mut Vec<String>,
) {
    for item in base_items {
        if !cand_items.contains(item) {
            violations.push(format!(
                "{label} dropped baseline requirement `{item}` in candidate contract"
            ));
        }
    }
}

pub(super) fn extraction_scope_differs(
    baseline: &ResolvedContract,
    cand: &ResolvedContract,
) -> bool {
    cand.manifest_rel != baseline.manifest_rel
        || cand.package != baseline.package
        || cand.include_namespaces != baseline.include_namespaces
        || cand.charon_args != baseline.charon_args
        || cand.aeneas_args != baseline.aeneas_args
        || cand.keep_trait_impls != baseline.keep_trait_impls
        || cand.extract_defs != baseline.extract_defs
}

pub(super) fn check_axioms_and_scope(
    baseline: &ResolvedContract,
    cand: &ResolvedContract,
    effective_build: &EffectiveBuildFlags<'_>,
    violations: &mut Vec<String>,
) {
    for ax in &cand.allowed_axioms {
        if !baseline.allowed_axioms.contains(ax) {
            violations.push(format!(
                "axiom allowlist widened with `{ax}` not permitted in trusted baseline"
            ));
        }
    }
    if extraction_scope_differs(baseline, cand) {
        violations.push(
            "extraction scope (`manifest`, `package`, `include_namespaces`, `charon_args`, `aeneas_args`, `keep_trait_impls`, or `extract_defs`) differs from trusted baseline"
                .to_string(),
        );
    }
    check_build_flags_against_baseline(baseline, cand, effective_build, violations);
    check_coverage_scope(baseline, cand, violations);
}

fn string_sets_match_baseline(base: &[String], cand: &[String], eff: &[String]) -> bool {
    let base_set: BTreeSet<&str> = base.iter().map(String::as_str).collect();
    let cand_set: BTreeSet<&str> = cand.iter().map(String::as_str).collect();
    let eff_set: BTreeSet<&str> = eff.iter().map(String::as_str).collect();
    cand_set == base_set && eff_set == base_set
}

pub(super) fn check_build_flags_against_baseline(
    baseline: &ResolvedContract,
    cand: &ResolvedContract,
    effective_build: &EffectiveBuildFlags<'_>,
    violations: &mut Vec<String>,
) {
    if !string_sets_match_baseline(&baseline.features, &cand.features, effective_build.features) {
        violations.push(format!(
            "extraction `features` modified relative to trusted baseline (expected {:?}, contract {:?}, effective {:?})",
            baseline.features, cand.features, effective_build.features
        ));
    }
    if cand.no_default_features != baseline.no_default_features
        || effective_build.no_default_features != baseline.no_default_features
    {
        violations.push(format!(
            "extraction `no_default_features` modified relative to trusted baseline (expected {}, contract {}, effective {})",
            baseline.no_default_features,
            cand.no_default_features,
            effective_build.no_default_features
        ));
    }
    if !string_sets_match_baseline(&baseline.cfg, &cand.cfg, effective_build.cfg) {
        violations.push(format!(
            "extraction `cfg` flags modified relative to trusted baseline (expected {:?}, contract {:?}, effective {:?})",
            baseline.cfg, cand.cfg, effective_build.cfg
        ));
    }
    if baseline.require_lockfile && (!cand.require_lockfile || !effective_build.require_lockfile) {
        violations.push(
            "extraction `require_lockfile` disabled relative to trusted baseline".to_string(),
        );
    }
}

pub(super) fn check_coverage_scope(
    baseline: &ResolvedContract,
    cand: &ResolvedContract,
    violations: &mut Vec<String>,
) {
    if baseline.coverage.enabled && !cand.coverage.enabled {
        violations.push("obligation coverage disabled relative to trusted baseline".to_string());
    }
    if baseline.coverage.visibility == CoverageVisibility::All
        && cand.coverage.visibility == CoverageVisibility::Public
    {
        violations.push(
            "obligation coverage visibility narrowed from `all` to `public` relative to trusted baseline"
                .to_string(),
        );
    }
    if cand.coverage.include_paths != baseline.coverage.include_paths {
        violations
            .push("coverage `include_paths` modified relative to trusted baseline".to_string());
    }
    for ex in &cand.coverage.exclude_paths {
        if !baseline.coverage.exclude_paths.contains(ex) {
            violations.push(format!(
                "coverage `exclude_paths` added `{ex}` not present in trusted baseline"
            ));
        }
    }
}

pub(super) fn check_prelude_and_helpers(
    baseline: &ResolvedContract,
    cand: &ResolvedContract,
    violations: &mut Vec<String>,
) {
    let base_prelude = baseline.prelude.as_ref().map(|p| p.sha256.as_str());
    let cand_prelude = cand.prelude.as_ref().map(|p| p.sha256.as_str());
    if base_prelude != cand_prelude {
        violations.push(
            "Lean `Prelude` content modified or removed relative to trusted baseline".to_string(),
        );
    }
    if !check_helper_list_against_baseline(baseline, cand, violations) {
        return;
    }
    check_candidate_helper_safety(baseline, cand, violations);
}

fn check_helper_list_against_baseline(
    baseline: &ResolvedContract,
    cand: &ResolvedContract,
    violations: &mut Vec<String>,
) -> bool {
    if cand.helpers.len() < baseline.helpers.len() {
        violations.push(
            "shared Lean specification `helpers` removed relative to trusted baseline".to_string(),
        );
        return false;
    }
    for (idx, base_helper) in baseline.helpers.iter().enumerate() {
        let cand_helper = &cand.helpers[idx];
        if normalize_lean_text(&base_helper.content) != normalize_lean_text(&cand_helper.content) {
            violations.push(format!(
                "shared Lean specification helper `{}` modified relative to trusted baseline",
                base_helper.rel_path
            ));
        }
    }
    true
}

fn check_candidate_helper_safety(
    baseline: &ResolvedContract,
    cand: &ResolvedContract,
    violations: &mut Vec<String>,
) {
    let mut combined_helpers = cand
        .prelude
        .as_ref()
        .map(|p| p.content.clone())
        .unwrap_or_default();
    for h in &cand.helpers {
        if !combined_helpers.is_empty() {
            combined_helpers.push_str("\n\n");
        }
        combined_helpers.push_str(&h.content);
    }
    for diag in detect_user_compat_alias_injection(
        "prelude+helpers",
        &combined_helpers,
        DiagnosticStage::Baseline,
    ) {
        violations.push(format!(
            "candidate prelude/helpers attempt compat alias injection: {}",
            diag.message
        ));
    }
    for extra_helper in &cand.helpers[baseline.helpers.len()..] {
        for diag in detect_forbidden_lean_constructs(
            &extra_helper.rel_path,
            &extra_helper.content,
            DiagnosticStage::Baseline,
        ) {
            violations.push(format!(
                "unreviewed candidate helper introduces forbidden construct: {}",
                diag.message
            ));
        }
    }
}

pub(super) fn check_theorems_and_obligations(
    baseline: &ResolvedContract,
    cand: &ResolvedContract,
    violations: &mut Vec<String>,
) {
    check_baseline_theorems(baseline, cand, violations);
    check_baseline_obligations(baseline, cand, violations);
}

fn check_baseline_theorems(
    baseline: &ResolvedContract,
    cand: &ResolvedContract,
    violations: &mut Vec<String>,
) {
    let cand_theorems: BTreeMap<&str, &TheoremChallenge> =
        cand.theorems.iter().map(|t| (t.name.as_str(), t)).collect();

    for base_thm in &baseline.theorems {
        let Some(cand_thm) = cand_theorems.get(base_thm.name.as_str()) else {
            violations.push(format!(
                "baseline theorem `{}` deleted from candidate contract",
                base_thm.name
            ));
            continue;
        };
        if cand_thm.open_namespaces != base_thm.open_namespaces
            || normalize_lean_text(&cand_thm.statement) != normalize_lean_text(&base_thm.statement)
        {
            violations.push(format!(
                "baseline theorem `{}` statement or open_namespaces modified in candidate contract",
                base_thm.name
            ));
        }
    }
}

fn check_baseline_obligations(
    baseline: &ResolvedContract,
    cand: &ResolvedContract,
    violations: &mut Vec<String>,
) {
    for (func, base_thms) in &baseline.obligations {
        let Some(cand_thms) = cand.obligations.get(func) else {
            violations.push(format!(
                "baseline obligation for function `{func}` removed from candidate contract"
            ));
            continue;
        };
        let cand_set: BTreeSet<&str> = cand_thms.iter().map(String::as_str).collect();
        for thm in base_thms {
            if !cand_set.contains(thm.as_str()) {
                violations.push(format!(
                    "baseline theorem mapping `{func}` -> `{thm}` removed from candidate contract"
                ));
            }
        }
    }
}

pub(super) fn check_waivers_against_baseline(
    baseline: &ResolvedContract,
    cand: &ResolvedContract,
    violations: &mut Vec<String>,
) {
    let now = current_unix_secs();
    for (func, cand_waiver) in &cand.waivers {
        let Some(base_waiver) = baseline.waivers.get(func) else {
            violations.push(format!(
                "new waiver for `{func}` cannot be self-approved in the same PR; waivers must exist in trusted baseline"
            ));
            continue;
        };
        if cand_waiver != base_waiver {
            violations.push(format!(
                "waiver for `{func}` was modified relative to trusted baseline"
            ));
            continue;
        }
        if let Some(err) = validate_waiver_runtime(cand_waiver, now) {
            violations.push(err);
        }
    }
}

pub fn normalize_lean_text(raw: &str) -> String {
    raw.lines()
        .map(str::trim_end)
        .collect::<Vec<_>>()
        .join("\n")
        .trim()
        .to_string()
}

pub(super) fn sha256_bytes(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    format!("{:x}", hasher.finalize())
}
