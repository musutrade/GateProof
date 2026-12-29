use crate::axioms::{
    discover_printed_theorems, extract_counterexamples, verify_axioms, TheoremReport,
};
use crate::cache::{
    precheck_cache_root_no_mkdir_with_forbidden, validate_cache_root_with_forbidden,
    CacheIntegrityError, CacheLayerReport, CacheReport, ExtractCacheKeyInput, ExtractDepKeyEntry,
    VerificationScopeKeyInput, EXTRACT_CACHE_SCHEMA,
};
use crate::callsite::{
    CallsiteEvaluationReport, CallsiteInventory, GroupDiagnosticsReport, LeanSubmoduleLayout,
    VerificationReceipt, TRANSLATION_JSON_SCHEMA_VERSION,
};
use crate::cli::{ToolchainArgs, VerificationMode, VerifyArgs};
use crate::comparator::{
    run_lake_comparator_incremental, ComparatorInput, ComparatorOutcome, ComparatorReport,
    ModelCacheContext,
};
use crate::config::{resolve_verify_config, ResolvedVerifyConfig};
use crate::contract::{
    verify_against_baseline_with_build, BaselineAudit, EffectiveBuildFlags, ResolvedContract,
    STARTER_THEOREM_NAME,
};
use crate::coverage::{
    build_lean_const_map, evaluate_obligation_coverage, parse_charon_llbc_with_workspace_context,
    scan_rust_crate_full_with_cfg, ActiveCfgFilter, CoverageEvalInput, CoverageReport,
    NativeClampAuditReport, PendingObligation,
};
use crate::diagnostics::{
    classify_extract_diagnostics, classify_lean_diagnostics, detect_forbidden_lean_constructs,
    detect_user_compat_alias_injection, DiagnosticStage, RootCauseCategory, SourceSpan,
    StageBreakdown, StageOutcome, StructuredDiagnostic,
};
use crate::extract::{
    prepare_isolated_crate_for_config, run_extraction_and_lean_with_cache,
    run_hax_extraction_with_cache, ExtractCacheContext, ExtractedLeanDecl, ExtractionResult,
};
use crate::process::{canonical_retained_cargo_env, tail_chars};
use crate::runtime::{
    sha256_bytes, RuntimeBundleInspection, RuntimeProbeReport, RuntimeProfile,
    NATIVE_CLAMP_ADAPTER_LEAN,
};
use crate::toolchain::{
    discover_toolchain, run_doctor_with_inspection, DoctorReport, ResolvedToolchain,
};
use crate::workspace::{safe_manifest_sha256, IsolatedWorkspace, WorkspacePrepError};
use anyhow::{Context, Result};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

const DIAGNOSTICS_TAIL_BYTES: usize = 4000;

#[derive(Debug, Clone, Serialize)]
pub struct VerifyReport {
    pub schema: String,
    pub mode: VerificationMode,
    pub runtime_profile: RuntimeProfile,
    pub diagnostic_only: bool,
    pub passed: bool,
    pub elapsed_ms: u64,
    pub crate_name: String,
    pub allowed_kernel_axioms: Vec<String>,
    pub inputs: InputDigests,
    pub cache: CacheReport,
    pub summary: VerifySummary,
    pub stages: StageBreakdown,
    pub theorems: Vec<TheoremReport>,
    pub counterexamples: Vec<String>,
    pub errors: Vec<String>,
    pub structured_diagnostics: Vec<StructuredDiagnostic>,
    pub extract_exit_code: Option<i32>,
    pub lean_exit_code: Option<i32>,
    pub diagnostics: String,
    pub doctor: DoctorReport,
    pub runtime: RuntimeProbeReport,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub baseline_audit: Option<BaselineAudit>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub comparator: Option<ComparatorReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub coverage: Option<CoverageReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub native_clamp_audit: Option<NativeClampAuditReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub callsite_inventory: Option<CallsiteInventory>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub callsite_evaluation: Option<CallsiteEvaluationReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub group_diagnostics: Option<GroupDiagnosticsReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub submodule_layout: Option<LeanSubmoduleLayout>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub receipt: Option<VerificationReceipt>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub incremental: Option<crate::incremental::IncrementalReport>,
    #[serde(default)]
    pub pending_obligations: Vec<PendingObligation>,
}

#[derive(Debug, Clone, Serialize)]
pub struct InputDigests {
    pub manifest_sha256: String,
    pub prelude_source: String,
    pub prelude_sha256: Option<String>,
    #[serde(default)]
    pub helpers_sha256: BTreeMap<String, String>,
    pub specs_sha256: BTreeMap<String, String>,
    #[serde(default)]
    pub rust_sources_sha256: BTreeMap<String, String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rust_sources_closure_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cargo_lock_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub workspace_members_closure: Vec<String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub resolved_features: BTreeMap<String, Vec<String>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub active_cfg: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub extracted_lean_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub model_lean_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contract_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub baseline_contract_sha256: Option<String>,
    pub runtime_profile: RuntimeProfile,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub runtime_manifest_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub runtime_bundle_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tool_lock_sha256: Option<String>,
    pub toolchain_digest_sha256: String,
    #[serde(default)]
    pub native_clamp_adapter_enabled: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub native_clamp_adapter_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub native_clamp_adapter_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub translation_json_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub translation_json_schema_version: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub aeneas_version: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub branch_path_signature_version: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub callsite_inventory_sha256: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct VerifySummary {
    pub required_theorems: usize,
    pub verified_theorems: usize,
    pub diagnostic_passed_theorems: usize,
    pub counterexample_count: usize,
    pub error_count: usize,
    pub pending_obligation_count: usize,
    pub mapped_unproved_functions: usize,
    pub unmapped_functions: usize,
    pub ungrounded_mappings: usize,
    pub unextracted_functions: usize,
}

struct VerifyContext<'a> {
    cfg: &'a ResolvedVerifyConfig,
    toolchain: &'a ResolvedToolchain,
    doctor: DoctorReport,
    runtime_inspection: RuntimeBundleInspection,
    baseline_audit: Option<BaselineAudit>,
    inputs: InputDigests,
    raw_cache_dir: Option<PathBuf>,
    cache_root: Option<PathBuf>,
    cache_report: CacheReport,
    started: Instant,
}

struct LoadedVerifyInputs {
    prelude_text: String,
    helper_texts: Vec<String>,
    spec_texts: Vec<String>,
    inputs: InputDigests,
}

fn load_verify_inputs(
    cfg: &ResolvedVerifyConfig,
    doctor: &DoctorReport,
    runtime: &RuntimeProbeReport,
) -> Result<LoadedVerifyInputs> {
    let (prelude_text, prelude_source, prelude_sha) = load_prelude(cfg)?;
    let (helper_texts, helpers_sha) = load_text_files(&cfg.helpers, &cfg.base_dir, "helper")?;
    let (spec_texts, specs_sha) = load_text_files(&cfg.specs, &cfg.base_dir, "spec")?;
    let inputs = build_initial_inputs(
        cfg,
        doctor,
        runtime,
        prelude_source,
        prelude_sha,
        helpers_sha,
        specs_sha,
    );
    Ok(LoadedVerifyInputs {
        prelude_text,
        helper_texts,
        spec_texts,
        inputs,
    })
}

fn dispatch_verify_mode(
    ctx: VerifyContext<'_>,
    loaded: &LoadedVerifyInputs,
) -> Result<VerifyReport> {
    if ctx.cfg.mode.is_strict_or_higher() {
        let contract = ctx
            .cfg
            .contract
            .as_ref()
            .context("strict/critical mode requires a resolved formal contract")?;
        return run_strict_or_critical(ctx, contract, &loaded.prelude_text, &loaded.spec_texts);
    }
    run_lightweight(
        ctx,
        &loaded.prelude_text,
        &loaded.helper_texts,
        &loaded.spec_texts,
    )
}

pub fn run_verify(args: &VerifyArgs, toolchain_args: &ToolchainArgs) -> Result<VerifyReport> {
    let started = Instant::now();
    let cwd = env::current_dir().context("resolve current directory")?;
    let cfg = resolve_verify_config(args, &cwd)?;
    let effective_doctor_mode = cfg
        .baseline_contract
        .as_ref()
        .map(|b| b.mode.max(cfg.mode))
        .unwrap_or(cfg.mode);
    let toolchain = discover_toolchain(toolchain_args);
    let (doctor, runtime_inspection) =
        run_doctor_with_inspection(&toolchain, effective_doctor_mode, &cfg.runtime);
    let initial_cache_report = toolchain
        .cache_dir
        .as_deref()
        .map(CacheReport::enabled)
        .unwrap_or_else(CacheReport::disabled);
    let baseline_audit = evaluate_baseline_policy(&cfg);

    let state = match check_early_policy_failures(EarlyPolicyState {
        cfg: &cfg,
        doctor,
        runtime_inspection,
        baseline_audit,
        cache_report: initial_cache_report,
        started,
    }) {
        Ok(state) => state,
        Err(report) => return Ok(*report),
    };

    let mut loaded = load_verify_inputs(&cfg, &state.doctor, &state.runtime_inspection.report)?;
    if !state.doctor.healthy {
        if loaded.inputs.manifest_sha256.is_empty() {
            loaded.inputs.manifest_sha256 = safe_manifest_sha256(&cfg.manifest).unwrap_or_default();
        }
        return Ok(failed_preflight_report(
            &cfg,
            loaded.inputs,
            state.cache_report,
            state.doctor,
            state.runtime_inspection.report,
            state.baseline_audit,
            started,
        ));
    }

    let ctx = VerifyContext {
        cfg: &cfg,
        toolchain: &toolchain,
        doctor: state.doctor,
        runtime_inspection: state.runtime_inspection,
        baseline_audit: state.baseline_audit,
        inputs: loaded.inputs.clone(),
        raw_cache_dir: None,
        cache_root: None,
        cache_report: state.cache_report,
        started,
    };
    let ctx = match precheck_initial_cache_for_ctx(ctx) {
        Ok(ctx) => ctx,
        Err(report) => return Ok(*report),
    };

    dispatch_verify_mode(ctx, &loaded)
}

struct EarlyPolicyState<'a> {
    cfg: &'a ResolvedVerifyConfig,
    doctor: DoctorReport,
    runtime_inspection: RuntimeBundleInspection,
    baseline_audit: Option<BaselineAudit>,
    cache_report: CacheReport,
    started: Instant,
}

fn check_early_policy_failures(
    state: EarlyPolicyState<'_>,
) -> std::result::Result<EarlyPolicyState<'_>, Box<VerifyReport>> {
    if let Some(ref audit) = state.baseline_audit {
        if !audit.passed {
            let inputs =
                safe_input_digests(state.cfg, &state.doctor, &state.runtime_inspection.report);
            return Err(Box::new(build_baseline_failure_report(
                state.cfg,
                inputs,
                state.cache_report,
                state.doctor,
                state.runtime_inspection.report,
                audit.clone(),
                state.started,
            )));
        }
    }

    if let Some(ref cfg_err) = state.cfg.candidate_config_error {
        let inputs = safe_input_digests(state.cfg, &state.doctor, &state.runtime_inspection.report);
        let diag = simple_diag(
            DiagnosticStage::Baseline,
            RootCauseCategory::BaselineViolation,
            cfg_err.clone(),
        );
        return Err(Box::new(build_early_failure(EarlyFailureInput {
            cfg: state.cfg,
            crate_name: state.cfg.package.as_deref().unwrap_or("unknown"),
            inputs,
            cache: state.cache_report,
            doctor: state.doctor,
            runtime: state.runtime_inspection.report,
            baseline_audit: state.baseline_audit,
            required_count: 0,
            errors: vec![cfg_err.clone()],
            structured: vec![diag],
            diagnostics: cfg_err.clone(),
            started: state.started,
        })));
    }

    Ok(state)
}

fn precheck_initial_cache_for_ctx(
    mut ctx: VerifyContext<'_>,
) -> std::result::Result<VerifyContext<'_>, Box<VerifyReport>> {
    // Pre-check cache root path integrity & protected runtime bundle overlap with ZERO mkdir
    // (applies under BOTH `aeneas_core` and `minimal_prelude` whenever any runtime bundle path is
    // configured via CLI `--runtime-bundle` or contract config). Actual `mkdir` is deferred until
    // after workspace closure resolution so workspace/target/member overlaps also fail before mkdir.
    let protected_runtime_roots =
        collect_protected_runtime_roots(ctx.cfg, ctx.toolchain, &ctx.runtime_inspection);
    let rt_forbidden: Vec<(&str, &Path)> = protected_runtime_roots
        .iter()
        .map(|p| ("configured runtime bundle", p.as_path()))
        .collect();
    let (raw_cache_dir, mut cache_report) = match &ctx.toolchain.cache_dir {
        Some(raw_dir) => {
            if let Err(cache_err) = precheck_cache_root_no_mkdir_with_forbidden(
                raw_dir,
                ctx.runtime_inspection.bundle_root.as_deref(),
                &rt_forbidden,
            ) {
                let mut bad_cache = CacheReport::enabled(raw_dir);
                bad_cache.extract = CacheLayerReport::corrupted(None, cache_err.to_string());
                let msg = cache_err.to_string();
                let diag = simple_diag(
                    DiagnosticStage::Preflight,
                    RootCauseCategory::CacheIntegrityError,
                    msg.clone(),
                );
                return Err(Box::new(build_early_failure(EarlyFailureInput {
                    cfg: ctx.cfg,
                    crate_name: ctx.cfg.package.as_deref().unwrap_or("unknown"),
                    inputs: ctx.inputs,
                    cache: bad_cache,
                    doctor: ctx.doctor,
                    runtime: ctx.runtime_inspection.report,
                    baseline_audit: ctx.baseline_audit,
                    required_count: ctx.cfg.required_theorems.len(),
                    errors: vec![msg.clone()],
                    structured: vec![diag],
                    diagnostics: msg,
                    started: ctx.started,
                })));
            }
            (Some(raw_dir.clone()), CacheReport::enabled(raw_dir))
        }
        None => (None, CacheReport::disabled()),
    };
    if ctx.cfg.mode == VerificationMode::Lightweight && cache_report.enabled {
        cache_report.model = CacheLayerReport::not_applicable(
            "lightweight mode compiles combined Verify.lean without Model.olean",
        );
    }
    ctx.raw_cache_dir = raw_cache_dir;
    ctx.cache_report = cache_report;
    Ok(ctx)
}

fn build_initial_inputs(
    cfg: &ResolvedVerifyConfig,
    doctor: &DoctorReport,
    runtime: &RuntimeProbeReport,
    prelude_source: String,
    prelude_sha: String,
    helpers_sha: BTreeMap<String, String>,
    specs_sha: BTreeMap<String, String>,
) -> InputDigests {
    InputDigests {
        manifest_sha256: String::new(),
        prelude_source,
        prelude_sha256: Some(prelude_sha),
        helpers_sha256: helpers_sha,
        specs_sha256: specs_sha,
        rust_sources_sha256: BTreeMap::new(),
        rust_sources_closure_sha256: None,
        cargo_lock_sha256: None,
        workspace_members_closure: Vec::new(),
        resolved_features: BTreeMap::new(),
        active_cfg: Vec::new(),
        extracted_lean_sha256: None,
        model_lean_sha256: None,
        contract_sha256: cfg.contract.as_ref().map(|c| c.contract_sha256.clone()),
        baseline_contract_sha256: cfg
            .baseline_contract
            .as_ref()
            .map(|b| b.contract_sha256.clone()),
        runtime_profile: cfg.runtime.profile,
        runtime_manifest_sha256: runtime.manifest_sha256.clone(),
        runtime_bundle_sha256: runtime.bundle_sha256.clone(),
        tool_lock_sha256: cfg
            .runtime
            .tool_lock_sha256
            .clone()
            .or_else(|| doctor.tool_lock_sha256.clone()),
        toolchain_digest_sha256: doctor.toolchain_digest_sha256.clone(),
        native_clamp_adapter_enabled: runtime.native_clamp_adapter_enabled,
        native_clamp_adapter_id: runtime.native_clamp_adapter_id.clone(),
        native_clamp_adapter_sha256: runtime.native_clamp_adapter_sha256.clone(),
        translation_json_sha256: None,
        translation_json_schema_version: None,
        aeneas_version: None,
        branch_path_signature_version: None,
        callsite_inventory_sha256: None,
    }
}

fn evaluate_baseline_policy(cfg: &ResolvedVerifyConfig) -> Option<BaselineAudit> {
    if let Some(ref baseline) = cfg.baseline_contract {
        let eff_build = EffectiveBuildFlags {
            features: &cfg.features,
            no_default_features: cfg.no_default_features,
            cfg: &cfg.cfg,
            require_lockfile: cfg.require_lockfile,
        };
        let mut audit = verify_against_baseline_with_build(
            baseline,
            cfg.mode,
            cfg.runtime.profile,
            &eff_build,
            cfg.contract.as_ref(),
        );
        if let Some(ref cfg_err) = cfg.candidate_config_error {
            audit.passed = false;
            audit.violations.push(cfg_err.clone());
        }
        return Some(audit);
    }
    if cfg.require_baseline {
        return Some(BaselineAudit {
            baseline_attested: false,
            baseline_contract_sha256: None,
            candidate_contract_sha256: cfg.contract.as_ref().map(|c| c.contract_sha256.clone()),
            passed: false,
            violations: vec![
                "`--require-baseline` was set but `--baseline-contract` was not provided"
                    .to_string(),
            ],
        });
    }
    if cfg.mode.is_strict_or_higher() {
        return Some(BaselineAudit {
            baseline_attested: false,
            baseline_contract_sha256: None,
            candidate_contract_sha256: cfg.contract.as_ref().map(|c| c.contract_sha256.clone()),
            passed: true,
            violations: Vec::new(),
        });
    }
    None
}

fn run_strict_or_critical(
    ctx: VerifyContext<'_>,
    contract: &ResolvedContract,
    prelude_text: &str,
    spec_texts: &[String],
) -> Result<VerifyReport> {
    let (mut ctx, isolated) = match prepare_strict_workspace_and_cache(ctx, contract, spec_texts) {
        Ok(ready) => ready,
        Err(report) => return Ok(*report),
    };
    let crate_name = isolated.crate_name.clone();
    let crate_ns = isolated.crate_ident.clone();

    let extract_key = compute_extract_key_if_cached(&ctx, &isolated)?;
    let extract_cache_ctx = build_extract_cache_context(&ctx.cache_root, &extract_key);
    let extract_started_sys = std::time::SystemTime::now();
    let extract_started = Instant::now();
    let extracted =
        run_hax_extraction_with_cache(&isolated, ctx.cfg, ctx.toolchain, extract_cache_ctx)?;
    let extract_elapsed_ms = extract_started.elapsed().as_millis() as u64;
    ctx.cache_report.extract = extracted.cache_report;
    attach_rust_sources_digest(&mut ctx.inputs, extracted.rust_sources_sha256);
    let extract_code = Some(extracted.extract_output.exit_code);

    if let Some(cache_err) = extracted.cache_integrity_error {
        return Ok(build_extract_cache_failure_report(
            ctx,
            &crate_name,
            cache_err,
            contract.theorems.len(),
            contract.coverage.enabled,
        ));
    }

    let Some(extracted_body) = extracted.extracted_lean else {
        finalize_verification_scope_key(&mut ctx);
        return Ok(build_strict_extract_or_assemble_failure(
            ctx,
            StrictExtractFailure {
                contract,
                crate_name: &crate_name,
                crate_dir: &isolated.crate_dir,
                extract_code,
                extract_output: extracted.extract_output,
                assembly_error: extracted.assembly_error,
                external_diags: extracted.external_def_diagnostics,
                native_clamp_audit: extracted.native_clamp_audit,
            },
        ));
    };

    ctx.inputs.extracted_lean_sha256 = Some(sha256_bytes(extracted_body.as_bytes()));
    let compat_adapter_lean =
        select_compat_adapter_lean(&ctx, extracted.native_clamp_audit.as_ref());

    // Always regenerate the full candidate callsite inventory BEFORE submodule compilation
    // so bidirectional reverse-closure planning runs over the actual candidate graph.
    let pre_callsite = build_callsite_inventory_phase(
        &isolated.crate_dir,
        &crate_ns,
        &isolated.crate_rel_dir,
        contract,
        extracted.translation_json.as_ref(),
        &extracted.extracted_decls,
    );
    attach_translation_digests(
        &mut ctx.inputs,
        extracted.translation_json.as_ref(),
        pre_callsite.inventory.as_ref(),
    );

    let prepared_inc = prepare_incremental_run(&PrepareIncrementalInput {
        cfg: ctx.cfg,
        contract,
        crate_name: &crate_name,
        crate_ns: &crate_ns,
        inputs: &ctx.inputs,
        cache_root: ctx.cache_root.as_deref(),
        extract_cache_key: extract_key.as_deref(),
        prelude_text,
        extracted_body: &extracted_body,
        external_imports: &extracted.external_imports,
        compat_adapter_lean,
        spec_texts,
        inventory: pre_callsite.inventory.as_ref(),
        llbc_path: pre_callsite.llbc_path.clone(),
    });
    let inc_cmp_ctx = prepared_inc.as_comparator_context();
    let model_cache = build_model_cache_context(&ctx, &extract_key);

    let cmp = run_lake_comparator_incremental(
        &ComparatorInput {
            workspace_dir: isolated._temp.path(),
            crate_ns: &crate_ns,
            prelude_text,
            extracted_body: &extracted_body,
            external_imports: &extracted.external_imports,
            spec_texts,
            contract,
            mode: ctx.cfg.mode,
            runtime_profile: ctx.cfg.runtime.profile,
            runtime_inspection: Some(&ctx.runtime_inspection),
            compat_adapter_lean,
            toolchain: ctx.toolchain,
            model_cache,
        },
        Some(&inc_cmp_ctx),
    )?;
    ctx.cache_report.model = cmp.model_cache_report.clone();
    finalize_verification_scope_key(&mut ctx);
    ctx.inputs.model_lean_sha256 = Some(cmp.report.model_lean_sha256.clone());

    let cfg_filter = ActiveCfgFilter::from_resolved(
        &isolated.target_resolved_features,
        &isolated.validated_cfgs,
    );
    let coverage = if cmp.cache_integrity_error.is_some() {
        None
    } else {
        run_coverage_phase(&CoveragePhaseInput {
            isolated_crate_dir: &isolated.crate_dir,
            crate_ns: &crate_ns,
            crate_rel_dir: &isolated.crate_rel_dir,
            cfg_filter: &cfg_filter,
            contract,
            baseline_contract: ctx.cfg.baseline_contract.as_ref(),
            extracted_decls: &extracted.extracted_decls,
            proved_theorems: &cmp.proved_theorems,
            elaborated_type_constants: &cmp.elaborated_type_constants,
        })
    };
    let callsite_out = if cmp.cache_integrity_error.is_some() {
        None
    } else {
        Some(evaluate_callsite_phase(
            pre_callsite,
            contract,
            &cmp.proved_theorems,
            ctx.cfg.runtime.profile,
        ))
    };

    Ok(assemble_strict_report(
        ctx,
        contract,
        StrictReportInputs {
            crate_name,
            extract_code,
            cmp,
            coverage,
            callsite_out,
            native_clamp_audit: extracted.native_clamp_audit,
            prepared_inc: Some(prepared_inc),
            extract_started_sys,
            extract_elapsed_ms,
        },
    ))
}

fn prepare_strict_workspace_and_cache<'a>(
    mut ctx: VerifyContext<'a>,
    contract: &ResolvedContract,
    spec_texts: &[String],
) -> std::result::Result<(VerifyContext<'a>, IsolatedWorkspace), Box<VerifyReport>> {
    let isolated = match prepare_isolated_crate_for_config(ctx.cfg, ctx.toolchain) {
        Ok(iso) => iso,
        Err(ws_err) => {
            return Err(Box::new(build_workspace_prep_failure_report(
                ctx,
                ws_err,
                contract.theorems.len(),
                contract.coverage.enabled,
            )));
        }
    };
    attach_workspace_inputs(&mut ctx.inputs, &isolated);
    let crate_name = isolated.crate_name.clone();

    if let Err(cache_err) = finalize_cache_root_after_workspace(&mut ctx, &isolated) {
        return Err(Box::new(build_extract_cache_failure_report(
            ctx,
            &crate_name,
            cache_err,
            contract.theorems.len(),
            contract.coverage.enabled,
        )));
    }

    if let Some(starter_err) = check_starter_forbidden(spec_texts) {
        let diag = simple_diag(
            DiagnosticStage::Baseline,
            RootCauseCategory::ForbiddenConstruct,
            starter_err.clone(),
        );
        return Err(Box::new(build_early_failure(EarlyFailureInput {
            cfg: ctx.cfg,
            crate_name: &crate_name,
            inputs: ctx.inputs,
            cache: ctx.cache_report,
            doctor: ctx.doctor,
            runtime: ctx.runtime_inspection.report,
            baseline_audit: ctx.baseline_audit,
            required_count: contract.theorems.len(),
            errors: vec![starter_err.clone()],
            structured: vec![diag],
            diagnostics: starter_err,
            started: ctx.started,
        })));
    }

    Ok((ctx, isolated))
}

fn build_extract_cache_context<'a>(
    cache_root: &'a Option<PathBuf>,
    extract_key: &'a Option<String>,
) -> Option<ExtractCacheContext<'a>> {
    match (cache_root, extract_key) {
        (Some(root), Some(key)) => Some(ExtractCacheContext {
            cache_root: root,
            cache_key: key,
        }),
        _ => None,
    }
}

fn select_compat_adapter_lean(
    ctx: &VerifyContext<'_>,
    native_clamp_audit: Option<&NativeClampAuditReport>,
) -> Option<&'static str> {
    (ctx.cfg.runtime.native_clamp_adapter
        && ctx.runtime_inspection.report.native_clamp_adapter_enabled
        && native_clamp_audit.is_some_and(|a| a.llbc_verified))
    .then_some(NATIVE_CLAMP_ADAPTER_LEAN)
}

fn build_model_cache_context<'a>(
    ctx: &'a VerifyContext<'_>,
    extract_key: &'a Option<String>,
) -> Option<ModelCacheContext<'a>> {
    match (&ctx.cache_root, extract_key) {
        (Some(root), Some(key)) => Some(ModelCacheContext {
            cache_root: root,
            extract_cache_key: key,
            prelude_source: &ctx.inputs.prelude_source,
            prelude_sha256: ctx.inputs.prelude_sha256.as_deref(),
            helpers_sha256: &ctx.inputs.helpers_sha256,
            tool_lock_sha256: ctx.inputs.tool_lock_sha256.as_deref(),
            toolchain_digest_sha256: &ctx.inputs.toolchain_digest_sha256,
            runtime_manifest_sha256: ctx.inputs.runtime_manifest_sha256.as_deref(),
            runtime_bundle_sha256: ctx.inputs.runtime_bundle_sha256.as_deref(),
            native_clamp_adapter_enabled: ctx.inputs.native_clamp_adapter_enabled,
            native_clamp_adapter_sha256: ctx.inputs.native_clamp_adapter_sha256.as_deref(),
        }),
        _ => None,
    }
}

mod strict;
use strict::*;
mod callsite_phase;
use callsite_phase::*;
mod lightweight;
use lightweight::*;
mod helpers;
use helpers::*;

#[cfg(test)]
mod tests;
