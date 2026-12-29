use crate::cache::{
    build_extract_crate_slots, lookup_extract_cache, store_extract_cache, CacheIntegrityError,
    CacheLayerReport, CacheStoreOutcome, ExtractCacheLookup,
};
use crate::callsite::{find_translation_json, load_and_validate_translation_json, TranslationJson};
use crate::config::ResolvedVerifyConfig;
use crate::coverage::{
    derive_site_matches_doc, scan_crate_derive_sites_with_cfg,
    verify_llbc_native_clamp_calls_for_crates, ActiveCfgFilter, DeriveSite, NativeClampAuditReport,
};
use crate::diagnostics::{
    detect_external_template_axioms, DiagnosticStage, RootCauseCategory, StructuredDiagnostic,
};
use crate::process::{
    build_isolated_cargo_env, run_with_clean_env_timeout, run_with_timeout, CommandOutput,
};
use crate::runtime::{
    lean_sysroot_from_bin, run_in_readonly_runtime_sandbox, sha256_bytes, RuntimeBundleInspection,
    RuntimeProfile, SandboxSpec, NATIVE_CLAMP_ADAPTER_LEAN,
};
use crate::toolchain::ResolvedToolchain;
use crate::workspace::{
    prepare_isolated_workspace, IsolatedWorkspace, WorkspaceBuildOptions, WorkspacePackageCopy,
    WorkspacePrepError,
};
use anyhow::{bail, Context, Result};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

pub const DEFAULT_PRELUDE: &str = "\
import Std
abbrev Std.U8 := UInt8
abbrev Std.U16 := UInt16
abbrev Std.U32 := UInt32
abbrev Std.U64 := UInt64
abbrev Std.Usize := USize
abbrev Std.I8 := Int8
abbrev Std.I16 := Int16
abbrev Std.I32 := Int32
abbrev Std.I64 := Int64
abbrev Std.Isize := ISize
abbrev RustM := Except Unit
def ok {α : Type} (x : α) : RustM α := .ok x
";

pub type IsolatedCrate = IsolatedWorkspace;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedLeanDecl {
    pub lean_fqn: String,
    pub module_name: String,
    pub rust_doc_path: Option<String>,
    pub source_file: Option<String>,
    pub source_line: Option<usize>,
    pub source_col: Option<usize>,
}

#[derive(Debug, Clone)]
pub struct AssembledExtraction {
    pub modules: Vec<String>,
    pub external_imports: Vec<String>,
    pub body: String,
    pub declarations: Vec<ExtractedLeanDecl>,
}

#[derive(Debug, Clone, Copy)]
pub struct ExtractCacheContext<'a> {
    pub cache_root: &'a Path,
    pub cache_key: &'a str,
}

#[derive(Debug)]
pub struct HaxExtractOnly {
    pub extract_output: CommandOutput,
    pub crate_namespace: String,
    pub extracted_lean: Option<String>,
    pub external_imports: Vec<String>,
    pub extracted_decls: Vec<ExtractedLeanDecl>,
    pub assembly_error: Option<String>,
    pub external_def_diagnostics: Vec<StructuredDiagnostic>,
    pub rust_sources_sha256: BTreeMap<String, String>,
    pub native_clamp_audit: Option<NativeClampAuditReport>,
    pub translation_json: Option<TranslationJson>,
    pub cache_report: CacheLayerReport,
    pub cache_integrity_error: Option<CacheIntegrityError>,
}

#[derive(Debug)]
pub struct ExtractionResult {
    pub extract_output: CommandOutput,
    pub lean_output: Option<CommandOutput>,
    pub crate_namespace: String,
    pub extracted_lean: Option<String>,
    pub external_imports: Vec<String>,
    pub extracted_decls: Vec<ExtractedLeanDecl>,
    pub model_lean: Option<String>,
    pub assembly_error: Option<String>,
    pub external_def_diagnostics: Vec<StructuredDiagnostic>,
    pub rust_sources_sha256: BTreeMap<String, String>,
    pub native_clamp_audit: Option<NativeClampAuditReport>,
    pub translation_json: Option<TranslationJson>,
    pub cache_report: CacheLayerReport,
    pub cache_integrity_error: Option<CacheIntegrityError>,
}

pub fn prepare_isolated_crate_for_config(
    cfg: &ResolvedVerifyConfig,
    toolchain: &ResolvedToolchain,
) -> std::result::Result<IsolatedWorkspace, WorkspacePrepError> {
    let cargo = toolchain.cargo.as_deref().ok_or_else(|| {
        let msg = "`cargo` executable not found".to_string();
        WorkspacePrepError::resolution(None, msg.clone(), msg)
    })?;
    let opts = WorkspaceBuildOptions {
        package: cfg.package.as_deref(),
        features: &cfg.features,
        no_default_features: cfg.no_default_features,
        cfg: &cfg.cfg,
        require_lockfile: cfg.require_lockfile,
    };
    prepare_isolated_workspace(&cfg.manifest, &opts, cargo, &toolchain.cargo_env)
}

pub fn run_hax_extraction(
    isolated: &IsolatedWorkspace,
    cfg: &ResolvedVerifyConfig,
    toolchain: &ResolvedToolchain,
) -> Result<HaxExtractOnly> {
    run_hax_extraction_with_cache(isolated, cfg, toolchain, None)
}

pub fn run_hax_extraction_with_cache(
    isolated: &IsolatedWorkspace,
    cfg: &ResolvedVerifyConfig,
    toolchain: &ResolvedToolchain,
    cache_ctx: Option<ExtractCacheContext<'_>>,
) -> Result<HaxExtractOnly> {
    let cargo = toolchain
        .cargo
        .as_deref()
        .context("`cargo` executable not found")?;

    let crate_ns = isolated.crate_ident.clone();
    let rust_sources_sha256 = isolated.rust_sources_sha256.clone();
    let (extract_output, cache_report) =
        match obtain_raw_extraction_outputs(isolated, cfg, toolchain, cargo, cache_ctx)? {
            RawExtractionOutcome::Ready(out, rep) => (out, rep),
            RawExtractionOutcome::ExtractFailed(out, rep) => {
                return Ok(empty_extract_result(
                    out,
                    crate_ns,
                    rust_sources_sha256,
                    None,
                    Vec::new(),
                    rep,
                    None,
                ));
            }
            RawExtractionOutcome::CacheCorrupted(err, rep) => {
                return Ok(cache_corrupted_extract_result(
                    err,
                    crate_ns,
                    rust_sources_sha256,
                    rep,
                ));
            }
        };

    let mut ws_state = WorkspaceAssemblyState::default();
    let shared = ExtractAssemblyMeta {
        extract_output,
        crate_ns,
        rust_sources_sha256,
        cache_report,
    };

    for dep in &isolated.extract_deps {
        if let Some(early) =
            assemble_workspace_dep(dep, &isolated.validated_cfgs, cfg, &shared, &mut ws_state)
        {
            return Ok(early);
        }
    }

    assemble_target_and_deps(isolated, cfg, shared, ws_state)
}

enum RawExtractionOutcome {
    Ready(CommandOutput, CacheLayerReport),
    ExtractFailed(CommandOutput, CacheLayerReport),
    CacheCorrupted(CacheIntegrityError, CacheLayerReport),
}

fn empty_extract_result(
    extract_output: CommandOutput,
    crate_namespace: String,
    rust_sources_sha256: BTreeMap<String, String>,
    assembly_error: Option<String>,
    external_def_diagnostics: Vec<StructuredDiagnostic>,
    cache_report: CacheLayerReport,
    cache_integrity_error: Option<CacheIntegrityError>,
) -> HaxExtractOnly {
    HaxExtractOnly {
        extract_output,
        crate_namespace,
        extracted_lean: None,
        external_imports: Vec::new(),
        extracted_decls: Vec::new(),
        assembly_error,
        external_def_diagnostics,
        rust_sources_sha256,
        native_clamp_audit: None,
        translation_json: None,
        cache_report,
        cache_integrity_error,
    }
}

fn cache_corrupted_extract_result(
    err: CacheIntegrityError,
    crate_namespace: String,
    rust_sources_sha256: BTreeMap<String, String>,
    cache_report: CacheLayerReport,
) -> HaxExtractOnly {
    let err_msg = err.to_string();
    empty_extract_result(
        CommandOutput {
            exit_code: 1,
            stdout: String::new(),
            stderr: err_msg,
            timed_out: false,
        },
        crate_namespace,
        rust_sources_sha256,
        None,
        Vec::new(),
        cache_report,
        Some(err),
    )
}

fn obtain_raw_extraction_outputs(
    isolated: &IsolatedWorkspace,
    cfg: &ResolvedVerifyConfig,
    toolchain: &ResolvedToolchain,
    cargo: &Path,
    cache_ctx: Option<ExtractCacheContext<'_>>,
) -> Result<RawExtractionOutcome> {
    let slots = build_extract_crate_slots(isolated);
    if let Some(hit_or_err) = try_lookup_extract_cache(cache_ctx, &slots) {
        return Ok(hit_or_err);
    }

    let started = std::time::Instant::now();
    let run_env = build_hax_run_env(isolated, toolchain)?;
    if let Some(dep_fail) =
        run_workspace_dep_extractions(isolated, cfg, cargo, &run_env, cache_ctx, started)?
    {
        return Ok(dep_fail);
    }
    let (extract_output, elapsed_ms) =
        match run_target_hax_extraction(isolated, cfg, cargo, &run_env, cache_ctx, started)? {
            Ok(pair) => pair,
            Err(failed) => return Ok(failed),
        };
    Ok(publish_extract_cache_outcome(
        cache_ctx,
        &slots,
        extract_output,
        elapsed_ms,
    ))
}

fn try_lookup_extract_cache(
    cache_ctx: Option<ExtractCacheContext<'_>>,
    slots: &[crate::cache::ExtractCrateSlot<'_>],
) -> Option<RawExtractionOutcome> {
    let ctx = cache_ctx?;
    match lookup_extract_cache(ctx.cache_root, ctx.cache_key, slots) {
        Ok(ExtractCacheLookup::Hit(restored)) => {
            let rep = CacheLayerReport {
                status: "hit".to_string(),
                key_sha256: Some(ctx.cache_key.to_string()),
                stored: Some(false),
                verified_files: Some(restored.verified_files),
                elapsed_ms: Some(restored.elapsed_ms),
                detail: Some(
                    "restored verified extraction artifacts into isolated TempDir".to_string(),
                ),
            };
            Some(RawExtractionOutcome::Ready(restored.extract_output, rep))
        }
        Ok(ExtractCacheLookup::Miss) => None,
        Err(err) => {
            let rep = CacheLayerReport::corrupted(Some(ctx.cache_key.to_string()), err.to_string());
            Some(RawExtractionOutcome::CacheCorrupted(err, rep))
        }
    }
}

fn run_workspace_dep_extractions(
    isolated: &IsolatedWorkspace,
    cfg: &ResolvedVerifyConfig,
    cargo: &Path,
    run_env: &BTreeMap<String, String>,
    cache_ctx: Option<ExtractCacheContext<'_>>,
    started: std::time::Instant,
) -> Result<Option<RawExtractionOutcome>> {
    for dep in &isolated.extract_deps {
        let dep_args = build_dep_hax_args(dep);
        let dep_out = run_with_clean_env_timeout(
            cargo,
            &dep_args,
            Some(&dep.isolated_dir),
            run_env,
            cfg.hax_timeout_secs,
        )?;
        if dep_out.timed_out || dep_out.exit_code != 0 {
            let rep = make_extract_miss_report(
                cache_ctx,
                false,
                None,
                started.elapsed().as_millis() as u64,
                "workspace dependency extraction failed; output not cached",
            );
            return Ok(Some(RawExtractionOutcome::ExtractFailed(dep_out, rep)));
        }
    }
    Ok(None)
}

fn run_target_hax_extraction(
    isolated: &IsolatedWorkspace,
    cfg: &ResolvedVerifyConfig,
    cargo: &Path,
    run_env: &BTreeMap<String, String>,
    cache_ctx: Option<ExtractCacheContext<'_>>,
    started: std::time::Instant,
) -> Result<std::result::Result<(CommandOutput, u64), RawExtractionOutcome>> {
    let hax_args = build_hax_args_for_workspace(cfg, isolated);
    let extract_output = run_with_clean_env_timeout(
        cargo,
        &hax_args,
        Some(&isolated.crate_dir),
        run_env,
        cfg.hax_timeout_secs,
    )?;
    let elapsed_ms = started.elapsed().as_millis() as u64;
    if extract_output.timed_out || extract_output.exit_code != 0 {
        let rep = make_extract_miss_report(
            cache_ctx,
            false,
            None,
            elapsed_ms,
            "target crate extraction failed; output not cached",
        );
        return Ok(Err(RawExtractionOutcome::ExtractFailed(
            extract_output,
            rep,
        )));
    }
    Ok(Ok((extract_output, elapsed_ms)))
}

fn publish_extract_cache_outcome(
    cache_ctx: Option<ExtractCacheContext<'_>>,
    slots: &[crate::cache::ExtractCrateSlot<'_>],
    extract_output: CommandOutput,
    elapsed_ms: u64,
) -> RawExtractionOutcome {
    let Some(ctx) = cache_ctx else {
        return RawExtractionOutcome::Ready(extract_output, CacheLayerReport::disabled());
    };
    match store_extract_cache(ctx.cache_root, ctx.cache_key, slots, &extract_output) {
        Ok(outcome) => {
            let rep = make_extract_store_report(ctx, outcome, elapsed_ms);
            RawExtractionOutcome::Ready(extract_output, rep)
        }
        Err(err) => {
            let rep = CacheLayerReport::corrupted(Some(ctx.cache_key.to_string()), err.to_string());
            RawExtractionOutcome::CacheCorrupted(err, rep)
        }
    }
}

fn make_extract_store_report(
    ctx: ExtractCacheContext<'_>,
    outcome: CacheStoreOutcome,
    elapsed_ms: u64,
) -> CacheLayerReport {
    match outcome {
        CacheStoreOutcome::Published { verified_files } => make_extract_miss_report(
            Some(ctx),
            true,
            Some(verified_files),
            elapsed_ms,
            "cold extraction completed and atomically published to controlled cache",
        ),
        CacheStoreOutcome::VerifiedConcurrentWinner { verified_files } => make_extract_miss_report(
            Some(ctx),
            false,
            Some(verified_files),
            elapsed_ms,
            "cold extraction completed; concurrent winner already published and passed full integrity verification",
        ),
        CacheStoreOutcome::Skipped => make_extract_miss_report(
            Some(ctx),
            false,
            None,
            elapsed_ms,
            "extraction output not cached",
        ),
    }
}

fn make_extract_miss_report(
    cache_ctx: Option<ExtractCacheContext<'_>>,
    stored: bool,
    verified_files: Option<usize>,
    elapsed_ms: u64,
    detail: &str,
) -> CacheLayerReport {
    let Some(ctx) = cache_ctx else {
        return CacheLayerReport::disabled();
    };
    CacheLayerReport {
        status: "miss".to_string(),
        key_sha256: Some(ctx.cache_key.to_string()),
        stored: Some(stored),
        verified_files,
        elapsed_ms: Some(elapsed_ms),
        detail: Some(detail.to_string()),
    }
}

fn build_hax_run_env(
    isolated: &IsolatedWorkspace,
    toolchain: &ResolvedToolchain,
) -> Result<BTreeMap<String, String>> {
    build_isolated_cargo_env(
        &toolchain.cargo_env,
        isolated._temp.path(),
        &isolated.target_dir,
        &isolated.validated_cfgs,
    )
}

#[derive(Default)]
struct WorkspaceAssemblyState {
    dep_bodies: Vec<String>,
    external_imports: Vec<String>,
    cross_crate_fqns: BTreeMap<String, String>,
}

struct ExtractAssemblyMeta {
    extract_output: CommandOutput,
    crate_ns: String,
    rust_sources_sha256: BTreeMap<String, String>,
    cache_report: CacheLayerReport,
}

fn merge_external_imports(dst: &mut Vec<String>, src: Vec<String>) {
    for imp in src {
        if !dst.contains(&imp) {
            dst.push(imp);
        }
    }
}

fn format_external_diag_messages(diags: &[StructuredDiagnostic]) -> String {
    diags
        .iter()
        .map(|d| d.message.as_str())
        .collect::<Vec<_>>()
        .join("; ")
}

fn assemble_workspace_dep(
    dep: &WorkspacePackageCopy,
    validated_cfgs: &[String],
    cfg: &ResolvedVerifyConfig,
    meta: &ExtractAssemblyMeta,
    state: &mut WorkspaceAssemblyState,
) -> Option<HaxExtractOnly> {
    let dep_cfg_filter = ActiveCfgFilter::from_resolved(&dep.resolved_features, validated_cfgs);
    match read_and_clean_crate_extraction(
        &dep.isolated_dir,
        &dep.crate_ident,
        &dep.rel_dir,
        &dep_cfg_filter,
        cfg.runtime.profile,
        cfg.keep_trait_impls,
        &[],
    ) {
        Ok((assembled, external_diags)) => {
            integrate_assembled_dep(dep, assembled, external_diags, meta, state)
        }
        Err(err) => Some(empty_extract_result(
            meta.extract_output.clone(),
            meta.crate_ns.clone(),
            meta.rust_sources_sha256.clone(),
            Some(format!(
                "failed to assemble workspace dependency `{}`: {err}",
                dep.package_name
            )),
            Vec::new(),
            meta.cache_report.clone(),
            None,
        )),
    }
}

fn integrate_assembled_dep(
    dep: &WorkspacePackageCopy,
    assembled: AssembledExtraction,
    external_diags: Vec<StructuredDiagnostic>,
    meta: &ExtractAssemblyMeta,
    state: &mut WorkspaceAssemblyState,
) -> Option<HaxExtractOnly> {
    if !external_diags.is_empty() {
        let msg = format!(
            "workspace dependency `{}` contains unproved external template declarations: {}",
            dep.package_name,
            format_external_diag_messages(&external_diags)
        );
        return Some(empty_extract_result(
            meta.extract_output.clone(),
            meta.crate_ns.clone(),
            meta.rust_sources_sha256.clone(),
            Some(msg),
            external_diags,
            meta.cache_report.clone(),
            None,
        ));
    }
    if let Err(err) = record_cross_crate_fqns(
        &dep.package_name,
        &assembled.declarations,
        &mut state.cross_crate_fqns,
    ) {
        return Some(empty_extract_result(
            meta.extract_output.clone(),
            meta.crate_ns.clone(),
            meta.rust_sources_sha256.clone(),
            Some(err.to_string()),
            Vec::new(),
            meta.cache_report.clone(),
            None,
        ));
    }
    merge_external_imports(&mut state.external_imports, assembled.external_imports);
    if !assembled.body.trim().is_empty() {
        state.dep_bodies.push(assembled.body);
    }
    None
}

fn assemble_target_and_deps(
    isolated: &IsolatedWorkspace,
    cfg: &ResolvedVerifyConfig,
    meta: ExtractAssemblyMeta,
    state: WorkspaceAssemblyState,
) -> Result<HaxExtractOnly> {
    let target_cfg_filter = ActiveCfgFilter::from_resolved(
        &isolated.target_resolved_features,
        &isolated.validated_cfgs,
    );
    match read_and_clean_crate_extraction(
        &isolated.crate_dir,
        &meta.crate_ns,
        &isolated.crate_rel_dir,
        &target_cfg_filter,
        cfg.runtime.profile,
        cfg.keep_trait_impls,
        &cfg.extract_defs,
    ) {
        Ok((assembled, external_diags)) => Ok(integrate_assembled_target(
            isolated,
            cfg,
            meta,
            state,
            assembled,
            external_diags,
        )),
        Err(err) => Ok(empty_extract_result(
            meta.extract_output,
            meta.crate_ns,
            meta.rust_sources_sha256,
            Some(err.to_string()),
            Vec::new(),
            meta.cache_report,
            None,
        )),
    }
}

fn integrate_assembled_target(
    isolated: &IsolatedWorkspace,
    cfg: &ResolvedVerifyConfig,
    meta: ExtractAssemblyMeta,
    mut state: WorkspaceAssemblyState,
    assembled: AssembledExtraction,
    external_diags: Vec<StructuredDiagnostic>,
) -> HaxExtractOnly {
    if !external_diags.is_empty() {
        let msg = format_external_diag_messages(&external_diags);
        return empty_extract_result(
            meta.extract_output,
            meta.crate_ns,
            meta.rust_sources_sha256,
            Some(msg),
            external_diags,
            meta.cache_report,
            None,
        );
    }
    if let Err(err) = record_cross_crate_fqns(
        &isolated.crate_name,
        &assembled.declarations,
        &mut state.cross_crate_fqns,
    ) {
        return empty_extract_result(
            meta.extract_output,
            meta.crate_ns,
            meta.rust_sources_sha256,
            Some(err.to_string()),
            Vec::new(),
            meta.cache_report,
            None,
        );
    }
    let (native_clamp_audit, clamp_err, clamp_diags) =
        audit_native_clamp_if_enabled(isolated, &meta.crate_ns, cfg);
    if let Some(msg) = clamp_err {
        return HaxExtractOnly {
            extract_output: meta.extract_output,
            crate_namespace: meta.crate_ns,
            extracted_lean: None,
            external_imports: Vec::new(),
            extracted_decls: Vec::new(),
            assembly_error: Some(msg),
            external_def_diagnostics: clamp_diags,
            rust_sources_sha256: meta.rust_sources_sha256,
            native_clamp_audit,
            translation_json: None,
            cache_report: meta.cache_report,
            cache_integrity_error: None,
        };
    }
    let (translation_json, tj_err, tj_diags) =
        load_target_translation_json(isolated, &meta.crate_ns, cfg);
    if let Some(msg) = tj_err {
        return HaxExtractOnly {
            extract_output: meta.extract_output,
            crate_namespace: meta.crate_ns,
            extracted_lean: None,
            external_imports: Vec::new(),
            extracted_decls: Vec::new(),
            assembly_error: Some(msg),
            external_def_diagnostics: tj_diags,
            rust_sources_sha256: meta.rust_sources_sha256,
            native_clamp_audit,
            translation_json: None,
            cache_report: meta.cache_report,
            cache_integrity_error: None,
        };
    }
    merge_external_imports(&mut state.external_imports, assembled.external_imports);
    state.dep_bodies.push(assembled.body);
    HaxExtractOnly {
        extract_output: meta.extract_output,
        crate_namespace: meta.crate_ns,
        extracted_lean: Some(state.dep_bodies.join("\n\n")),
        external_imports: state.external_imports,
        extracted_decls: assembled.declarations,
        assembly_error: None,
        external_def_diagnostics: Vec::new(),
        rust_sources_sha256: meta.rust_sources_sha256,
        native_clamp_audit,
        translation_json,
        cache_report: meta.cache_report,
        cache_integrity_error: None,
    }
}

fn load_target_translation_json(
    isolated: &IsolatedWorkspace,
    crate_ns: &str,
    cfg: &ResolvedVerifyConfig,
) -> (
    Option<TranslationJson>,
    Option<String>,
    Vec<StructuredDiagnostic>,
) {
    let lean_root = isolated.crate_dir.join("proofs").join("lean");
    let require_translation = cfg
        .contract
        .as_ref()
        .is_some_and(|c| c.callsite_policy.enabled || !c.callsites.is_empty());
    let path_opt = match find_translation_json(&lean_root) {
        Ok(p) => p,
        Err(err) => {
            let msg = format!("translation.json discovery failed: {err}");
            return (None, Some(msg.clone()), vec![translation_diag(msg)]);
        }
    };
    let Some(tj_path) = path_opt else {
        if require_translation {
            let msg = format!(
                "missing required Aeneas `-emit-json` translation.json under {}",
                lean_root.display()
            );
            return (None, Some(msg.clone()), vec![translation_diag(msg)]);
        }
        return (None, None, Vec::new());
    };
    let locked_ver = cfg.runtime.pinned_aeneas_version.as_deref();
    match load_and_validate_translation_json(
        &tj_path,
        crate_ns,
        &isolated.crate_rel_dir,
        locked_ver,
    ) {
        Ok(parsed) => (Some(parsed), None, Vec::new()),
        Err(err) => {
            let msg = format!("fail-closed translation.json validation error: {err}");
            (None, Some(msg.clone()), vec![translation_diag(msg)])
        }
    }
}

fn translation_diag(message: String) -> StructuredDiagnostic {
    StructuredDiagnostic {
        stage: DiagnosticStage::Assemble,
        category: RootCauseCategory::TranslationJsonError,
        message,
        span: None,
        exit_code: None,
        symbol: Some("translation.json".to_string()),
    }
}

mod hax;
pub use hax::*;
mod lean_parse;
use lean_parse::*;
mod decl_header;
use decl_header::*;
mod assemble;
pub use assemble::*;

#[cfg(test)]
mod tests;
