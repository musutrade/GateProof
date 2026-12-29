use super::*;

pub(super) fn record_cross_crate_fqns(
    pkg_name: &str,
    decls: &[ExtractedLeanDecl],
    seen: &mut BTreeMap<String, String>,
) -> Result<()> {
    for d in decls {
        if let Some(prev) = seen.insert(d.lean_fqn.clone(), pkg_name.to_string()) {
            bail!(
                "ambiguous cross-crate duplicate Lean declaration `{}` defined in `{prev}` and `{pkg_name}`",
                d.lean_fqn
            );
        }
    }
    Ok(())
}

fn collect_model_crate_entries<'a>(
    isolated: &'a IsolatedWorkspace,
    crate_ns: &'a str,
) -> Vec<(&'a str, &'a Path, &'a str)> {
    let mut model_crates: Vec<(&str, &Path, &str)> = isolated
        .extract_deps
        .iter()
        .map(|d| {
            (
                d.package_name.as_str(),
                d.isolated_dir.as_path(),
                d.crate_ident.as_str(),
            )
        })
        .collect();
    model_crates.push((
        isolated.crate_name.as_str(),
        isolated.crate_dir.as_path(),
        crate_ns,
    ));
    model_crates
}

fn format_clamp_rejection_msg(audit: &NativeClampAuditReport) -> String {
    if audit.rejected_calls.is_empty() {
        "restricted `native_clamp_adapter` enabled, but Charon LLBC found zero verified static i64/u32 `core::cmp::Ord::clamp` call sites across merged model crates".to_string()
    } else {
        format!(
            "restricted `native_clamp_adapter` LLBC verification rejected disallowed clamp usage: {}",
            audit.rejected_calls.join("; ")
        )
    }
}

fn build_clamp_assembly_diag(msg: &str) -> StructuredDiagnostic {
    StructuredDiagnostic {
        stage: DiagnosticStage::Assemble,
        category: RootCauseCategory::AssemblyError,
        message: msg.to_string(),
        span: None,
        exit_code: None,
        symbol: Some("core::cmp::Ord::clamp".to_string()),
    }
}

pub(super) fn audit_native_clamp_if_enabled(
    isolated: &IsolatedWorkspace,
    crate_ns: &str,
    cfg: &ResolvedVerifyConfig,
) -> (
    Option<NativeClampAuditReport>,
    Option<String>,
    Vec<StructuredDiagnostic>,
) {
    if !cfg.runtime.native_clamp_adapter {
        return (None, None, Vec::new());
    }
    let model_crates = collect_model_crate_entries(isolated, crate_ns);
    match verify_llbc_native_clamp_calls_for_crates(&model_crates) {
        Ok(audit) if audit.llbc_verified => (Some(audit), None, Vec::new()),
        Ok(audit) => {
            let msg = format_clamp_rejection_msg(&audit);
            let diag = build_clamp_assembly_diag(&msg);
            (Some(audit), Some(msg), vec![diag])
        }
        Err(err) => {
            let msg = format!("restricted `native_clamp_adapter` LLBC verification failed: {err}");
            let diag = build_clamp_assembly_diag(&msg);
            (None, Some(msg), vec![diag])
        }
    }
}

pub fn collect_rust_sources_sha256(crate_dir: &Path) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    collect_rs_files_rec(crate_dir, crate_dir, &mut map);
    map
}

fn is_ignored_rs_dir(name_str: &str, path: &Path) -> bool {
    let is_proofs_lean =
        name_str == "lean" && path.parent().and_then(|p| p.file_name()) == Some("proofs".as_ref());
    matches!(name_str, "target" | ".git" | "node_modules") || is_proofs_lean
}

fn record_rs_file_sha256(root: &Path, path: &Path, out: &mut BTreeMap<String, String>) {
    if path.extension().and_then(|e| e.to_str()) != Some("rs") {
        return;
    }
    if let Ok(bytes) = fs::read(path) {
        let rel = path
            .strip_prefix(root)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        out.insert(rel, sha256_bytes(&bytes));
    }
}

pub(super) fn collect_rs_files_rec(root: &Path, cur: &Path, out: &mut BTreeMap<String, String>) {
    let Ok(entries) = fs::read_dir(cur) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            let name = entry.file_name();
            if !is_ignored_rs_dir(&name.to_string_lossy(), &path) {
                collect_rs_files_rec(root, &path, out);
            }
        } else {
            record_rs_file_sha256(root, &path, out);
        }
    }
}

pub struct LeanSourceBundle<'a> {
    pub prelude_text: &'a str,
    pub helper_texts: &'a [String],
    pub spec_texts: &'a [String],
}

pub fn run_extraction_and_lean(
    isolated: &IsolatedCrate,
    cfg: &ResolvedVerifyConfig,
    toolchain: &ResolvedToolchain,
    runtime_inspection: &RuntimeBundleInspection,
    sources: &LeanSourceBundle<'_>,
) -> Result<ExtractionResult> {
    run_extraction_and_lean_with_cache(isolated, cfg, toolchain, runtime_inspection, sources, None)
}

fn extraction_result_without_lean(extracted: HaxExtractOnly) -> ExtractionResult {
    ExtractionResult {
        extract_output: extracted.extract_output,
        lean_output: None,
        crate_namespace: extracted.crate_namespace,
        extracted_lean: None,
        external_imports: Vec::new(),
        extracted_decls: Vec::new(),
        model_lean: None,
        assembly_error: extracted.assembly_error,
        external_def_diagnostics: extracted.external_def_diagnostics,
        rust_sources_sha256: extracted.rust_sources_sha256,
        native_clamp_audit: extracted.native_clamp_audit,
        translation_json: extracted.translation_json,
        cache_report: extracted.cache_report,
        cache_integrity_error: extracted.cache_integrity_error,
    }
}

fn select_compat_adapter(
    cfg: &ResolvedVerifyConfig,
    runtime_inspection: &RuntimeBundleInspection,
    extracted: &HaxExtractOnly,
) -> Option<&'static str> {
    let verified = extracted
        .native_clamp_audit
        .as_ref()
        .is_some_and(|a| a.llbc_verified);
    if cfg.runtime.native_clamp_adapter
        && runtime_inspection.report.native_clamp_adapter_enabled
        && verified
    {
        Some(NATIVE_CLAMP_ADAPTER_LEAN)
    } else {
        None
    }
}

fn build_verify_lean_source(model: &str, spec_texts: &[String]) -> String {
    let mut parts = vec![model.trim_end().to_string()];
    for spec in spec_texts {
        let trimmed = spec.trim();
        if !trimmed.is_empty() {
            parts.push(trimmed.to_string());
        }
    }
    format!("{}\n", parts.join("\n\n"))
}

fn run_lean_in_aeneas_sandbox(
    isolated: &IsolatedCrate,
    cfg: &ResolvedVerifyConfig,
    toolchain: &ResolvedToolchain,
    runtime_inspection: &RuntimeBundleInspection,
    lean: &Path,
) -> Result<CommandOutput> {
    let bwrap = toolchain
        .bwrap
        .as_deref()
        .context("`bwrap` executable required to mount frozen `aeneas_core` runtime read-only")?;
    let rt_root = runtime_inspection
        .bundle_root
        .as_deref()
        .context("verified `aeneas_core` runtime bundle root missing")?;
    let sysroot = lean_sysroot_from_bin(lean)?;
    let spec = SandboxSpec {
        bwrap,
        lean_sysroot: &sysroot,
        runtime_root: Some(rt_root),
        runtime_lib_rel: runtime_inspection.runtime_lib_rel.as_deref(),
        work_dir: &isolated.crate_dir,
        extra_lean_paths: &[],
        timeout_secs: cfg.lean_timeout_secs,
    };
    let lean_args = vec!["Verify.lean".to_string()];
    run_in_readonly_runtime_sandbox(&spec, lean, &lean_args, None)
}

fn run_lean_direct(
    isolated: &IsolatedCrate,
    cfg: &ResolvedVerifyConfig,
    toolchain: &ResolvedToolchain,
    lean: &Path,
    verify_file: &Path,
) -> Result<CommandOutput> {
    let mut run_env = toolchain.env.clone();
    run_env.insert(
        "CARGO_TARGET_DIR".to_string(),
        isolated.target_dir.to_string_lossy().into_owned(),
    );
    let lean_args = vec![verify_file.to_string_lossy().into_owned()];
    run_with_timeout(
        lean,
        &lean_args,
        Some(&isolated.crate_dir),
        &run_env,
        cfg.lean_timeout_secs,
    )
}

pub fn run_extraction_and_lean_with_cache(
    isolated: &IsolatedCrate,
    cfg: &ResolvedVerifyConfig,
    toolchain: &ResolvedToolchain,
    runtime_inspection: &RuntimeBundleInspection,
    sources: &LeanSourceBundle<'_>,
    cache_ctx: Option<ExtractCacheContext<'_>>,
) -> Result<ExtractionResult> {
    let lean = toolchain
        .lean
        .as_deref()
        .context("`lean` executable not found")?;
    let extracted = run_hax_extraction_with_cache(isolated, cfg, toolchain, cache_ctx)?;
    let compat_adapter = select_compat_adapter(cfg, runtime_inspection, &extracted);
    let Some(extracted_body) = extracted.extracted_lean else {
        return Ok(extraction_result_without_lean(extracted));
    };

    let helper_refs: Vec<&str> = sources.helper_texts.iter().map(String::as_str).collect();
    let model = assemble_model_lean_with_adapter(
        sources.prelude_text,
        &extracted.crate_namespace,
        &extracted_body,
        &extracted.external_imports,
        cfg.runtime.profile,
        &helper_refs,
        compat_adapter,
    );
    let combined = build_verify_lean_source(&model, sources.spec_texts);
    let verify_file = isolated.crate_dir.join("Verify.lean");
    fs::write(&verify_file, &combined)?;

    let lean_output = if cfg.runtime.profile == RuntimeProfile::AeneasCore {
        run_lean_in_aeneas_sandbox(isolated, cfg, toolchain, runtime_inspection, lean)?
    } else {
        run_lean_direct(isolated, cfg, toolchain, lean, &verify_file)?
    };

    Ok(ExtractionResult {
        extract_output: extracted.extract_output,
        lean_output: Some(lean_output),
        crate_namespace: extracted.crate_namespace,
        extracted_lean: Some(extracted_body),
        external_imports: extracted.external_imports,
        extracted_decls: extracted.extracted_decls,
        model_lean: Some(model),
        assembly_error: None,
        external_def_diagnostics: extracted.external_def_diagnostics,
        rust_sources_sha256: extracted.rust_sources_sha256,
        native_clamp_audit: extracted.native_clamp_audit,
        translation_json: extracted.translation_json,
        cache_report: extracted.cache_report,
        cache_integrity_error: extracted.cache_integrity_error,
    })
}

#[cfg(test)]
pub(super) fn build_hax_args(cfg: &ResolvedVerifyConfig) -> Vec<String> {
    build_hax_args_with_extra_features(cfg, true, &[])
}

pub(super) fn build_hax_args_for_workspace(
    cfg: &ResolvedVerifyConfig,
    isolated: &IsolatedWorkspace,
) -> Vec<String> {
    build_hax_args_with_extra_features(
        cfg,
        isolated.target_has_default_feature,
        &isolated.target_resolved_features,
    )
}

pub(super) fn build_hax_args_with_extra_features(
    cfg: &ResolvedVerifyConfig,
    has_default_feature: bool,
    resolved_features: &[String],
) -> Vec<String> {
    let mut args = vec![
        "--offline".to_string(),
        "hax".to_string(),
        "into".to_string(),
    ];
    if let Some(ns) = &cfg.include_namespaces {
        args.push("-i".to_string());
        args.push(ns.clone());
    }
    args.push("lean".to_string());

    let extra_feat_charon = format_feature_charon_args(has_default_feature, resolved_features);
    let combined_charon = match (&cfg.charon_args, extra_feat_charon) {
        (Some(user), Some(extra)) => Some(format!("{user} {extra}")),
        (Some(user), None) => Some(user.clone()),
        (None, Some(extra)) => Some(extra),
        (None, None) => None,
    };
    if let Some(charon) = combined_charon {
        args.push(format!("--charon-args={charon}"));
    }
    let effective_aeneas = ensure_emit_json_aeneas_args(cfg.aeneas_args.as_deref());
    args.push(format!("--aeneas-args={effective_aeneas}"));
    args
}

pub(super) fn ensure_emit_json_aeneas_args(existing: Option<&str>) -> String {
    match existing.map(str::trim).filter(|s| !s.is_empty()) {
        Some(raw) if raw.split_whitespace().any(|tok| tok == "-emit-json") => raw.to_string(),
        Some(raw) => format!("{raw} -emit-json"),
        None => "-emit-json".to_string(),
    }
}

pub(super) fn build_dep_hax_args(dep: &WorkspacePackageCopy) -> Vec<String> {
    let mut args = vec![
        "--offline".to_string(),
        "hax".to_string(),
        "into".to_string(),
        "lean".to_string(),
    ];
    if let Some(extra) = format_feature_charon_args(dep.has_default_feature, &dep.resolved_features)
    {
        args.push(format!("--charon-args={extra}"));
    }
    args.push("--aeneas-args=-emit-json".to_string());
    args
}

pub(super) fn format_feature_charon_args(
    has_default_feature: bool,
    resolved_features: &[String],
) -> Option<String> {
    if has_default_feature {
        return None;
    }
    let parts: Vec<String> = resolved_features
        .iter()
        .filter(|f| f.as_str() != "default")
        .map(|f| format!("--rustc-arg='--cfg=feature=\"{f}\"'"))
        .collect();
    (!parts.is_empty()).then(|| parts.join(" "))
}

pub(super) const EXTERNAL_RUNTIME_ROOTS: &[&str] = &[
    "Std",
    "Init",
    "Lean",
    "Aeneas",
    "CoreModels",
    "Hax",
    "Mathlib",
    "Batteries",
    "Aesop",
    "Qq",
    "Plausible",
    "ImportGraph",
    "ProofWidgets",
    "Cli",
];

pub(super) const AENEAS_PRELUDE_OPEN_LINES: &[&str] = &[
    "open CoreModels Aeneas",
    "open Aeneas.Std hiding namespace core alloc",
    "open RustM ControlFlow Error",
    "open Std.Do",
];

pub(super) const MODULE_MARKER_PREFIX: &str = "-- [gp-module:";

pub(super) fn read_and_clean_crate_extraction(
    crate_dir: &Path,
    crate_ns: &str,
    crate_rel_dir: &str,
    cfg_filter: &ActiveCfgFilter,
    profile: RuntimeProfile,
    keep_trait_impls: bool,
    extract_defs: &[String],
) -> Result<(AssembledExtraction, Vec<StructuredDiagnostic>)> {
    let lean_root = crate_dir.join("proofs").join("lean");
    let derive_sites = if profile == RuntimeProfile::MinimalPrelude && !keep_trait_impls {
        scan_crate_derive_sites_with_cfg(crate_dir, crate_ns, cfg_filter)?
    } else {
        Vec::new()
    };
    assemble_extraction_from_lean_root_with_rel(
        &lean_root,
        crate_ns,
        crate_rel_dir,
        profile,
        keep_trait_impls,
        extract_defs,
        &derive_sites,
    )
}

/// Discover, validate, topologically order, and assemble all extracted Lean modules under
/// `lean_root` (`proofs/lean/`), preserving real `import`/`open`/`namespace` scopes and failing
/// closed on multiple candidate extraction dirs, missing dependency modules, cyclic imports,
/// unproved `FunsExternal*` templates, or ambiguous duplicate declarations.
pub fn assemble_extraction_from_lean_root(
    lean_root: &Path,
    crate_ns: &str,
    profile: RuntimeProfile,
    keep_trait_impls: bool,
    only_defs: &[String],
) -> Result<(AssembledExtraction, Vec<StructuredDiagnostic>)> {
    assemble_extraction_from_lean_root_with_rel(
        lean_root,
        crate_ns,
        "",
        profile,
        keep_trait_impls,
        only_defs,
        &[],
    )
}

pub fn assemble_extraction_from_lean_root_with_derives(
    lean_root: &Path,
    crate_ns: &str,
    profile: RuntimeProfile,
    keep_trait_impls: bool,
    only_defs: &[String],
    derive_sites: &[DeriveSite],
) -> Result<(AssembledExtraction, Vec<StructuredDiagnostic>)> {
    assemble_extraction_from_lean_root_with_rel(
        lean_root,
        crate_ns,
        "",
        profile,
        keep_trait_impls,
        only_defs,
        derive_sites,
    )
}

pub fn assemble_extraction_from_lean_root_with_rel(
    lean_root: &Path,
    _crate_ns: &str,
    crate_rel_dir: &str,
    profile: RuntimeProfile,
    keep_trait_impls: bool,
    only_defs: &[String],
    derive_sites: &[DeriveSite],
) -> Result<(AssembledExtraction, Vec<StructuredDiagnostic>)> {
    let (_pkg_name, extraction_dir) = resolve_unique_extraction_dir(lean_root)?;
    let external_diags = detect_external_template_axioms(&extraction_dir)?;
    if !external_diags.is_empty() {
        return Ok((
            AssembledExtraction {
                modules: Vec::new(),
                external_imports: Vec::new(),
                body: String::new(),
                declarations: Vec::new(),
            },
            external_diags,
        ));
    }

    let mut raw_modules = discover_and_parse_modules(lean_root, &extraction_dir)?;
    if !crate_rel_dir.is_empty() {
        normalize_module_source_files(&mut raw_modules, crate_rel_dir);
    }
    let ordered_names = topo_sort_modules(&raw_modules)?;
    let assembled = render_ordered_modules(
        &ordered_names,
        &raw_modules,
        profile,
        keep_trait_impls,
        only_defs,
        derive_sites,
    )?;
    if assembled.declarations.is_empty() {
        bail!("extracted Lean modules produced zero usable declarations");
    }
    Ok((assembled, Vec::new()))
}

pub(super) fn normalize_module_source_files(
    modules: &mut BTreeMap<String, ParsedLeanModule>,
    crate_rel_dir: &str,
) {
    let prefix = format!("{}/", crate_rel_dir.trim_end_matches('/'));
    for parsed in modules.values_mut() {
        for item in &mut parsed.items {
            if let ModuleItem::Decl {
                source_file: Some(ref mut sf),
                ..
            } = item
            {
                if let Some(stripped) = sf.strip_prefix(&prefix) {
                    *sf = stripped.to_string();
                }
            }
        }
    }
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

pub(super) fn resolve_unique_extraction_dir(lean_root: &Path) -> Result<(String, PathBuf)> {
    let entries = fs::read_dir(lean_root)
        .with_context(|| format!("cargo-hax did not generate {}", lean_root.display()))?;
    let mut candidates: Vec<(String, PathBuf)> = Vec::new();
    for entry in entries {
        let entry = entry.with_context(|| {
            format!(
                "failed to read directory entry under {}",
                lean_root.display()
            )
        })?;
        if let Some(cand) = inspect_extraction_candidate(&entry)? {
            candidates.push(cand);
        }
    }
    candidates.sort_by(|a, b| a.1.cmp(&b.1));
    select_unique_extraction_candidate(lean_root, candidates)
}

fn inspect_extraction_candidate(entry: &fs::DirEntry) -> Result<Option<(String, PathBuf)>> {
    let path = entry.path();
    let meta = fs::metadata(&path)
        .with_context(|| format!("failed to stat extraction entry {}", path.display()))?;
    if !meta.is_dir() {
        return Ok(None);
    }
    let name = entry.file_name().to_string_lossy().into_owned();
    if name == "Extraction" {
        return Ok(dir_has_non_template_lean(&path)?.then_some((String::new(), path)));
    }
    check_nested_extraction_dir(&path, name)
}

fn check_nested_extraction_dir(parent: &Path, name: String) -> Result<Option<(String, PathBuf)>> {
    let ext = parent.join("Extraction");
    let Some(ext_meta) = path_metadata_optional(&ext)? else {
        return Ok(None);
    };
    if ext_meta.is_dir() && dir_has_non_template_lean(&ext)? {
        return Ok(Some((name, ext)));
    }
    Ok(None)
}

fn select_unique_extraction_candidate(
    lean_root: &Path,
    mut candidates: Vec<(String, PathBuf)>,
) -> Result<(String, PathBuf)> {
    match candidates.len() {
        0 => bail!(
            "cargo-hax did not generate proofs/lean/<Crate>/Extraction/ under {}",
            lean_root.display()
        ),
        1 => Ok(candidates.remove(0)),
        n => {
            let dirs: Vec<String> = candidates
                .iter()
                .map(|(_, p)| p.display().to_string())
                .collect();
            bail!(
                "ambiguous cargo-hax extraction output: found {n} candidate Extraction/ directories ({}); refusing to pick one blindly",
                dirs.join(", ")
            )
        }
    }
}

pub(super) fn dir_has_non_template_lean(dir: &Path) -> Result<bool> {
    let entries = fs::read_dir(dir)
        .with_context(|| format!("failed to read extraction directory {}", dir.display()))?;
    for entry in entries {
        let entry = entry.with_context(|| {
            format!(
                "failed to read entry in extraction directory {}",
                dir.display()
            )
        })?;
        if entry_has_non_template_lean(&entry)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn entry_has_non_template_lean(entry: &fs::DirEntry) -> Result<bool> {
    let path = entry.path();
    let meta = fs::metadata(&path)
        .with_context(|| format!("failed to stat extracted Lean path {}", path.display()))?;
    if meta.is_dir() {
        return dir_has_non_template_lean(&path);
    }
    Ok(meta.is_file() && is_non_template_lean_name(&path))
}

pub(super) fn is_non_template_lean_name(path: &Path) -> bool {
    if path.extension().and_then(|e| e.to_str()) != Some("lean") {
        return false;
    }
    let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    !stem.ends_with("_Template")
}

#[derive(Debug, Clone)]
pub(super) struct ParsedLeanModule {
    pub(super) name: String,
    pub(super) external_imports: Vec<String>,
    pub(super) local_imports: Vec<String>,
    pub(super) noncomputable_section: bool,
    pub(super) header_directives: Vec<String>,
    pub(super) items: Vec<ModuleItem>,
}

#[derive(Debug, Clone)]
pub(super) enum ModuleItem {
    Directive(String),
    ScopeLine(String),
    Decl {
        text: String,
        short_name: Option<String>,
        fqn: Option<String>,
        rust_doc_path: Option<String>,
        source_file: Option<String>,
        source_line: Option<usize>,
        source_col: Option<usize>,
    },
}
