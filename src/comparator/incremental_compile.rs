use super::*;
use crate::incremental::{
    build_submodule_specs, plan_incremental_verification, DependencyGraph, FallbackEvent,
    FallbackReason, IncrementalArtifactStore, IncrementalExecutionMode, IncrementalPlan,
    IncrementalPlanRequest, IncrementalReuseKeyInput, ModuleAction, ModuleArtifactKeyInput,
    ModuleCompileTiming, SubmoduleSpec, INCREMENTAL_MODULE_CACHE_SCHEMA,
};
use std::time::Instant;

pub struct IncrementalComparatorContext<'a> {
    pub requested_mode: IncrementalExecutionMode,
    pub reuse_key_input: &'a IncrementalReuseKeyInput,
    pub baseline_graph: Option<&'a DependencyGraph>,
    pub candidate_graph: &'a DependencyGraph,
    pub store: Option<&'a IncrementalArtifactStore>,
}

pub(super) struct SolutionCompileResult {
    pub(super) failed: Option<CommandOutput>,
    pub(super) solution_modules_ms: u64,
    pub(super) module_timings: Vec<ModuleCompileTiming>,
    pub(super) plan: Option<IncrementalPlan>,
}

pub(super) fn compile_challenge_and_solution_incremental(
    req: &SandboxCompileRequest<'_>,
    logs: &mut SandboxLogAccumulator,
) -> Result<SolutionCompileResult> {
    if let Some(failed) = compile_single_lean_unit(
        req.sandbox,
        req.lean,
        "Challenge.lean",
        "/tmp/gp-work/out/Challenge.olean",
        true,
        logs,
    )? {
        return Ok(SolutionCompileResult {
            failed: Some(failed),
            solution_modules_ms: 0,
            module_timings: Vec::new(),
            plan: None,
        });
    }

    match (req.submodule_layout, req.incremental) {
        (Some(layout), Some(inc_ctx)) => {
            run_incremental_submodule_compile(req, layout, inc_ctx, logs)
        }
        _ => run_plain_solution_compile(req, logs),
    }
}

fn run_plain_solution_compile(
    req: &SandboxCompileRequest<'_>,
    logs: &mut SandboxLogAccumulator,
) -> Result<SolutionCompileResult> {
    let started = Instant::now();
    let mut module_timings = Vec::new();
    let mut targets: Vec<(String, String, String)> = Vec::new();
    if let Some(layout) = req.submodule_layout {
        for unit in &layout.modules {
            targets.push((
                unit.module_name.clone(),
                unit.source_rel_path.clone(),
                format!("/tmp/gp-work/{}", unit.olean_rel_path),
            ));
        }
    }
    targets.push((
        "Solution".to_string(),
        "Solution.lean".to_string(),
        "/tmp/gp-work/out/Solution.olean".to_string(),
    ));

    for (mod_name, src, olean) in targets {
        let step_start = Instant::now();
        let failed = compile_single_lean_unit(req.sandbox, req.lean, &src, &olean, false, logs)?;
        module_timings.push(ModuleCompileTiming {
            module_name: mod_name,
            reused: false,
            elapsed_ms: step_start.elapsed().as_millis() as u64,
            artifact_key_sha256: None,
        });
        if failed.is_some() {
            return Ok(SolutionCompileResult {
                failed,
                solution_modules_ms: started.elapsed().as_millis() as u64,
                module_timings,
                plan: None,
            });
        }
    }
    Ok(SolutionCompileResult {
        failed: None,
        solution_modules_ms: started.elapsed().as_millis() as u64,
        module_timings,
        plan: None,
    })
}

#[derive(Clone, Copy)]
struct LogCheckpoint {
    stdout_len: usize,
    stderr_len: usize,
    fresh_lean_len: usize,
}

impl LogCheckpoint {
    fn capture(logs: &SandboxLogAccumulator) -> Self {
        Self {
            stdout_len: logs.stdout.len(),
            stderr_len: logs.stderr.len(),
            fresh_lean_len: logs.fresh_lean_output.len(),
        }
    }

    fn restore(self, logs: &mut SandboxLogAccumulator) {
        logs.stdout.truncate(self.stdout_len);
        logs.stderr.truncate(self.stderr_len);
        logs.fresh_lean_output.truncate(self.fresh_lean_len);
        logs.solution_compile_output.clear();
    }
}

fn wipe_and_recreate_solution_out_dir(judge_dir: &Path) -> Result<()> {
    let sol_out = judge_dir.join("out/Solution");
    if sol_out.exists() {
        fs::remove_dir_all(&sol_out)?;
    }
    fs::create_dir_all(&sol_out)?;
    Ok(())
}

fn run_incremental_submodule_compile(
    req: &SandboxCompileRequest<'_>,
    layout: &LeanSubmoduleLayout,
    inc_ctx: &IncrementalComparatorContext<'_>,
    logs: &mut SandboxLogAccumulator,
) -> Result<SolutionCompileResult> {
    let started = Instant::now();
    let post_challenge_logs = LogCheckpoint::capture(logs);
    let specs = build_submodule_specs(layout, req.solution_sources);
    let model_olean_sha = hash_file_optional(&req.judge_dir.join("out/Model.olean"));
    let mut base_imports = BTreeMap::new();
    if let Some(ref sha) = model_olean_sha {
        base_imports.insert("Model".to_string(), sha.clone());
    }

    let plan_req = IncrementalPlanRequest {
        requested_mode: inc_ctx.requested_mode,
        reuse_key_input: inc_ctx.reuse_key_input,
        baseline_graph: inc_ctx.baseline_graph,
        candidate_graph: inc_ctx.candidate_graph,
        modules: &specs,
        base_import_digests: &base_imports,
        store: inc_ctx.store,
        restore_dest_root: Some(req.judge_dir),
    };
    let mut plan = plan_incremental_verification(&plan_req);
    if plan.effective_mode == IncrementalExecutionMode::FullGroup {
        wipe_and_recreate_solution_out_dir(req.judge_dir)?;
    }
    let had_reused = !plan.reused_modules.is_empty();

    let (failed, mut module_timings) =
        execute_planned_submodules(req, layout, &specs, inc_ctx, &plan, &mut base_imports, logs)?;

    if let Some(err_out) = failed {
        if had_reused {
            return retry_full_group_after_reused_failure(
                req,
                layout,
                &mut plan,
                started,
                post_challenge_logs,
                logs,
            );
        }
        return Ok(SolutionCompileResult {
            failed: Some(err_out),
            solution_modules_ms: started.elapsed().as_millis() as u64,
            module_timings,
            plan: Some(plan),
        });
    }

    compile_root_solution_step(
        req,
        layout,
        &mut plan,
        &mut module_timings,
        started,
        post_challenge_logs,
        logs,
    )
}

fn compile_root_solution_step(
    req: &SandboxCompileRequest<'_>,
    layout: &LeanSubmoduleLayout,
    plan: &mut IncrementalPlan,
    module_timings: &mut Vec<ModuleCompileTiming>,
    started: Instant,
    post_challenge_logs: LogCheckpoint,
    logs: &mut SandboxLogAccumulator,
) -> Result<SolutionCompileResult> {
    let had_reused = !plan.reused_modules.is_empty();
    let root_solution_original = fs::read_to_string(req.judge_dir.join("Solution.lean")).ok();
    if had_reused {
        append_reused_axiom_prints(
            req.judge_dir,
            layout,
            req.solution_sources,
            &plan.reused_modules,
        )?;
    }

    let root_start = Instant::now();
    let root_fail = compile_single_lean_unit(
        req.sandbox,
        req.lean,
        "Solution.lean",
        "/tmp/gp-work/out/Solution.olean",
        false,
        logs,
    )?;
    module_timings.push(ModuleCompileTiming {
        module_name: "Solution".to_string(),
        reused: false,
        elapsed_ms: root_start.elapsed().as_millis() as u64,
        artifact_key_sha256: None,
    });
    if root_fail.is_some() && had_reused {
        restore_original_solution_file(req.judge_dir, root_solution_original.as_deref());
        return retry_full_group_after_reused_failure(
            req,
            layout,
            plan,
            started,
            post_challenge_logs,
            logs,
        );
    }

    Ok(SolutionCompileResult {
        failed: root_fail,
        solution_modules_ms: started.elapsed().as_millis() as u64,
        module_timings: std::mem::take(module_timings),
        plan: Some(plan.clone()),
    })
}

fn restore_original_solution_file(judge_dir: &Path, original: Option<&str>) {
    if let Some(orig) = original {
        let _ = fs::write(judge_dir.join("Solution.lean"), orig);
    }
}

struct SubmoduleLookup<'a> {
    unit_by_name: BTreeMap<&'a str, &'a crate::callsite::LeanSubmoduleUnit>,
    spec_by_name: BTreeMap<&'a str, &'a SubmoduleSpec>,
}

struct StepExecCtx<'a> {
    req: &'a SandboxCompileRequest<'a>,
    lookup: SubmoduleLookup<'a>,
    inc_ctx: &'a IncrementalComparatorContext<'a>,
    env_key: Option<&'a str>,
}

fn execute_planned_submodules(
    req: &SandboxCompileRequest<'_>,
    layout: &LeanSubmoduleLayout,
    specs: &[SubmoduleSpec],
    inc_ctx: &IncrementalComparatorContext<'_>,
    plan: &IncrementalPlan,
    known_digests: &mut BTreeMap<String, String>,
    logs: &mut SandboxLogAccumulator,
) -> Result<(Option<CommandOutput>, Vec<ModuleCompileTiming>)> {
    let ctx = StepExecCtx {
        req,
        lookup: SubmoduleLookup {
            unit_by_name: layout
                .modules
                .iter()
                .map(|u| (u.module_name.as_str(), u))
                .collect(),
            spec_by_name: specs.iter().map(|s| (s.module_name.as_str(), s)).collect(),
        },
        inc_ctx,
        env_key: plan.environment_key_sha256.as_deref(),
    };
    let mut timings = Vec::with_capacity(plan.module_steps.len() + 1);

    for step in &plan.module_steps {
        if let Some(fail) =
            execute_single_planned_step(&ctx, step, known_digests, &mut timings, logs)?
        {
            return Ok((Some(fail), timings));
        }
    }
    Ok((None, timings))
}

struct FreshPublishCtx<'a> {
    store: Option<&'a IncrementalArtifactStore>,
    env_key: Option<&'a str>,
    contract_sha256: &'a str,
    judge_dir: &'a Path,
}

fn execute_single_planned_step(
    ctx: &StepExecCtx<'_>,
    step: &crate::incremental::PlannedModuleStep,
    known_digests: &mut BTreeMap<String, String>,
    timings: &mut Vec<ModuleCompileTiming>,
    logs: &mut SandboxLogAccumulator,
) -> Result<Option<CommandOutput>> {
    match &step.action {
        ModuleAction::ReuseVerifiedOlean {
            artifact_key,
            olean_sha256,
            ..
        } => {
            known_digests.insert(step.module_name.clone(), olean_sha256.clone());
            timings.push(ModuleCompileTiming {
                module_name: step.module_name.clone(),
                reused: true,
                elapsed_ms: 0,
                artifact_key_sha256: Some(artifact_key.clone()),
            });
            Ok(None)
        }
        ModuleAction::CompileFresh { .. } => {
            compile_and_publish_fresh_step(ctx, step, known_digests, timings, logs)
        }
    }
}

fn compile_and_publish_fresh_step(
    ctx: &StepExecCtx<'_>,
    step: &crate::incremental::PlannedModuleStep,
    known_digests: &mut BTreeMap<String, String>,
    timings: &mut Vec<ModuleCompileTiming>,
    logs: &mut SandboxLogAccumulator,
) -> Result<Option<CommandOutput>> {
    let Some(&unit) = ctx.lookup.unit_by_name.get(step.module_name.as_str()) else {
        return Ok(None);
    };
    let olean_arg = format!("/tmp/gp-work/{}", unit.olean_rel_path);
    let step_start = Instant::now();
    let failed = compile_single_lean_unit(
        ctx.req.sandbox,
        ctx.req.lean,
        &unit.source_rel_path,
        &olean_arg,
        false,
        logs,
    )?;
    let elapsed_ms = step_start.elapsed().as_millis() as u64;
    if failed.is_some() {
        timings.push(ModuleCompileTiming {
            module_name: step.module_name.clone(),
            reused: false,
            elapsed_ms,
            artifact_key_sha256: None,
        });
        return Ok(failed);
    }
    let pub_ctx = FreshPublishCtx {
        store: ctx.inc_ctx.store,
        env_key: ctx.env_key,
        contract_sha256: &ctx.inc_ctx.reuse_key_input.contract_sha256,
        judge_dir: ctx.req.judge_dir,
    };
    let key_opt = publish_fresh_module(
        &pub_ctx,
        ctx.lookup
            .spec_by_name
            .get(step.module_name.as_str())
            .copied(),
        known_digests,
    );
    timings.push(ModuleCompileTiming {
        module_name: step.module_name.clone(),
        reused: false,
        elapsed_ms,
        artifact_key_sha256: key_opt,
    });
    Ok(None)
}

fn publish_fresh_module(
    ctx: &FreshPublishCtx<'_>,
    spec: Option<&SubmoduleSpec>,
    known_digests: &mut BTreeMap<String, String>,
) -> Option<String> {
    let spec = spec?;
    let olean_sha = hash_file_optional(&ctx.judge_dir.join(&spec.olean_rel_path))?;
    let mut imp_digests = BTreeMap::new();
    for imp in &spec.imports {
        let sha = known_digests.get(imp)?;
        imp_digests.insert(imp.clone(), sha.clone());
    }
    known_digests.insert(spec.module_name.clone(), olean_sha);
    let (Some(store), Some(env_key)) = (ctx.store, ctx.env_key) else {
        return None;
    };
    let key = ModuleArtifactKeyInput {
        schema: INCREMENTAL_MODULE_CACHE_SCHEMA.to_string(),
        environment_key_sha256: env_key.to_string(),
        contract_sha256: ctx.contract_sha256.to_string(),
        module_name: spec.module_name.clone(),
        module_source_sha256: spec.source_sha256.clone(),
        imported_artifact_sha256s: imp_digests,
    }
    .compute_key()
    .ok()?;
    let _ = store.store_module(&key, &spec.module_name, &spec.olean_rel_path, ctx.judge_dir);
    Some(key)
}

fn retry_full_group_after_reused_failure(
    req: &SandboxCompileRequest<'_>,
    layout: &LeanSubmoduleLayout,
    plan: &mut IncrementalPlan,
    started: Instant,
    post_challenge_logs: LogCheckpoint,
    logs: &mut SandboxLogAccumulator,
) -> Result<SolutionCompileResult> {
    wipe_and_recreate_solution_out_dir(req.judge_dir)?;
    post_challenge_logs.restore(logs);
    plan.effective_mode = IncrementalExecutionMode::FullGroup;
    plan.reverified_modules
        .extend(plan.reused_modules.iter().cloned());
    plan.reused_modules.clear();
    plan.fallback_events.push(FallbackEvent::new(
        FallbackReason::CacheCorrupted,
        "compilation failed with reused submodule olean(s); retrying clean full-group build",
    ));
    let mut fresh = run_plain_solution_compile(req, logs)?;
    fresh.solution_modules_ms = started.elapsed().as_millis() as u64;
    fresh.plan = Some(plan.clone());
    let _ = layout;
    Ok(fresh)
}

fn compile_single_lean_unit(
    sandbox: &SandboxSpec<'_>,
    lean: &Path,
    src: &str,
    olean: &str,
    is_challenge: bool,
    logs: &mut SandboxLogAccumulator,
) -> Result<Option<CommandOutput>> {
    let args = vec![
        "-R".to_string(),
        ".".to_string(),
        "-o".to_string(),
        olean.to_string(),
        src.to_string(),
    ];
    let out = run_in_readonly_runtime_sandbox(sandbox, lean, &args, None)?;
    record_compile_chunk(is_challenge, &out, logs);
    if out.timed_out || out.exit_code != 0 {
        return Ok(Some(out));
    }
    Ok(None)
}

fn collect_reused_printed_theorems(
    layout: &LeanSubmoduleLayout,
    solution_sources: &[(String, String)],
    reused_modules: &BTreeSet<String>,
) -> Vec<String> {
    let source_by_rel: BTreeMap<&str, &str> = solution_sources
        .iter()
        .map(|(rel, content)| (rel.as_str(), content.as_str()))
        .collect();
    let mut theorems = Vec::new();
    let mut seen = BTreeSet::new();
    for unit in &layout.modules {
        if !reused_modules.contains(&unit.module_name) {
            continue;
        }
        for thm in &unit.theorems {
            if seen.insert(thm.clone()) {
                theorems.push(thm.clone());
            }
        }
        if let Some(&src) = source_by_rel.get(unit.source_rel_path.as_str()) {
            for thm in crate::axioms::discover_printed_theorems(&[src]) {
                if seen.insert(thm.clone()) {
                    theorems.push(thm);
                }
            }
        }
    }
    theorems
}

pub(super) fn append_reused_axiom_prints(
    judge_dir: &Path,
    layout: &LeanSubmoduleLayout,
    solution_sources: &[(String, String)],
    reused_modules: &BTreeSet<String>,
) -> Result<()> {
    let prints: Vec<String> =
        collect_reused_printed_theorems(layout, solution_sources, reused_modules)
            .into_iter()
            .map(|thm| format!("#print axioms {thm}"))
            .collect();
    if prints.is_empty() {
        return Ok(());
    }
    let sol_path = judge_dir.join("Solution.lean");
    let mut content = fs::read_to_string(&sol_path)?;
    if !content.ends_with('\n') {
        content.push('\n');
    }
    content.push_str(&prints.join("\n"));
    content.push('\n');
    fs::write(&sol_path, content)?;
    Ok(())
}

fn hash_file_optional(path: &Path) -> Option<String> {
    let bytes = fs::read(path).ok()?;
    Some(sha256_bytes(&bytes))
}
