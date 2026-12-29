#![cfg(test)]

use super::*;
use crate::cli::VerificationMode;
use crate::runtime::{sha256_bytes, RuntimeProfile};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use tempfile::tempdir;

fn sample_versions() -> VersionBindings {
    VersionBindings {
        plugin_version: env!("CARGO_PKG_VERSION").to_string(),
        translation_json_schema_version: DEFAULT_TRANSLATION_JSON_SCHEMA_VERSION.to_string(),
        locked_aeneas_version: "build-cfd79c8".to_string(),
        branch_path_signature_version: DEFAULT_BRANCH_PATH_SIGNATURE_VERSION.to_string(),
        module_layout_version: DEFAULT_MODULE_LAYOUT_VERSION.to_string(),
    }
}

fn sample_compile_options() -> CompileOptionsKey {
    CompileOptionsKey {
        keep_trait_impls: false,
        extract_defs: vec!["entry".into(), "guarded".into(), "leaf".into()],
        charon_args: None,
        aeneas_args: Some("-emit-json".into()),
        lean_flags: vec!["-R".into(), ".".into()],
        module_layout_version: DEFAULT_MODULE_LAYOUT_VERSION.to_string(),
    }
}

fn sample_env_key_input() -> EnvironmentKeyInput {
    EnvironmentKeyInput {
        schema: INCREMENTAL_KEY_SCHEMA.to_string(),
        versions: sample_versions(),
        tool_lock_sha256: Some("11".repeat(32)),
        toolchain_digest_sha256: "22".repeat(32),
        runtime_profile: RuntimeProfile::AeneasCore,
        runtime_manifest_sha256: Some("33".repeat(32)),
        runtime_bundle_sha256: Some("44".repeat(32)),
        mode: VerificationMode::Critical,
        kernels: expected_kernels_for_mode(VerificationMode::Critical),
        allowed_axioms: vec![
            "propext".into(),
            "Classical.choice".into(),
            "Quot.sound".into(),
        ],
        compile_options: sample_compile_options(),
    }
}

fn sample_reuse_key_input() -> IncrementalReuseKeyInput {
    IncrementalReuseKeyInput {
        schema: INCREMENTAL_KEY_SCHEMA.to_string(),
        environment: sample_env_key_input(),
        extract_cache_key: "aa".repeat(32),
        model_cache_key: "bb".repeat(32),
        input_closure_sha256: "cc".repeat(32),
        contract_sha256: "dd".repeat(32),
        baseline_contract_sha256: Some("ee".repeat(32)),
        semantic_model_sha256: "ff".repeat(32),
        translation_json_sha256: "ab".repeat(32),
    }
}

fn node(
    id: &str,
    kind: DepNodeKind,
    digest: &str,
    module_name: Option<&str>,
    group_id: Option<&str>,
) -> DepNode {
    DepNode {
        id: id.to_string(),
        kind,
        content_sha256: digest.to_string(),
        module_name: module_name.map(str::to_string),
        group_id: group_id.map(str::to_string),
    }
}

/// Build a realistic 3-layer + shared-lemma + unrelated-group dependency graph:
/// - Group A: `entry -> guarded -> leaf` (with callsites, explicit theorems, shared helper lemma,
///   Lean sub-modules `Solution.Leaf`, `Solution.Guarded`, `Solution.Entry`, `Model`, `runtime`).
/// - Group B (unrelated): `other_fn -> other_thm` in `Solution.Other`.
fn build_three_layer_graph() -> DependencyGraph {
    let mut g = DependencyGraph::new(sample_versions());
    g.insert_node(node(
        "runtime:aeneas_core",
        DepNodeKind::RuntimeDependency,
        "rt-v1",
        None,
        None,
    ));
    g.insert_node(node(
        "Model",
        DepNodeKind::ModelArtifact,
        "model-v1",
        Some("Model"),
        None,
    ));
    g.insert_node(node(
        "lemma:shared_bounds",
        DepNodeKind::HelperLemma,
        "lemma-v1",
        Some("Solution.Shared"),
        Some("group_a"),
    ));
    g.insert_node(node(
        "fn:leaf",
        DepNodeKind::RustFunction,
        "leaf-v1",
        None,
        Some("group_a"),
    ));
    g.insert_node(node(
        "fn:guarded",
        DepNodeKind::RustFunction,
        "guarded-v1",
        None,
        Some("group_a"),
    ));
    g.insert_node(node(
        "fn:entry",
        DepNodeKind::RustFunction,
        "entry-v1",
        None,
        Some("group_a"),
    ));
    g.insert_node(node(
        "cs:guarded->leaf#0",
        DepNodeKind::Callsite,
        "cs-gl-v1",
        Some("Solution.Guarded"),
        Some("group_a"),
    ));
    g.insert_node(node(
        "cs:entry->guarded#0",
        DepNodeKind::Callsite,
        "cs-eg-v1",
        Some("Solution.Entry"),
        Some("group_a"),
    ));
    g.insert_node(node(
        "thm:leaf_spec",
        DepNodeKind::ExplicitTheorem,
        "thm-leaf-v1",
        Some("Solution.Leaf"),
        Some("group_a"),
    ));
    g.insert_node(node(
        "thm:guarded_spec",
        DepNodeKind::ExplicitTheorem,
        "thm-guarded-v1",
        Some("Solution.Guarded"),
        Some("group_a"),
    ));
    g.insert_node(node(
        "thm:entry_spec",
        DepNodeKind::ExplicitTheorem,
        "thm-entry-v1",
        Some("Solution.Entry"),
        Some("group_a"),
    ));
    g.insert_node(node(
        "Solution.Shared",
        DepNodeKind::LeanModule,
        "mod-shared-v1",
        Some("Solution.Shared"),
        Some("group_a"),
    ));
    g.insert_node(node(
        "Solution.Leaf",
        DepNodeKind::LeanModule,
        "mod-leaf-v1",
        Some("Solution.Leaf"),
        Some("group_a"),
    ));
    g.insert_node(node(
        "Solution.Guarded",
        DepNodeKind::LeanModule,
        "mod-guarded-v1",
        Some("Solution.Guarded"),
        Some("group_a"),
    ));
    g.insert_node(node(
        "Solution.Entry",
        DepNodeKind::LeanModule,
        "mod-entry-v1",
        Some("Solution.Entry"),
        Some("group_a"),
    ));
    // Unrelated group B
    g.insert_node(node(
        "fn:other",
        DepNodeKind::RustFunction,
        "other-v1",
        None,
        Some("group_b"),
    ));
    g.insert_node(node(
        "thm:other_spec",
        DepNodeKind::ExplicitTheorem,
        "thm-other-v1",
        Some("Solution.Other"),
        Some("group_b"),
    ));
    g.insert_node(node(
        "Solution.Other",
        DepNodeKind::LeanModule,
        "mod-other-v1",
        Some("Solution.Other"),
        Some("group_b"),
    ));

    g.add_edge(
        "Model",
        "runtime:aeneas_core",
        DepEdgeKind::DependsOnRuntime,
    );
    for m in [
        "Solution.Shared",
        "Solution.Leaf",
        "Solution.Guarded",
        "Solution.Entry",
        "Solution.Other",
    ] {
        g.add_edge(m, "Model", DepEdgeKind::DependsOnModel);
    }
    g.add_edge("cs:guarded->leaf#0", "fn:leaf", DepEdgeKind::Calls);
    g.add_edge("fn:guarded", "cs:guarded->leaf#0", DepEdgeKind::Calls);
    g.add_edge("cs:entry->guarded#0", "fn:guarded", DepEdgeKind::Calls);
    g.add_edge("fn:entry", "cs:entry->guarded#0", DepEdgeKind::Calls);

    g.add_edge("thm:leaf_spec", "fn:leaf", DepEdgeKind::Obligates);
    g.add_edge(
        "thm:leaf_spec",
        "lemma:shared_bounds",
        DepEdgeKind::UsesLemma,
    );
    g.add_edge("thm:guarded_spec", "fn:guarded", DepEdgeKind::Obligates);
    g.add_edge(
        "thm:guarded_spec",
        "cs:guarded->leaf#0",
        DepEdgeKind::Obligates,
    );
    g.add_edge("thm:guarded_spec", "thm:leaf_spec", DepEdgeKind::UsesLemma);
    g.add_edge("thm:entry_spec", "fn:entry", DepEdgeKind::Obligates);
    g.add_edge(
        "thm:entry_spec",
        "cs:entry->guarded#0",
        DepEdgeKind::Obligates,
    );
    g.add_edge("thm:entry_spec", "thm:guarded_spec", DepEdgeKind::UsesLemma);
    g.add_edge(
        "thm:entry_spec",
        "lemma:shared_bounds",
        DepEdgeKind::UsesLemma,
    );
    g.add_edge("thm:other_spec", "fn:other", DepEdgeKind::Obligates);

    g.add_edge(
        "Solution.Leaf",
        "Solution.Shared",
        DepEdgeKind::ImportsModule,
    );
    g.add_edge(
        "Solution.Guarded",
        "Solution.Leaf",
        DepEdgeKind::ImportsModule,
    );
    g.add_edge(
        "Solution.Entry",
        "Solution.Guarded",
        DepEdgeKind::ImportsModule,
    );
    g.add_edge(
        "Solution.Entry",
        "Solution.Shared",
        DepEdgeKind::ImportsModule,
    );
    g
}

fn sample_submodules() -> Vec<SubmoduleSpec> {
    vec![
        SubmoduleSpec {
            module_name: "Solution.Shared".into(),
            olean_rel_path: "out/Solution/Shared.olean".into(),
            source_sha256: "s1".into(),
            imports: vec!["Model".into()],
        },
        SubmoduleSpec {
            module_name: "Solution.Leaf".into(),
            olean_rel_path: "out/Solution/Leaf.olean".into(),
            source_sha256: "s2".into(),
            imports: vec!["Model".into(), "Solution.Shared".into()],
        },
        SubmoduleSpec {
            module_name: "Solution.Guarded".into(),
            olean_rel_path: "out/Solution/Guarded.olean".into(),
            source_sha256: "s3".into(),
            imports: vec!["Model".into(), "Solution.Leaf".into()],
        },
        SubmoduleSpec {
            module_name: "Solution.Entry".into(),
            olean_rel_path: "out/Solution/Entry.olean".into(),
            source_sha256: "s4".into(),
            imports: vec![
                "Model".into(),
                "Solution.Guarded".into(),
                "Solution.Shared".into(),
            ],
        },
        SubmoduleSpec {
            module_name: "Solution.Other".into(),
            olean_rel_path: "out/Solution/Other.olean".into(),
            source_sha256: "s5".into(),
            imports: vec!["Model".into()],
        },
    ]
}

#[test]
fn six_stage_profiler_resources_and_benefit_policy_gate() {
    let timings = SixStageTimings {
        charon_ms: Some(120),
        aeneas_ms: Some(180),
        extract_combined_ms: None,
        model_olean_ms: Some(450),
        solution_modules_ms: Some(700),
        comparator_ms: Some(150),
        nanoda_ms: Some(90),
        total_ms: 1690,
        module_timings: vec![
            ModuleCompileTiming {
                module_name: "Solution.Leaf".into(),
                reused: true,
                elapsed_ms: 4,
                artifact_key_sha256: Some("aa".repeat(32)),
            },
            ModuleCompileTiming {
                module_name: "Solution.Entry".into(),
                reused: false,
                elapsed_ms: 696,
                artifact_key_sha256: None,
            },
        ],
    };
    assert_eq!(timings.tool_and_kernel_cost_ms(), 540);
    assert_eq!(timings.saveable_proof_cost_ms(), 1150);
    assert_eq!(timings.recorded_module_sum_ms(), 700);

    // Partial/combined extract fallbacks
    let combined_only = SixStageTimings {
        extract_combined_ms: Some(250),
        comparator_ms: Some(100),
        ..SixStageTimings::default()
    };
    assert_eq!(combined_only.tool_and_kernel_cost_ms(), 350);
    let charon_only = SixStageTimings {
        charon_ms: Some(70),
        ..SixStageTimings::default()
    };
    assert_eq!(charon_only.tool_and_kernel_cost_ms(), 70);
    let aeneas_only = SixStageTimings {
        aeneas_ms: Some(80),
        ..SixStageTimings::default()
    };
    assert_eq!(aeneas_only.tool_and_kernel_cost_ms(), 80);

    // /proc/self/status parser + ResourceSnapshot
    let proc_sample = "Name:\tgateproof\nVmPeak:\t102400 kB\nVmHWM:\t65536 kB\nVmRSS:\t40000 kB\n";
    assert_eq!(parse_proc_status_vm_hwm_kib(proc_sample), Some(65536));
    assert_eq!(parse_proc_status_vm_hwm_kib("Name:\tfoo\n"), None);
    let snap = ResourceSnapshot::sample_current(Some(99_999));
    assert!(snap.peak_rss_kib.is_some());
    assert!(snap.peak_rss_kib.unwrap() >= 99_999);
    let snap_no_child = ResourceSnapshot::sample_current(None);
    assert_eq!(snap_no_child.peak_rss_kib, snap_no_child.self_vm_hwm_kib);

    // Metrics & hit rate
    assert_eq!(compute_hit_rate_bps(0, 0), 0);
    assert_eq!(compute_hit_rate_bps(3, 4), 7500);
    assert_eq!(compute_hit_rate_bps(10, 4), 10000);
    let metrics = IncrementalMetrics::from_input(IncrementalMetricsInput {
        temperature: CacheTemperature::Warm,
        timings,
        total_modules: 4,
        reused_modules: 3,
        reverified_modules: 1,
        total_theorems: 5,
        reverified_theorems: 2,
        fallback_reasons: vec![FallbackReason::CacheMissing],
        resources: snap,
    });
    assert_eq!(metrics.hit_rate_bps, 7500);
    assert_eq!(metrics.fallback_count, 1);

    // Benefit gate: never enable without proven equivalence
    let cfg = BenefitGateConfig::default();
    let good_trials = vec![
        PairedTimingTrial {
            case_id: "t1".into(),
            full_ms: 2000,
            incremental_ms: 1200,
            hit_rate_bps: 7500,
            fallback_count: 0,
        },
        PairedTimingTrial {
            case_id: "t2".into(),
            full_ms: 2100,
            incremental_ms: 1250,
            hit_rate_bps: 7500,
            fallback_count: 0,
        },
        PairedTimingTrial {
            case_id: "t3".into(),
            full_ms: 1900,
            incremental_ms: 1180,
            hit_rate_bps: 7500,
            fallback_count: 0,
        },
    ];
    let no_equiv = evaluate_incremental_benefit(false, &good_trials, &cfg);
    assert!(!no_equiv.enable_incremental);
    assert_eq!(no_equiv.effective_mode, IncrementalExecutionMode::FullGroup);

    let enabled = evaluate_incremental_benefit(true, &good_trials, &cfg);
    assert!(enabled.enable_incremental);
    assert_eq!(
        enabled.effective_mode,
        IncrementalExecutionMode::Incremental
    );
    assert_eq!(enabled.median_savings_ms, 800);

    // Too few trials, fallback, regression, and marginal savings all stay in full-group mode.
    assert!(!evaluate_incremental_benefit(true, &good_trials[..2], &cfg).enable_incremental);
    let mut with_fb = good_trials.clone();
    with_fb[0].fallback_count = 1;
    assert!(!evaluate_incremental_benefit(true, &with_fb, &cfg).enable_incremental);

    let mut with_reg = good_trials.clone();
    with_reg[1].incremental_ms = 2300;
    assert!(!evaluate_incremental_benefit(true, &with_reg, &cfg).enable_incremental);

    let marginal = vec![
        PairedTimingTrial {
            case_id: "m1".into(),
            full_ms: 1000,
            incremental_ms: 950,
            hit_rate_bps: 5000,
            fallback_count: 0,
        },
        PairedTimingTrial {
            case_id: "m2".into(),
            full_ms: 1000,
            incremental_ms: 960,
            hit_rate_bps: 5000,
            fallback_count: 0,
        },
        PairedTimingTrial {
            case_id: "m3".into(),
            full_ms: 1000,
            incremental_ms: 970,
            hit_rate_bps: 5000,
            fallback_count: 0,
        },
        PairedTimingTrial {
            case_id: "m4".into(),
            full_ms: 1000,
            incremental_ms: 965,
            hit_rate_bps: 5000,
            fallback_count: 0,
        },
    ];
    assert!(!evaluate_incremental_benefit(true, &marginal, &cfg).enable_incremental);
    assert!(!evaluate_incremental_benefit(true, &[], &cfg).enable_incremental);
}

#[test]
fn reuse_keys_invalidate_on_every_version_and_contract_dimension() {
    let base = sample_reuse_key_input();
    let base_key = base.compute_key().unwrap();
    assert_eq!(base_key.len(), 64);

    // Order-insensitive kernels & axioms
    let mut reordered = base.clone();
    reordered.environment.kernels.reverse();
    reordered.environment.allowed_axioms.reverse();
    assert_eq!(
        base.environment.compute_key().unwrap(),
        reordered.environment.compute_key().unwrap()
    );

    // Every critical dimension must change the computed reuse key.
    let mut mutations: Vec<IncrementalReuseKeyInput> = Vec::new();
    let mut m1 = base.clone();
    m1.environment.versions.translation_json_schema_version = "aeneas-translation-json/v2".into();
    mutations.push(m1);
    let mut m2 = base.clone();
    m2.environment.versions.locked_aeneas_version = "build-deadbeef".into();
    mutations.push(m2);
    let mut m3 = base.clone();
    m3.environment.versions.branch_path_signature_version = "branch-path-sig/v2".into();
    mutations.push(m3);
    let mut m4 = base.clone();
    m4.environment.versions.module_layout_version = "lean-submodule-layout/v2".into();
    mutations.push(m4);
    let mut m5 = base.clone();
    m5.translation_json_sha256 = "cd".repeat(32);
    mutations.push(m5);
    let mut m6 = base.clone();
    m6.extract_cache_key = "12".repeat(32);
    mutations.push(m6);
    let mut m7 = base.clone();
    m7.model_cache_key = "34".repeat(32);
    mutations.push(m7);
    let mut m8 = base.clone();
    m8.environment.mode = VerificationMode::Strict;
    m8.environment.kernels = expected_kernels_for_mode(VerificationMode::Strict);
    mutations.push(m8);
    let mut m9 = base.clone();
    m9.environment.runtime_profile = RuntimeProfile::MinimalPrelude;
    mutations.push(m9);
    let mut m10 = base.clone();
    m10.environment.compile_options.keep_trait_impls = true;
    mutations.push(m10);

    for (idx, mutated) in mutations.iter().enumerate() {
        assert_ne!(
            mutated.compute_key().unwrap(),
            base_key,
            "mutation #{idx} failed to invalidate reuse key"
        );
    }

    // Reject missing bindings and bad schema fail-closed.
    let mut bad_schema = base.clone();
    bad_schema.schema = "bad/v0".into();
    assert_eq!(
        bad_schema.compute_key().unwrap_err().reason,
        FallbackReason::VersionMismatch
    );
    let mut empty_aeneas = base.clone();
    empty_aeneas.environment.versions.locked_aeneas_version = "  ".into();
    assert_eq!(
        empty_aeneas.compute_key().unwrap_err().reason,
        FallbackReason::MissingKeyBinding
    );
    let mut empty_kernels = base.clone();
    empty_kernels.environment.kernels.clear();
    assert_eq!(
        empty_kernels.compute_key().unwrap_err().reason,
        FallbackReason::MissingKeyBinding
    );
    let mut empty_tjson = base.clone();
    empty_tjson.translation_json_sha256.clear();
    assert_eq!(
        empty_tjson.compute_key().unwrap_err().reason,
        FallbackReason::MissingKeyBinding
    );

    // Module artifact key binds imported olean digests & rejects bad schema.
    let mod_key_in = ModuleArtifactKeyInput {
        schema: INCREMENTAL_MODULE_CACHE_SCHEMA.into(),
        environment_key_sha256: base.environment.compute_key().unwrap(),
        contract_sha256: base.contract_sha256.clone(),
        module_name: "Solution.Guarded".into(),
        module_source_sha256: "src-1".into(),
        imported_artifact_sha256s: BTreeMap::from([
            ("Model".into(), "m-sha".into()),
            ("Solution.Leaf".into(), "l-sha".into()),
        ]),
    };
    let mk1 = mod_key_in.compute_key().unwrap();
    let mut mod_key_changed = mod_key_in.clone();
    mod_key_changed
        .imported_artifact_sha256s
        .insert("Solution.Leaf".into(), "l-sha-2".into());
    assert_ne!(mk1, mod_key_changed.compute_key().unwrap());

    let mut bad_mod_schema = mod_key_in;
    bad_mod_schema.schema = "wrong".into();
    assert_eq!(
        bad_mod_schema.compute_key().unwrap_err().reason,
        FallbackReason::VersionMismatch
    );
    assert_eq!(
        expected_kernels_for_mode(VerificationMode::Lightweight),
        vec!["lean_diagnostic"]
    );
}

#[test]
fn bidirectional_graph_reverse_closure_covers_all_eight_edit_scenarios() {
    let base = build_three_layer_graph();

    // 1. Leaf-only edit -> affects Leaf, Guarded, Entry; Other & Shared stay reusable!
    let mut leaf_edit = base.clone();
    leaf_edit.nodes.get_mut("fn:leaf").unwrap().content_sha256 = "leaf-v2".into();
    let imp = compute_bidirectional_impact(&base, &leaf_edit).unwrap();
    assert!(imp.affected_modules.contains("Solution.Leaf"));
    assert!(imp.affected_modules.contains("Solution.Guarded"));
    assert!(imp.affected_modules.contains("Solution.Entry"));
    assert!(imp.reusable_modules.contains("Solution.Shared"));
    assert!(imp.reusable_modules.contains("Solution.Other"));
    assert!(imp.affected_theorems.contains("thm:leaf_spec"));
    assert!(imp.affected_theorems.contains("thm:guarded_spec"));
    assert!(imp.affected_theorems.contains("thm:entry_spec"));
    assert!(!imp.affected_theorems.contains("thm:other_spec"));

    // 2. Caller-only edit (`fn:entry`) -> ONLY Solution.Entry affected; Leaf/Guarded/Shared/Other reusable!
    let mut caller_edit = base.clone();
    caller_edit
        .nodes
        .get_mut("fn:entry")
        .unwrap()
        .content_sha256 = "entry-v2".into();
    let imp = compute_bidirectional_impact(&base, &caller_edit).unwrap();
    assert_eq!(
        imp.affected_modules,
        BTreeSet::from(["Solution.Entry".into()])
    );
    assert!(imp.reusable_modules.contains("Solution.Leaf"));
    assert!(imp.reusable_modules.contains("Solution.Guarded"));
    assert!(imp.reusable_modules.contains("Solution.Shared"));
    assert!(imp.reusable_modules.contains("Solution.Other"));

    // 3. Shared-lemma edit -> affects Shared + Leaf + Guarded + Entry; Other stays reusable!
    let mut lemma_edit = base.clone();
    lemma_edit
        .nodes
        .get_mut("lemma:shared_bounds")
        .unwrap()
        .content_sha256 = "lemma-v2".into();
    let imp = compute_bidirectional_impact(&base, &lemma_edit).unwrap();
    assert!(imp.affected_modules.contains("Solution.Shared"));
    assert!(imp.affected_modules.contains("Solution.Leaf"));
    assert!(imp.affected_modules.contains("Solution.Guarded"));
    assert!(imp.affected_modules.contains("Solution.Entry"));
    assert!(imp.reusable_modules.contains("Solution.Other"));

    // 4. Unrelated group edit (`fn:other`) -> ONLY Solution.Other affected; entire Group A reusable!
    let mut other_edit = base.clone();
    other_edit.nodes.get_mut("fn:other").unwrap().content_sha256 = "other-v2".into();
    let imp = compute_bidirectional_impact(&base, &other_edit).unwrap();
    assert_eq!(
        imp.affected_modules,
        BTreeSet::from(["Solution.Other".into()])
    );
    assert!(imp.reusable_modules.contains("Solution.Shared"));
    assert!(imp.reusable_modules.contains("Solution.Leaf"));
    assert!(imp.reusable_modules.contains("Solution.Guarded"));
    assert!(imp.reusable_modules.contains("Solution.Entry"));

    // 5. Add callsite edge (new unregistered call in `fn:guarded` -> `fn:leaf`) -> Guarded & Entry affected!
    let mut added_call = base.clone();
    added_call.insert_node(node(
        "cs:guarded->leaf#1",
        DepNodeKind::Callsite,
        "cs-gl-extra",
        Some("Solution.Guarded"),
        Some("group_a"),
    ));
    added_call.add_edge("cs:guarded->leaf#1", "fn:leaf", DepEdgeKind::Calls);
    added_call.add_edge("fn:guarded", "cs:guarded->leaf#1", DepEdgeKind::Calls);
    let imp = compute_bidirectional_impact(&base, &added_call).unwrap();
    assert!(imp.affected_modules.contains("Solution.Guarded"));
    assert!(imp.affected_modules.contains("Solution.Entry"));
    assert!(imp.reusable_modules.contains("Solution.Other"));

    // 6. Delete edge (remove `cs:entry->guarded#0 -> fn:guarded` and callsite) -> baseline reverse closure catches Entry!
    let mut deleted_edge = base.clone();
    deleted_edge
        .edges
        .retain(|e| e.from != "cs:entry->guarded#0" && e.to != "cs:entry->guarded#0");
    deleted_edge.nodes.remove("cs:entry->guarded#0");
    let imp = compute_bidirectional_impact(&base, &deleted_edge).unwrap();
    assert!(imp.affected_modules.contains("Solution.Entry"));
    assert!(imp.affected_theorems.contains("thm:entry_spec"));

    // 7. Move theorem from `Solution.Guarded` to `Solution.Entry` -> BOTH old and new modules affected!
    let mut moved = base.clone();
    moved.nodes.get_mut("thm:guarded_spec").unwrap().module_name = Some("Solution.Entry".into());
    let imp = compute_bidirectional_impact(&base, &moved).unwrap();
    assert!(imp.affected_modules.contains("Solution.Guarded"));
    assert!(imp.affected_modules.contains("Solution.Entry"));

    // 8. Rename function `fn:leaf` -> `fn:leaf_v2` -> old dependents (baseline) & new dependents (candidate) affected!
    let mut renamed = base.clone();
    let old_leaf = renamed.nodes.remove("fn:leaf").unwrap();
    renamed.insert_node(DepNode {
        id: "fn:leaf_v2".into(),
        ..old_leaf
    });
    let rewritten_edges: BTreeSet<DepEdge> = renamed
        .edges
        .iter()
        .map(|e| DepEdge {
            from: if e.from == "fn:leaf" {
                "fn:leaf_v2".into()
            } else {
                e.from.clone()
            },
            to: if e.to == "fn:leaf" {
                "fn:leaf_v2".into()
            } else {
                e.to.clone()
            },
            kind: e.kind,
        })
        .collect();
    renamed.edges = rewritten_edges;
    let imp = compute_bidirectional_impact(&base, &renamed).unwrap();
    assert!(imp.affected_modules.contains("Solution.Leaf"));
    assert!(imp.affected_modules.contains("Solution.Guarded"));
    assert!(imp.affected_modules.contains("Solution.Entry"));

    // 9. Runtime dependency change -> invalidates Model and EVERY module across ALL groups!
    let mut rt_change = base.clone();
    rt_change
        .nodes
        .get_mut("runtime:aeneas_core")
        .unwrap()
        .content_sha256 = "rt-v2".into();
    let imp = compute_bidirectional_impact(&base, &rt_change).unwrap();
    assert!(imp.reusable_modules.is_empty());
    assert_eq!(imp.affected_modules.len(), 5);
}

#[test]
fn graph_validation_and_topo_sort_fail_closed_on_incomplete_dangling_cyclic_or_migrated() {
    let base = build_three_layer_graph();
    let topo = base.topo_sort_lean_modules().unwrap();
    let pos = |m: &str| topo.iter().position(|x| x == m).unwrap();
    assert!(pos("Solution.Shared") < pos("Solution.Leaf"));
    assert!(pos("Solution.Leaf") < pos("Solution.Guarded"));
    assert!(pos("Solution.Guarded") < pos("Solution.Entry"));

    // Unknown dependencies -> UnknownDependencies
    let mut incomplete = base.clone();
    incomplete.graph_complete = false;
    incomplete.unknown_dependencies.push("dyn_fn_ptr".into());
    assert_eq!(
        compute_bidirectional_impact(&base, &incomplete)
            .unwrap_err()
            .reason,
        FallbackReason::UnknownDependencies
    );

    // Dangling edge -> UnknownDependencies
    let mut dangling = base.clone();
    dangling.add_edge("thm:entry_spec", "fn:ghost", DepEdgeKind::Obligates);
    assert_eq!(
        dangling.validate("cand").unwrap_err().reason,
        FallbackReason::UnknownDependencies
    );

    // Empty content digest -> UnknownDependencies
    let mut empty_sha = base.clone();
    empty_sha.nodes.get_mut("fn:leaf").unwrap().content_sha256 = "".into();
    assert_eq!(
        empty_sha.validate("cand").unwrap_err().reason,
        FallbackReason::UnknownDependencies
    );

    // Schema mismatch -> BaselineMigration
    let mut old_schema = base.clone();
    old_schema.schema = "gateprobes-dep-graph/v0".into();
    assert_eq!(
        old_schema.validate("baseline").unwrap_err().reason,
        FallbackReason::BaselineMigration
    );

    // Cyclic Lean module imports -> UnknownDependencies
    let mut cyclic = base.clone();
    cyclic.add_edge(
        "Solution.Shared",
        "Solution.Entry",
        DepEdgeKind::ImportsModule,
    );
    assert_eq!(
        cyclic.topo_sort_lean_modules().unwrap_err().reason,
        FallbackReason::UnknownDependencies
    );
}

#[test]
fn incremental_store_and_planner_reuse_oleans_and_fallback_fail_closed() {
    let dir = tempdir().unwrap();
    let store = IncrementalArtifactStore::new(&dir.path().join("cache"));
    let build_src = dir.path().join("build_src");
    let restore_dst = dir.path().join("restore_dst");
    fs::create_dir_all(build_src.join("out/Solution")).unwrap();
    fs::create_dir_all(&restore_dst).unwrap();

    let base_graph = build_three_layer_graph();
    let group_key = sha256_bytes(b"group_a_v1");
    store
        .store_baseline_graph(&group_key, "group_a", &base_graph)
        .unwrap();
    // Concurrent winner path on baseline graph store
    store
        .store_baseline_graph(&group_key, "group_a", &base_graph)
        .unwrap();
    let loaded_graph = store.load_baseline_graph(&group_key).unwrap().unwrap();
    assert_eq!(loaded_graph, base_graph);

    // Populate verified .olean + .ilean for unchanged modules in topological order.
    let reuse_key_in = sample_reuse_key_input();
    let env_key = reuse_key_in.environment.compute_key().unwrap();
    let modules = sample_submodules();
    let mut known = BTreeMap::from([("Model".to_string(), "model-olean-sha".to_string())]);
    for spec in &modules {
        let rel = &spec.olean_rel_path;
        let full = build_src.join(rel);
        let bytes = format!("olean-bytes-{}", spec.module_name).into_bytes();
        fs::write(&full, &bytes).unwrap();
        let ilean_path = build_src.join(rel.replace(".olean", ".ilean"));
        fs::write(&ilean_path, b"ilean-sidecar").unwrap();

        let imp_map: BTreeMap<String, String> = spec
            .imports
            .iter()
            .map(|i| (i.clone(), known.get(i).unwrap().clone()))
            .collect();
        let key = ModuleArtifactKeyInput {
            schema: INCREMENTAL_MODULE_CACHE_SCHEMA.into(),
            environment_key_sha256: env_key.clone(),
            contract_sha256: reuse_key_in.contract_sha256.clone(),
            module_name: spec.module_name.clone(),
            module_source_sha256: spec.source_sha256.clone(),
            imported_artifact_sha256s: imp_map,
        }
        .compute_key()
        .unwrap();
        let pub_res = store.store_module(&key, &spec.module_name, rel, &build_src);
        assert!(matches!(
            pub_res,
            ModuleStorePublish::Published { verified_files: 2 }
        ));
        // Second publish exercises VerifiedConcurrentWinner
        let pub_win = store.store_module(&key, &spec.module_name, rel, &build_src);
        assert!(matches!(
            pub_win,
            ModuleStorePublish::VerifiedConcurrentWinner { verified_files: 2 }
        ));
        known.insert(spec.module_name.clone(), sha256_bytes(&bytes));
    }

    // Caller-only edit (`fn:entry`): Shared, Leaf, Guarded, Other MUST be reused; Entry compiled fresh!
    let mut cand_graph = base_graph.clone();
    cand_graph.nodes.get_mut("fn:entry").unwrap().content_sha256 = "entry-v2".into();
    let base_imports = BTreeMap::from([("Model".to_string(), "model-olean-sha".to_string())]);
    let req = IncrementalPlanRequest {
        requested_mode: IncrementalExecutionMode::Incremental,
        reuse_key_input: &reuse_key_in,
        baseline_graph: Some(&base_graph),
        candidate_graph: &cand_graph,
        modules: &modules,
        base_import_digests: &base_imports,
        store: Some(&store),
        restore_dest_root: Some(&restore_dst),
    };
    let plan = plan_incremental_verification(&req);
    assert_eq!(plan.effective_mode, IncrementalExecutionMode::Incremental);
    assert!(plan.reused_modules.contains("Solution.Shared"));
    assert!(plan.reused_modules.contains("Solution.Leaf"));
    assert!(plan.reused_modules.contains("Solution.Guarded"));
    assert!(plan.reused_modules.contains("Solution.Other"));
    assert_eq!(
        plan.reverified_modules,
        BTreeSet::from(["Solution.Entry".into()])
    );
    assert!(plan.regenerate_full_callsite_inventory);
    assert!(plan.run_live_kernels);
    assert!(plan.issue_independent_receipt);
    assert!(!plan.verdicts_cached);
    assert!(restore_dst.join("out/Solution/Leaf.olean").is_file());
    assert!(restore_dst.join("out/Solution/Guarded.ilean").is_file());

    // Forced full-group mode compiles all 5 modules fresh.
    let mut full_req = req.clone();
    full_req.requested_mode = IncrementalExecutionMode::FullGroup;
    let full_plan = plan_incremental_verification(&full_req);
    assert_eq!(
        full_plan.effective_mode,
        IncrementalExecutionMode::FullGroup
    );
    assert!(full_plan.reused_modules.is_empty());
    assert_eq!(full_plan.reverified_modules.len(), 5);
    assert_eq!(
        full_plan.fallback_events[0].reason,
        FallbackReason::ForcedFullGroup
    );

    // Missing baseline graph -> BaselineMigration fallback.
    let mut no_base_req = req.clone();
    no_base_req.baseline_graph = None;
    let no_base_plan = plan_incremental_verification(&no_base_req);
    assert_eq!(
        no_base_plan.effective_mode,
        IncrementalExecutionMode::FullGroup
    );
    assert_eq!(
        no_base_plan.fallback_events[0].reason,
        FallbackReason::BaselineMigration
    );

    // Version upgrade (`branch_path_signature_version`) -> VersionMismatch fallback.
    let mut upgraded_key = reuse_key_in.clone();
    upgraded_key
        .environment
        .versions
        .branch_path_signature_version = "branch-path-sig/v2".into();
    let mut ver_req = req.clone();
    ver_req.reuse_key_input = &upgraded_key;
    let ver_plan = plan_incremental_verification(&ver_req);
    assert_eq!(ver_plan.effective_mode, IncrementalExecutionMode::FullGroup);
    assert_eq!(
        ver_plan.fallback_events[0].reason,
        FallbackReason::VersionMismatch
    );

    // Tamper cached `.olean` -> CacheCorrupted triggers full-group fallback!
    let shared_key = ModuleArtifactKeyInput {
        schema: INCREMENTAL_MODULE_CACHE_SCHEMA.into(),
        environment_key_sha256: env_key.clone(),
        contract_sha256: reuse_key_in.contract_sha256.clone(),
        module_name: "Solution.Shared".into(),
        module_source_sha256: "s1".into(),
        imported_artifact_sha256s: base_imports.clone(),
    }
    .compute_key()
    .unwrap();
    let cached_shared_olean = dir
        .path()
        .join("cache/incremental/modules/v1")
        .join(&shared_key)
        .join("payload/out/Solution/Shared.olean");
    fs::write(&cached_shared_olean, b"tampered-bytes").unwrap();
    let tamper_plan = plan_incremental_verification(&req);
    assert_eq!(
        tamper_plan.effective_mode,
        IncrementalExecutionMode::FullGroup
    );
    assert_eq!(
        tamper_plan.fallback_events[0].reason,
        FallbackReason::CacheCorrupted
    );

    // Interrupted concurrent write (missing sidecar) -> ConcurrentWriteInterrupted fallback!
    let sidecar_path = dir
        .path()
        .join("cache/incremental/modules/v1")
        .join(&shared_key)
        .join("entry.json.sha256");
    fs::remove_file(&sidecar_path).unwrap();
    let interrupted_plan = plan_incremental_verification(&req);
    assert_eq!(
        interrupted_plan.effective_mode,
        IncrementalExecutionMode::FullGroup
    );
    assert_eq!(
        interrupted_plan.fallback_events[0].reason,
        FallbackReason::ConcurrentWriteInterrupted
    );

    // Store edge cases: invalid hex key, invalid rel path, missing store, cache miss, missing graph
    assert!(matches!(
        store.lookup_module("not-hex", "M", "out/M.olean", &restore_dst),
        ModuleStoreLookup::Fallback(_)
    ));
    assert!(matches!(
        store.store_module(&"00".repeat(32), "M", "../escape.olean", &build_src),
        ModuleStorePublish::Fallback(_)
    ));
    assert!(matches!(
        store.lookup_module(&"99".repeat(32), "M", "out/M.olean", &restore_dst),
        ModuleStoreLookup::Miss
    ));
    assert_eq!(store.load_baseline_graph(&"88".repeat(32)).unwrap(), None);

    let mut no_store_req = req.clone();
    no_store_req.store = None;
    let no_store_plan = plan_incremental_verification(&no_store_req);
    assert_eq!(
        no_store_plan.effective_mode,
        IncrementalExecutionMode::FullGroup
    );
    assert!(!no_store_plan.fallback_events.is_empty());

    // Report helpers
    let report = IncrementalReport {
        schema: INCREMENTAL_REPORT_SCHEMA.into(),
        requested_mode: IncrementalExecutionMode::Incremental,
        effective_mode: IncrementalExecutionMode::FullGroup,
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::AeneasCore,
        verdicts_cached: false,
        full_callsite_inventory_regenerated: true,
        independent_receipt_issued: true,
        reuse_key_sha256: Some("aa".repeat(32)),
        environment_key_sha256: Some("bb".repeat(32)),
        translation_json_schema_version: DEFAULT_TRANSLATION_JSON_SCHEMA_VERSION.into(),
        locked_aeneas_version: "build-cfd79c8".into(),
        branch_path_signature_version: DEFAULT_BRANCH_PATH_SIGNATURE_VERSION.into(),
        module_layout_version: DEFAULT_MODULE_LAYOUT_VERSION.into(),
        reused_modules: BTreeSet::new(),
        reverified_modules: BTreeSet::from(["Solution.Entry".into()]),
        affected_theorems: BTreeSet::from(["thm:entry_spec".into()]),
        fallback_events: vec![FallbackEvent::new(FallbackReason::CacheCorrupted, "tamper")],
        metrics: IncrementalMetrics::default(),
        receipt: None,
    };
    assert!(report.fell_back_to_full());
    assert_eq!(report.fallback_count(), 1);
    assert_eq!(FallbackReason::CacheCorrupted.as_str(), "cache_corrupted");
    assert_eq!(
        FallbackReason::ForcedFullGroup.as_str(),
        "forced_full_group"
    );
    assert_eq!(
        FallbackReason::UnknownDependencies.as_str(),
        "unknown_dependencies"
    );
    assert_eq!(
        FallbackReason::BaselineMigration.as_str(),
        "baseline_migration"
    );
    assert_eq!(FallbackReason::VersionMismatch.as_str(), "version_mismatch");
    assert_eq!(
        FallbackReason::MissingKeyBinding.as_str(),
        "missing_key_binding"
    );
    assert_eq!(FallbackReason::CacheMissing.as_str(), "cache_missing");
    assert_eq!(
        FallbackReason::ConcurrentWriteInterrupted.as_str(),
        "concurrent_write_interrupted"
    );
    assert_eq!(
        FallbackReason::UnprovenEquivalencePath.as_str(),
        "unproven_equivalence_path"
    );
    assert_eq!(
        FallbackReason::NoStableBenefit.as_str(),
        "no_stable_benefit"
    );
}

#[test]
fn candidate_receipt_forbids_stale_reuse_and_unexecuted_kernels() {
    let base_input = CandidateReceiptInput {
        execution_mode: IncrementalExecutionMode::Incremental,
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::AeneasCore,
        passed: true,
        candidate_input_closure_sha256: "in-1".into(),
        contract_sha256: "ct-1".into(),
        baseline_contract_sha256: Some("ct-0".into()),
        model_lean_sha256: "ml-1".into(),
        translation_json_sha256: "tj-1".into(),
        callsite_inventory_sha256: "ci-1".into(),
        dependency_graph_sha256: "dg-1".into(),
        reuse_key_sha256: "rk-1".into(),
        versions: sample_versions(),
        lean_kernel_ran: true,
        lean_kernel_accepted: true,
        nanoda_kernel_ran: true,
        nanoda_kernel_accepted: Some(true),
        reused_modules: BTreeSet::from(["Solution.Leaf".into()]),
        reverified_modules: BTreeSet::from(["Solution.Entry".into()]),
        fallback_reasons: Vec::new(),
    };
    let receipt = mint_candidate_receipt(base_input.clone());
    assert!(receipt.passed);
    assert!(!receipt.verdicts_cached);
    assert!(receipt.full_callsite_inventory_regenerated);

    let expected = ReceiptExpectedBindings {
        mode: VerificationMode::Critical,
        candidate_input_closure_sha256: "in-1",
        contract_sha256: "ct-1",
        model_lean_sha256: "ml-1",
        translation_json_sha256: "tj-1",
        callsite_inventory_sha256: "ci-1",
    };
    assert!(verify_candidate_receipt(&receipt, &expected).is_ok());

    // Unexecuted nanoda in Critical mode forces passed = false on mint!
    let mut no_nanoda = base_input.clone();
    no_nanoda.nanoda_kernel_ran = false;
    no_nanoda.nanoda_kernel_accepted = Some(false);
    let r_no_nanoda = mint_candidate_receipt(no_nanoda);
    assert!(!r_no_nanoda.passed);

    // Strict mode only requires Lean kernel; Lightweight is diagnostic-only.
    let mut strict_in = base_input.clone();
    strict_in.mode = VerificationMode::Strict;
    strict_in.nanoda_kernel_ran = false;
    strict_in.nanoda_kernel_accepted = None;
    assert!(mint_candidate_receipt(strict_in).passed);
    let mut lw_in = base_input;
    lw_in.mode = VerificationMode::Lightweight;
    lw_in.lean_kernel_ran = false;
    lw_in.lean_kernel_accepted = false;
    assert!(mint_candidate_receipt(lw_in).passed);

    // Tampered receipt checks: cached verdict, stale candidate digest, unexecuted accepted kernel, bad schema, bad digest.
    let mut tampered = receipt.clone();
    tampered.verdicts_cached = true;
    tampered.full_callsite_inventory_regenerated = false;
    tampered.schema = "old/v0".into();
    tampered.lean_kernel_ran = false;
    tampered.candidate_input_closure_sha256 = "stale-candidate".into();
    let errs = verify_candidate_receipt(&tampered, &expected).unwrap_err();
    assert!(errs.iter().any(|e| e.contains("verdicts_cached")));
    assert!(errs.iter().any(|e| e.contains("callsite inventory")));
    assert!(errs.iter().any(|e| e.contains("unexecuted kernel")));
    assert!(errs.iter().any(|e| e.contains("stale or mismatched")));
    assert!(errs.iter().any(|e| e.contains("receipt_sha256 mismatch")));
}

fn make_snapshot(
    case_id: &str,
    passed: bool,
    reason: Option<&str>,
    receipt: &str,
) -> EquivalenceSnapshot {
    let mut entry_properties = BTreeMap::new();
    entry_properties.insert(
        "entry_spec".into(),
        EntryPropertyVerdict {
            theorem: "entry_spec".into(),
            verified: passed,
            status: if passed {
                "verified"
            } else {
                "primary_failure"
            }
            .into(),
            axioms: BTreeSet::from(["propext".into(), "Classical.choice".into()]),
            forbidden_axioms: BTreeSet::new(),
        },
    );
    let mut callsite_obligations = BTreeMap::new();
    callsite_obligations.insert(
        "ob_entry_within_0".into(),
        CallsiteObligationVerdict {
            obligation_id: "ob_entry_within_0".into(),
            caller_def_path: "crate::entry".into(),
            callee_def_path: "crate::within".into(),
            branch_path_signature: "if[0]:then".into(),
            ordinal_in_branch: 0,
            arg_role_passed: passed,
            precondition_passed: passed,
            status: if passed {
                "verified"
            } else {
                "primary_failure"
            }
            .into(),
            reason: reason.map(str::to_string),
        },
    );
    let mut reasons = BTreeSet::new();
    if let Some(r) = reason {
        reasons.insert(r.to_string());
    }
    EquivalenceSnapshot {
        case_id: case_id.into(),
        passed,
        entry_properties,
        callsite_obligations,
        pass_and_reject_reasons: reasons,
        pending_obligations: BTreeSet::new(),
        evidence: EvidenceSourceSummary {
            model_lean_sha256: "m-sha".into(),
            translation_json_sha256: "t-sha".into(),
            callsite_inventory_sha256: "c-sha".into(),
            lean_kernel_ran: passed,
            lean_kernel_accepted: passed,
            nanoda_kernel_ran: passed,
            nanoda_kernel_accepted: Some(passed),
            verdicts_cached: false,
            full_callsite_inventory_regenerated: true,
            candidate_receipt_sha256: receipt.into(),
            baseline_receipt_sha256: Some("baseline-receipt".into()),
        },
    }
}

#[test]
fn equivalence_verifier_detects_all_divergences_and_summarizes_matrix() {
    // Positive & negative cases (arg swap, unregistered call, early return, invalidated proof) match forced-full.
    let cases = [
        ("pos_caller_only", true, None, false, 1800, 950, 7500),
        ("pos_unrelated_group", true, None, false, 1750, 900, 8000),
        ("pos_warm_repeat", true, None, false, 1900, 980, 10000),
        (
            "neg_arg_swap",
            false,
            Some("arg_role_mismatch:end_vs_available"),
            true,
            1600,
            1000,
            6000,
        ),
        (
            "neg_unregistered_call",
            false,
            Some("unregistered_callsite"),
            true,
            1500,
            950,
            6000,
        ),
        (
            "neg_early_return",
            false,
            Some("early_return_obligation_failed"),
            true,
            1550,
            920,
            6000,
        ),
        (
            "neg_invalidated_proof",
            false,
            Some("primary_failure:entry_spec"),
            true,
            1650,
            990,
            6000,
        ),
    ];

    let mut rows = Vec::new();
    for (id, passed, reason, is_neg, full_ms, inc_ms, hit_bps) in cases {
        let full = make_snapshot(id, passed, reason, &format!("full-{id}"));
        let inc = make_snapshot(id, passed, reason, &format!("inc-{id}"));
        let verdict = compare_full_vs_incremental(&full, &inc);
        assert!(
            verdict.equivalent,
            "case {id} failed: {:?}",
            verdict.mismatches
        );
        rows.push(EquivalenceMatrixRow {
            case_id: id.into(),
            is_negative_case: is_neg,
            verdict,
            full_ms,
            incremental_ms: inc_ms,
            hit_rate_bps: hit_bps,
            peak_rss_kib: Some(64_000),
            fallback_count: 0,
        });
    }
    let summary = summarize_equivalence_matrix(&rows, &BenefitGateConfig::default());
    assert!(summary.all_equivalent);
    assert_eq!(summary.total_cases, 7);
    assert_eq!(summary.mismatch_cases, 0);
    assert!(summary.benefit_decision.enable_incremental);
    assert_eq!(summary.max_peak_rss_kib, Some(64_000));

    // Deliberate divergence checks across EVERY dimension!
    let full = make_snapshot("div", false, Some("arg_role_mismatch"), "full-r");
    let mut bad_inc = make_snapshot("div", true, None, "baseline-receipt");
    bad_inc.entry_properties.clear();
    bad_inc.callsite_obligations.clear();
    bad_inc.pending_obligations.insert("unmapped::foo".into());
    bad_inc.evidence.model_lean_sha256 = "different-model".into();
    bad_inc.evidence.translation_json_sha256 = "different-tj".into();
    bad_inc.evidence.callsite_inventory_sha256 = "different-ci".into();
    bad_inc.evidence.verdicts_cached = true;
    bad_inc.evidence.full_callsite_inventory_regenerated = false;

    let div = compare_full_vs_incremental(&full, &bad_inc);
    assert!(!div.equivalent);
    let dims: BTreeSet<&str> = div
        .mismatches
        .iter()
        .map(|m| m.dimension.as_str())
        .collect();
    assert!(dims.contains("passed"));
    assert!(dims.contains("entry_properties"));
    assert!(dims.contains("callsite_obligations"));
    assert!(dims.contains("pass_and_reject_reasons"));
    assert!(dims.contains("pending_obligations"));
    assert!(dims.contains("evidence_sources"));
    assert!(div
        .mismatches
        .iter()
        .any(|m| m.detail.contains("reused baseline candidate receipt")));

    // Cover value-diverged and extra-key arms in compare_keyed_entry.
    let mut diverged_val = make_snapshot("div2", true, None, "inc-r2");
    diverged_val.entry_properties.insert(
        "extra_thm".into(),
        EntryPropertyVerdict {
            theorem: "extra_thm".into(),
            verified: true,
            status: "verified".into(),
            axioms: BTreeSet::new(),
            forbidden_axioms: BTreeSet::new(),
        },
    );
    diverged_val
        .entry_properties
        .get_mut("entry_spec")
        .unwrap()
        .status = "blocked_by_dependency".into();
    diverged_val
        .callsite_obligations
        .get_mut("ob_entry_within_0")
        .unwrap()
        .arg_role_passed = false;
    let ref_pos = make_snapshot("div2", true, None, "full-r2");
    let div2 = compare_full_vs_incremental(&ref_pos, &diverged_val);
    assert!(!div2.equivalent);
    assert!(div2
        .mismatches
        .iter()
        .any(|m| m.detail.contains("unexpected theorem")));
    assert!(div2
        .mismatches
        .iter()
        .any(|m| m.detail.contains("theorem `entry_spec` diverged")));
    assert!(div2
        .mismatches
        .iter()
        .any(|m| m.detail.contains("obligation `ob_entry_within_0` diverged")));
}

#[cfg(unix)]
#[test]
fn store_rejects_symlinks_non_olean_and_file_instead_of_dir() {
    let dir = tempdir().unwrap();
    let fake_root_file = dir.path().join("not_a_dir");
    fs::write(&fake_root_file, b"file").unwrap();
    let bad_store = IncrementalArtifactStore::new(&fake_root_file);
    let g = build_three_layer_graph();
    let k = sha256_bytes(b"k");
    assert_eq!(
        bad_store
            .store_baseline_graph(&k, "g", &g)
            .unwrap_err()
            .reason,
        FallbackReason::CacheCorrupted
    );

    let store = IncrementalArtifactStore::new(&dir.path().join("cache2"));
    let src = dir.path().join("src2");
    fs::create_dir_all(src.join("out")).unwrap();
    fs::write(src.join("out/NotOlean.txt"), b"hi").unwrap();
    assert!(matches!(
        store.store_module(&k, "M", "out/NotOlean.txt", &src),
        ModuleStorePublish::Fallback(FallbackEvent {
            reason: FallbackReason::CacheCorrupted,
            ..
        })
    ));

    // Store a valid module, then inject a symlink into payload and verify fail-closed fallback.
    fs::write(src.join("out/M.olean"), b"valid-olean").unwrap();
    assert!(matches!(
        store.store_module(&k, "M", "out/M.olean", &src),
        ModuleStorePublish::Published { verified_files: 1 }
    ));
    let payload_link = dir
        .path()
        .join("cache2/incremental/modules/v1")
        .join(&k)
        .join("payload/out/evil.link");
    std::os::unix::fs::symlink(src.join("out/M.olean"), &payload_link).unwrap();
    let dst = dir.path().join("dst2");
    assert!(matches!(
        store.lookup_module(&k, "M", "out/M.olean", &dst),
        ModuleStoreLookup::Fallback(FallbackEvent {
            reason: FallbackReason::CacheCorrupted,
            ..
        })
    ));

    // Inject a symlink at entry root and verify reject_symlink_entry catches it.
    fs::remove_file(&payload_link).unwrap();
    let root_link = dir
        .path()
        .join("cache2/incremental/modules/v1")
        .join(&k)
        .join("extra_link");
    std::os::unix::fs::symlink(src.join("out/M.olean"), &root_link).unwrap();
    assert!(matches!(
        store.lookup_module(&k, "M", "out/M.olean", &dst),
        ModuleStoreLookup::Fallback(FallbackEvent {
            reason: FallbackReason::CacheCorrupted,
            ..
        })
    ));
}

#[test]
fn adapter_builds_graph_specs_keys_timings_and_equivalence_snapshot_from_callsite() {
    use crate::callsite::{
        build_callsite_inventory, llbc_walk::walk_llbc_value, parse_translation_json,
        plan_lean_submodule_layout, CallsiteInventoryInput,
    };
    use crate::contract::load_formal_contract;
    use crate::extract::ExtractedLeanDecl;
    use std::time::{Duration, SystemTime};

    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("proofs")).unwrap();
    fs::write(dir.path().join("proofs/Helper.lean"), "def h := 1\n").unwrap();
    fs::write(
        dir.path().join("proofs/Leaf.lean"),
        "theorem leaf_t : True := trivial\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("proofs/Entry.lean"),
        "theorem entry_t : True := trivial\n",
    )
    .unwrap();
    let contract_path = dir.path().join("proofs/formal-contract.toml");
    fs::write(
        &contract_path,
        r#"version = 1
mode = "critical"
[crate]
manifest = "Cargo.toml"
[lean]
helpers = ["proofs/Helper.lean"]
[runtime]
profile = "minimal_prelude"
aeneas_version = "build-cfd79c8"
[callsite_policy]
enabled = true
submodule_layout = true
entries = ["demo::entry"]
[[spec_modules]]
name = "Leaf"
file = "proofs/Leaf.lean"
imports = []
functions = ["demo::leaf"]
theorems = ["leaf_t"]
[[spec_modules]]
name = "Entry"
file = "proofs/Entry.lean"
imports = ["Leaf"]
functions = ["demo::entry"]
theorems = ["entry_t"]
[[theorems]]
name = "leaf_t"
statement = "theorem leaf_t : True"
[[theorems]]
name = "entry_t"
statement = "theorem entry_t : True"
[[obligations]]
function = "demo::leaf"
theorems = ["leaf_t"]
[[obligations]]
function = "demo::entry"
theorems = ["entry_t"]
"#,
    )
    .unwrap();
    let contract = load_formal_contract(&contract_path).unwrap();

    let llbc_val = serde_json::json!({
        "charon_version": "0.1.333",
        "has_errors": false,
        "translated": {
            "crate_name": "demo",
            "files": [],
            "type_decls": [],
            "fun_decls": [
                {
                    "def_id": 0,
                    "item_meta": { "is_local": true, "name": [{"Ident": ["demo", 0]}, {"Ident": ["leaf", 0]}] },
                    "body": { "Structured": { "locals": { "arg_count": 0, "locals": [] }, "body": { "statements": [{"kind": "Return"}] } } }
                },
                {
                    "def_id": 1,
                    "item_meta": { "is_local": true, "name": [{"Ident": ["demo", 0]}, {"Ident": ["entry", 0]}] },
                    "body": {
                        "Structured": {
                            "locals": { "arg_count": 0, "locals": [] },
                            "body": {
                                "statements": [
                                    { "id": 1, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 0 } } }, "args": [] } } } },
                                    { "kind": "Return" }
                                ]
                            }
                        }
                    }
                }
            ]
        }
    });
    let walk = walk_llbc_value(&llbc_val, "demo", "", &[]).unwrap();
    let tj_raw = serde_json::json!({
        "aeneas_version": "build-cfd79c8",
        "charon_version": "0.1.333",
        "crate": "demo",
        "types": [],
        "globals": [],
        "trait_decls": [],
        "trait_impls": [],
        "functions": [
            { "def_id": 0, "rust_name": "demo::leaf", "rust_pattern": "demo::leaf", "extract_name": "leaf", "lean_name": "demo.leaf", "lean_file": "Demo.lean", "is_local": true, "is_opaque": false, "can_fail": false, "can_diverge": false, "is_rec": false, "reducible": false },
            { "def_id": 1, "rust_name": "demo::entry", "rust_pattern": "demo::entry", "extract_name": "entry", "lean_name": "demo.entry", "lean_file": "Demo.lean", "is_local": true, "is_opaque": false, "can_fail": false, "can_diverge": false, "is_rec": false, "reducible": false }
        ]
    });
    let tj = parse_translation_json(&serde_json::to_vec(&tj_raw).unwrap(), "demo", "").unwrap();
    let decls = vec![
        ExtractedLeanDecl {
            lean_fqn: "demo.leaf".into(),
            module_name: "Demo".into(),
            rust_doc_path: Some("demo::leaf".into()),
            source_file: None,
            source_line: None,
            source_col: None,
        },
        ExtractedLeanDecl {
            lean_fqn: "demo.entry".into(),
            module_name: "Demo".into(),
            rust_doc_path: Some("demo::entry".into()),
            source_file: None,
            source_line: None,
            source_col: None,
        },
    ];
    let inv = build_callsite_inventory(&CallsiteInventoryInput {
        llbc_walk: &walk,
        translation: &tj,
        extracted_decls: &decls,
        entries: &contract.callsite_policy.entries,
        function_theorems: &contract.obligations,
        helper_modules: &["proofs/Helper.lean".into()],
        model_deps: &["Model".into()],
    });
    let layout =
        plan_lean_submodule_layout(&contract.spec_modules, &[], &contract.callsites, None).unwrap();
    let sol_sources = vec![
        (
            "Solution/Leaf.lean".into(),
            "theorem leaf_t : True := trivial\n".into(),
        ),
        (
            "Solution/Entry.lean".into(),
            "theorem entry_t : True := trivial\n".into(),
        ),
    ];
    let inputs = crate::verify::InputDigests {
        manifest_sha256: "11".repeat(32),
        prelude_source: "builtin".into(),
        prelude_sha256: Some("22".repeat(32)),
        helpers_sha256: BTreeMap::new(),
        specs_sha256: BTreeMap::new(),
        rust_sources_sha256: BTreeMap::new(),
        rust_sources_closure_sha256: Some("33".repeat(32)),
        cargo_lock_sha256: None,
        workspace_members_closure: Vec::new(),
        resolved_features: BTreeMap::new(),
        active_cfg: Vec::new(),
        extracted_lean_sha256: Some("44".repeat(32)),
        model_lean_sha256: Some("55".repeat(32)),
        contract_sha256: Some(contract.contract_sha256.clone()),
        baseline_contract_sha256: None,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        runtime_manifest_sha256: None,
        runtime_bundle_sha256: None,
        tool_lock_sha256: None,
        toolchain_digest_sha256: "66".repeat(32),
        native_clamp_adapter_enabled: false,
        native_clamp_adapter_id: None,
        native_clamp_adapter_sha256: None,
        translation_json_sha256: Some(tj.sha256.clone()),
        translation_json_schema_version: Some(DEFAULT_TRANSLATION_JSON_SCHEMA_VERSION.into()),
        aeneas_version: Some("build-cfd79c8".into()),
        branch_path_signature_version: Some(DEFAULT_BRANCH_PATH_SIGNATURE_VERSION.into()),
        callsite_inventory_sha256: Some(inv.inventory_sha256.clone()),
    };

    let versions = resolve_version_bindings(&contract, &inputs);
    let graph = build_dependency_graph_from_callsite(&GraphBuildInput {
        crate_name: "demo",
        contract: &contract,
        inputs: &inputs,
        inventory: Some(&inv),
        layout: Some(&layout),
        solution_sources: &sol_sources,
        versions: versions.clone(),
    });
    assert!(graph.graph_complete);
    assert!(graph.validate("cand").is_ok());
    assert!(graph.nodes.contains_key("Solution.Leaf"));
    assert!(graph.nodes.contains_key("Solution.Entry"));
    assert!(graph.nodes.contains_key("thm:entry_t"));

    // Missing inventory marks graph incomplete fail-closed.
    let incomplete_graph = build_dependency_graph_from_callsite(&GraphBuildInput {
        crate_name: "demo",
        contract: &contract,
        inputs: &inputs,
        inventory: None,
        layout: None,
        solution_sources: &[],
        versions,
    });
    assert!(!incomplete_graph.graph_complete);

    // Mapping errors / unsupported calls also mark graph incomplete.
    let mut bad_inv = inv.clone();
    bad_inv
        .mapping_errors
        .push(crate::callsite::MappingLossRecord {
            step: crate::callsite::MappingLossStep::TranslationToLean,
            symbol: "demo::x".into(),
            detail: "lost".into(),
        });
    bad_inv
        .unsupported_calls
        .push(crate::callsite::UnsupportedCallRecord {
            caller_def_path: "demo::entry".into(),
            callee_def_path: "dyn".into(),
            branch_path_signature: "root".into(),
            reason: crate::callsite::UnsupportedCallReason::DynamicDispatch,
            detail: "dyn".into(),
            span: None,
        });
    let bad_graph = build_dependency_graph_from_callsite(&GraphBuildInput {
        crate_name: "demo",
        contract: &contract,
        inputs: &inputs,
        inventory: Some(&bad_inv),
        layout: Some(&layout),
        solution_sources: &sol_sources,
        versions: sample_versions(),
    });
    assert!(!bad_graph.graph_complete);
    assert_eq!(bad_graph.unknown_dependencies.len(), 2);

    let specs = build_submodule_specs(&layout, &sol_sources);
    assert_eq!(specs.len(), 2);

    let rk = build_reuse_key_input(&ReuseKeyBuildInput {
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        contract: &contract,
        inputs: &inputs,
        extract_cache_key: Some(&"aa".repeat(32)),
        model_cache_key: Some(&"bb".repeat(32)),
        model_lean_sha256: &"55".repeat(32),
        allowed_axioms: &contract.allowed_axioms,
    });
    assert!(rk.compute_key().is_ok());

    let versions = resolve_version_bindings(&contract, &inputs);
    let gkey1 = compute_group_snapshot_key(&GroupSnapshotKeyInput {
        crate_name: "demo",
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        entries: &["b".into(), "a".into()],
        baseline_contract_sha256: None,
        contract_sha256: &contract.contract_sha256,
        versions: &versions,
    });
    let gkey2 = compute_group_snapshot_key(&GroupSnapshotKeyInput {
        crate_name: "demo",
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        entries: &["a".into(), "b".into()],
        baseline_contract_sha256: None,
        contract_sha256: &contract.contract_sha256,
        versions: &versions,
    });
    assert_eq!(gkey1, gkey2);
    // Changing baseline_contract_sha256 or any VersionBindings field produces a distinct key.
    let gkey_base_b1 = compute_group_snapshot_key(&GroupSnapshotKeyInput {
        crate_name: "demo",
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        entries: &["a".into(), "b".into()],
        baseline_contract_sha256: Some("b1-sha"),
        contract_sha256: &contract.contract_sha256,
        versions: &versions,
    });
    let gkey_base_b2 = compute_group_snapshot_key(&GroupSnapshotKeyInput {
        crate_name: "demo",
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        entries: &["a".into(), "b".into()],
        baseline_contract_sha256: Some("b2-sha"),
        contract_sha256: &contract.contract_sha256,
        versions: &versions,
    });
    assert_ne!(gkey_base_b1, gkey_base_b2);
    assert_ne!(gkey1, gkey_base_b1);
    let mut upgraded_versions = versions.clone();
    upgraded_versions.locked_aeneas_version = "build-new-aeneas".to_string();
    let gkey_upgraded = compute_group_snapshot_key(&GroupSnapshotKeyInput {
        crate_name: "demo",
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        entries: &["a".into(), "b".into()],
        baseline_contract_sha256: None,
        contract_sha256: &contract.contract_sha256,
        versions: &upgraded_versions,
    });
    assert_ne!(gkey1, gkey_upgraded);

    // split_charon_aeneas_timings covers hit, cold with llbc, and cold without llbc.
    let now = SystemTime::now();
    assert_eq!(
        split_charon_aeneas_timings(now, 500, None, true),
        (Some(0), Some(0))
    );
    assert_eq!(
        split_charon_aeneas_timings(now, 500, None, false),
        (None, None)
    );
    let llbc_file = dir.path().join("demo.llbc");
    fs::write(&llbc_file, b"{}").unwrap();
    let earlier = now.checked_sub(Duration::from_millis(50)).unwrap_or(now);
    let (c_ms, a_ms) = split_charon_aeneas_timings(earlier, 500, Some(&llbc_file), false);
    assert!(c_ms.is_some() && a_ms.is_some());
    assert_eq!(c_ms.unwrap() + a_ms.unwrap(), 500);
}
