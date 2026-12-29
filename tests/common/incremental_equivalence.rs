use gateprobes_rust_lean::callsite::{
    BRANCH_PATH_SIGNATURE_VERSION, SUBMODULE_LAYOUT_VERSION, TRANSLATION_JSON_SCHEMA_VERSION,
};
use gateprobes_rust_lean::cli::VerificationMode;
use gateprobes_rust_lean::incremental::{
    compare_full_vs_incremental, compute_bidirectional_impact, evaluate_incremental_benefit,
    expected_kernels_for_mode, mint_candidate_receipt, plan_incremental_verification,
    summarize_equivalence_matrix, verify_candidate_receipt, BenefitGateConfig,
    CallsiteObligationVerdict, CandidateReceiptInput, CompileOptionsKey, DepEdgeKind, DepNode,
    DepNodeKind, DependencyGraph, EntryPropertyVerdict, EnvironmentKeyInput, EquivalenceMatrixRow,
    EquivalenceSnapshot, EvidenceSourceSummary, FallbackReason, IncrementalArtifactStore,
    IncrementalExecutionMode, IncrementalPlanRequest, IncrementalReuseKeyInput,
    ModuleArtifactKeyInput, PairedTimingTrial, ReceiptExpectedBindings, SubmoduleSpec,
    VersionBindings, INCREMENTAL_KEY_SCHEMA, INCREMENTAL_MODULE_CACHE_SCHEMA,
};
use gateprobes_rust_lean::runtime::{sha256_bytes, RuntimeProfile};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::tempdir;

fn bin_path() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_gateprobes-rust-lean"))
}

fn live_tools_and_runtime() -> Option<(PathBuf, PathBuf)> {
    let tools = ["GATEPROBES_RUST_LEAN_LIVE_TOOLS_DIR", "RUST_LEAN_TOOLS_DIR"]
        .into_iter()
        .find_map(|k| std::env::var(k).ok().map(PathBuf::from))
        .filter(|p| p.join("cargo-hax").is_file())?;
    let rt = [
        "GATEPROBES_RUST_LEAN_LIVE_RUNTIME_DIR",
        "RUST_LEAN_RUNTIME_DIR",
    ]
    .into_iter()
    .find_map(|k| std::env::var(k).ok().map(PathBuf::from))
    .filter(|p| p.join("runtime-manifest.json").is_file())?;
    Some((tools, rt))
}

fn pinned_versions() -> VersionBindings {
    VersionBindings {
        plugin_version: env!("CARGO_PKG_VERSION").to_string(),
        translation_json_schema_version: TRANSLATION_JSON_SCHEMA_VERSION.to_string(),
        locked_aeneas_version: "build-cfd79c8".to_string(),
        branch_path_signature_version: BRANCH_PATH_SIGNATURE_VERSION.to_string(),
        module_layout_version: SUBMODULE_LAYOUT_VERSION.to_string(),
    }
}

fn make_node(
    id: &str,
    kind: DepNodeKind,
    digest: &str,
    module: Option<&str>,
    group: Option<&str>,
) -> DepNode {
    DepNode {
        id: id.to_string(),
        kind,
        content_sha256: digest.to_string(),
        module_name: module.map(str::to_string),
        group_id: group.map(str::to_string),
    }
}

fn build_multi_entry_graph() -> DependencyGraph {
    let mut g = DependencyGraph::new(pinned_versions());
    g.insert_node(make_node(
        "runtime:aeneas_core",
        DepNodeKind::RuntimeDependency,
        "rt-1",
        None,
        None,
    ));
    g.insert_node(make_node(
        "Model",
        DepNodeKind::ModelArtifact,
        "model-1",
        Some("Model"),
        None,
    ));
    g.add_edge(
        "Model",
        "runtime:aeneas_core",
        DepEdgeKind::DependsOnRuntime,
    );

    for (name, mod_name, group) in [
        ("fn:leaf_a", "Solution.LeafA", "entry_a"),
        ("fn:entry_a", "Solution.EntryA", "entry_a"),
        ("fn:leaf_b", "Solution.LeafB", "entry_b"),
        ("fn:entry_b", "Solution.EntryB", "entry_b"),
    ] {
        g.insert_node(make_node(
            name,
            DepNodeKind::RustFunction,
            &format!("{name}-v1"),
            Some(mod_name),
            Some(group),
        ));
    }
    for (thm, mod_name, group) in [
        ("thm:leaf_a_spec", "Solution.LeafA", "entry_a"),
        ("thm:entry_a_spec", "Solution.EntryA", "entry_a"),
        ("thm:leaf_b_spec", "Solution.LeafB", "entry_b"),
        ("thm:entry_b_spec", "Solution.EntryB", "entry_b"),
    ] {
        g.insert_node(make_node(
            thm,
            DepNodeKind::ExplicitTheorem,
            &format!("{thm}-v1"),
            Some(mod_name),
            Some(group),
        ));
    }
    for (m, group) in [
        ("Solution.LeafA", "entry_a"),
        ("Solution.EntryA", "entry_a"),
        ("Solution.LeafB", "entry_b"),
        ("Solution.EntryB", "entry_b"),
    ] {
        g.insert_node(make_node(
            m,
            DepNodeKind::LeanModule,
            &format!("{m}-v1"),
            Some(m),
            Some(group),
        ));
        g.add_edge(m, "Model", DepEdgeKind::DependsOnModel);
    }
    g.insert_node(make_node(
        "cs:entry_a->leaf_a#0",
        DepNodeKind::Callsite,
        "cs-a-v1",
        Some("Solution.EntryA"),
        Some("entry_a"),
    ));
    g.insert_node(make_node(
        "cs:entry_b->leaf_b#0",
        DepNodeKind::Callsite,
        "cs-b-v1",
        Some("Solution.EntryB"),
        Some("entry_b"),
    ));

    g.add_edge("fn:entry_a", "cs:entry_a->leaf_a#0", DepEdgeKind::Calls);
    g.add_edge("cs:entry_a->leaf_a#0", "fn:leaf_a", DepEdgeKind::Calls);
    g.add_edge("fn:entry_b", "cs:entry_b->leaf_b#0", DepEdgeKind::Calls);
    g.add_edge("cs:entry_b->leaf_b#0", "fn:leaf_b", DepEdgeKind::Calls);

    g.add_edge("thm:leaf_a_spec", "fn:leaf_a", DepEdgeKind::Obligates);
    g.add_edge("thm:entry_a_spec", "fn:entry_a", DepEdgeKind::Obligates);
    g.add_edge(
        "thm:entry_a_spec",
        "thm:leaf_a_spec",
        DepEdgeKind::UsesLemma,
    );
    g.add_edge("thm:leaf_b_spec", "fn:leaf_b", DepEdgeKind::Obligates);
    g.add_edge("thm:entry_b_spec", "fn:entry_b", DepEdgeKind::Obligates);
    g.add_edge(
        "thm:entry_b_spec",
        "thm:leaf_b_spec",
        DepEdgeKind::UsesLemma,
    );

    g.add_edge(
        "Solution.EntryA",
        "Solution.LeafA",
        DepEdgeKind::ImportsModule,
    );
    g.add_edge(
        "Solution.EntryB",
        "Solution.LeafB",
        DepEdgeKind::ImportsModule,
    );
    g
}

#[test]
fn multi_entry_dependency_graph_isolates_unrelated_entries_and_enforces_version_invalidation() {
    let base = build_multi_entry_graph();

    // Edit leaf_a -> EntryA & LeafA re-verified; LeafB & EntryB remain reusable!
    let mut edit_leaf_a = base.clone();
    edit_leaf_a
        .nodes
        .get_mut("fn:leaf_a")
        .unwrap()
        .content_sha256 = "fn:leaf_a-v2".into();
    let imp_a = compute_bidirectional_impact(&base, &edit_leaf_a).unwrap();
    assert_eq!(
        imp_a.affected_modules,
        BTreeSet::from(["Solution.LeafA".into(), "Solution.EntryA".into()])
    );
    assert_eq!(
        imp_a.reusable_modules,
        BTreeSet::from(["Solution.LeafB".into(), "Solution.EntryB".into()])
    );

    // Edit EntryA only -> LeafA, LeafB, EntryB ALL reusable (75% hit rate)!
    let mut edit_entry_a = base.clone();
    edit_entry_a
        .nodes
        .get_mut("Solution.EntryA")
        .unwrap()
        .content_sha256 = "Solution.EntryA-v2".into();
    let imp_ea = compute_bidirectional_impact(&base, &edit_entry_a).unwrap();
    assert_eq!(
        imp_ea.affected_modules,
        BTreeSet::from(["Solution.EntryA".into()])
    );
    assert_eq!(imp_ea.reusable_modules.len(), 3);

    // Version upgrades in translation.json schema, Aeneas version, or branch_path_signature force fallback.
    let dir = tempdir().unwrap();
    let store = IncrementalArtifactStore::new(dir.path());
    let env_in = EnvironmentKeyInput {
        schema: INCREMENTAL_KEY_SCHEMA.into(),
        versions: pinned_versions(),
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
        compile_options: CompileOptionsKey {
            keep_trait_impls: false,
            extract_defs: Vec::new(),
            charon_args: None,
            aeneas_args: Some("-emit-json".into()),
            lean_flags: vec!["-R".into(), ".".into()],
            module_layout_version: SUBMODULE_LAYOUT_VERSION.into(),
        },
    };
    let reuse_in = IncrementalReuseKeyInput {
        schema: INCREMENTAL_KEY_SCHEMA.into(),
        environment: env_in.clone(),
        extract_cache_key: "aa".repeat(32),
        model_cache_key: "bb".repeat(32),
        input_closure_sha256: "cc".repeat(32),
        contract_sha256: "dd".repeat(32),
        baseline_contract_sha256: Some("ee".repeat(32)),
        semantic_model_sha256: "ff".repeat(32),
        translation_json_sha256: "ab".repeat(32),
    };
    let specs = vec![
        SubmoduleSpec {
            module_name: "Solution.LeafA".into(),
            olean_rel_path: "out/Solution/LeafA.olean".into(),
            source_sha256: "la".into(),
            imports: vec!["Model".into()],
        },
        SubmoduleSpec {
            module_name: "Solution.EntryA".into(),
            olean_rel_path: "out/Solution/EntryA.olean".into(),
            source_sha256: "ea".into(),
            imports: vec!["Model".into(), "Solution.LeafA".into()],
        },
        SubmoduleSpec {
            module_name: "Solution.LeafB".into(),
            olean_rel_path: "out/Solution/LeafB.olean".into(),
            source_sha256: "lb".into(),
            imports: vec!["Model".into()],
        },
        SubmoduleSpec {
            module_name: "Solution.EntryB".into(),
            olean_rel_path: "out/Solution/EntryB.olean".into(),
            source_sha256: "eb".into(),
            imports: vec!["Model".into(), "Solution.LeafB".into()],
        },
    ];
    let base_imports = BTreeMap::from([("Model".into(), "m-sha".into())]);
    let mut upgraded = reuse_in.clone();
    upgraded
        .environment
        .versions
        .translation_json_schema_version = "aeneas-translation-json/v2".into();
    let plan = plan_incremental_verification(&IncrementalPlanRequest {
        requested_mode: IncrementalExecutionMode::Incremental,
        reuse_key_input: &upgraded,
        baseline_graph: Some(&base),
        candidate_graph: &edit_entry_a,
        modules: &specs,
        base_import_digests: &base_imports,
        store: Some(&store),
        restore_dest_root: Some(dir.path()),
    });
    assert_eq!(plan.effective_mode, IncrementalExecutionMode::FullGroup);
    assert_eq!(
        plan.fallback_events[0].reason,
        FallbackReason::VersionMismatch
    );

    // Independent receipt verification & benefit policy gate.
    let receipt = mint_candidate_receipt(CandidateReceiptInput {
        execution_mode: IncrementalExecutionMode::Incremental,
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::AeneasCore,
        passed: true,
        candidate_input_closure_sha256: "in-2".into(),
        contract_sha256: "dd".repeat(32),
        baseline_contract_sha256: Some("ee".repeat(32)),
        model_lean_sha256: "ff".repeat(32),
        translation_json_sha256: "ab".repeat(32),
        callsite_inventory_sha256: "ci-2".into(),
        dependency_graph_sha256: edit_entry_a.digest_sha256().unwrap(),
        reuse_key_sha256: reuse_in.compute_key().unwrap(),
        versions: pinned_versions(),
        lean_kernel_ran: true,
        lean_kernel_accepted: true,
        nanoda_kernel_ran: true,
        nanoda_kernel_accepted: Some(true),
        reused_modules: imp_ea.reusable_modules.clone(),
        reverified_modules: imp_ea.affected_modules.clone(),
        fallback_reasons: Vec::new(),
    });
    assert!(verify_candidate_receipt(
        &receipt,
        &ReceiptExpectedBindings {
            mode: VerificationMode::Critical,
            candidate_input_closure_sha256: "in-2",
            contract_sha256: &"dd".repeat(32),
            model_lean_sha256: &"ff".repeat(32),
            translation_json_sha256: &"ab".repeat(32),
            callsite_inventory_sha256: "ci-2",
        },
    )
    .is_ok());

    let trials = vec![
        PairedTimingTrial {
            case_id: "t1".into(),
            full_ms: 4000,
            incremental_ms: 2800,
            hit_rate_bps: 7500,
            fallback_count: 0,
        },
        PairedTimingTrial {
            case_id: "t2".into(),
            full_ms: 4100,
            incremental_ms: 2850,
            hit_rate_bps: 7500,
            fallback_count: 0,
        },
        PairedTimingTrial {
            case_id: "t3".into(),
            full_ms: 3950,
            incremental_ms: 2790,
            hit_rate_bps: 7500,
            fallback_count: 0,
        },
    ];
    let decision = evaluate_incremental_benefit(true, &trials, &BenefitGateConfig::default());
    assert!(decision.enable_incremental);

    // Module artifact key must bind imported module hashes.
    let mk = ModuleArtifactKeyInput {
        schema: INCREMENTAL_MODULE_CACHE_SCHEMA.into(),
        environment_key_sha256: env_in.compute_key().unwrap(),
        contract_sha256: reuse_in.contract_sha256,
        module_name: "Solution.EntryA".into(),
        module_source_sha256: "ea".into(),
        imported_artifact_sha256s: BTreeMap::from([
            ("Model".into(), "m-sha".into()),
            ("Solution.LeafA".into(), sha256_bytes(b"leaf-a-v1")),
        ]),
    };
    assert_eq!(mk.compute_key().unwrap().len(), 64);
}

// =========================================================================
// Live Dual-Kernel (Lean 4.36 + nanoda_bin in bwrap) 6-Stage Profiling,
// Multi-Entry Contract, and Full-vs-Incremental Equivalence Matrix
// =========================================================================

const THREE_LAYER_RUST_POS: &str = r#"
pub fn within(end: u32, available: u32, cutoff: u32) -> bool {
    available <= end && end <= cutoff
}

pub fn guarded(end: u32, available: u32, cutoff: u32) -> Option<u32> {
    if end == u32::MAX {
        return None;
    }
    if within(end, available, cutoff) {
        Some(end + 1)
    } else {
        None
    }
}

pub fn entry(flag: bool, end: u32, available: u32, cutoff: u32) -> Option<u32> {
    if flag {
        guarded(end, available, cutoff)
    } else {
        let a = guarded(end, available, cutoff);
        match a {
            Some(v) => guarded(v, available, cutoff),
            None => None,
        }
    }
}
"#;

const THREE_LAYER_HELPERS: &str = r#"
def expectedWithin (e avail cut : Std.U32) : Bool :=
  decide (avail.val ≤ e.val ∧ e.val ≤ cut.val)

def expectedGuarded (e avail cut : Std.U32) : core.option.Option Std.U32 :=
  if h : e.val < U32.max then
    if expectedWithin e avail cut then
      core.option.Option.Some (U32.ofNat (e.val + 1) (by scalar_tac))
    else
      core.option.Option.None
  else
    core.option.Option.None

def expectedEntry (flag : Bool) (e avail cut : Std.U32) : core.option.Option Std.U32 :=
  if flag then
    expectedGuarded e avail cut
  else
    match expectedGuarded e avail cut with
    | core.option.Option.None => core.option.Option.None
    | core.option.Option.Some v => expectedGuarded v avail cut
"#;

const THREE_LAYER_LEAF_LEAN: &str = r#"
open callsite_demo

@[step]
theorem within_spec (e avail cut : Std.U32) :
    WP.spec (within e avail cut) (fun r => r = expectedWithin e avail cut) := by
  unfold within expectedWithin
  split <;> simp_all
#print axioms within_spec
"#;

const THREE_LAYER_GUARDED_LEAN: &str = r#"
open callsite_demo

private theorem u32_max_val_eq : (core.num.U32.MAX).val = U32.max := by
  simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]

@[step]
theorem guarded_spec (e avail cut : Std.U32) :
    WP.spec (guarded e avail cut) (fun r => r = expectedGuarded e avail cut) := by
  unfold guarded expectedGuarded
  split
  · rename_i heq
    have hv : e.val = U32.max := by
      rw [← u32_max_val_eq]
      exact congrArg (fun x : Std.U32 => x.val) heq
    have hnot : ¬(e.val < U32.max) := by omega
    simp [hnot]
  · rename_i hne
    have hlt : e.val < U32.max := by
      have hne_val : e.val ≠ U32.max := by
        intro hv
        apply hne
        apply Aeneas.Std.UScalar.eq_of_val_eq
        rw [u32_max_val_eq]
        exact hv
      scalar_tac
    simp only [hlt, ↓reduceDIte]
    step
    split
    · step
      simp_all
      apply Aeneas.Std.UScalar.eq_of_val_eq
      simp_all
    · simp_all
#print axioms guarded_spec
"#;

const THREE_LAYER_ENTRY_LEAN: &str = r#"
open callsite_demo

theorem entry_spec (flag : Bool) (e avail cut : Std.U32) :
    WP.spec (entry flag e avail cut) (fun r => r = expectedEntry flag e avail cut) := by
  unfold entry expectedEntry
  split
  · step
    simp_all
  · step
    cases h : expectedGuarded e avail cut <;> simp_all
    step
    simp_all
#print axioms entry_spec

theorem valid_witness :
    WP.spec (entry false 10#u32 5#u32 20#u32) (fun r => r = core.option.Option.Some 12#u32) := by
  have h := entry_spec false 10#u32 5#u32 20#u32
  simpa [expectedEntry, expectedGuarded, expectedWithin, U32.max, U32.rMax, U32.numBits] using h
#print axioms valid_witness

theorem reject_max_witness :
    WP.spec (guarded core.num.U32.MAX 0#u32 core.num.U32.MAX) (fun r => r = core.option.Option.None) := by
  have h := guarded_spec core.num.U32.MAX 0#u32 core.num.U32.MAX
  simpa [expectedGuarded, core.num.U32.MAX, U32.max, U32.rMax, U32.numBits] using h
#print axioms reject_max_witness
"#;

fn write_three_layer_project(root: &Path, rust_src: &str, entry_lean: &str) -> PathBuf {
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("proofs")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"callsite_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), rust_src).unwrap();
    fs::write(root.join("proofs/Helpers.lean"), THREE_LAYER_HELPERS).unwrap();
    fs::write(root.join("proofs/LeafWithin.lean"), THREE_LAYER_LEAF_LEAN).unwrap();
    fs::write(root.join("proofs/Guarded.lean"), THREE_LAYER_GUARDED_LEAN).unwrap();
    fs::write(root.join("proofs/Entry.lean"), entry_lean).unwrap();
    let contract_path = root.join("proofs/formal-contract.toml");
    fs::write(
        &contract_path,
        r#"version = 1
mode = "critical"

[crate]
manifest = "Cargo.toml"

[lean]
helpers = ["proofs/Helpers.lean"]

[runtime]
profile = "aeneas_core"
aeneas_version = "build-cfd79c8"

[axioms]
allowed = ["propext", "Classical.choice", "Quot.sound"]

[coverage]
enabled = true
visibility = "all"

[callsite_policy]
enabled = true
submodule_layout = true
entries = ["callsite_demo::entry"]

[[spec_modules]]
name = "LeafWithin"
file = "proofs/LeafWithin.lean"
imports = []
functions = ["callsite_demo::within"]
theorems = ["within_spec"]

[[spec_modules]]
name = "Guarded"
file = "proofs/Guarded.lean"
imports = ["LeafWithin"]
functions = ["callsite_demo::guarded"]
theorems = ["guarded_spec"]

[[spec_modules]]
name = "Entry"
file = "proofs/Entry.lean"
imports = ["Guarded"]
functions = ["callsite_demo::entry"]
theorems = ["entry_spec", "valid_witness", "reject_max_witness"]

[[theorems]]
name = "within_spec"
open_namespaces = ["callsite_demo"]
statement = "theorem within_spec (e avail cut : Std.U32) : WP.spec (within e avail cut) (fun r => r = expectedWithin e avail cut)"

[[theorems]]
name = "guarded_spec"
open_namespaces = ["callsite_demo"]
statement = "theorem guarded_spec (e avail cut : Std.U32) : WP.spec (guarded e avail cut) (fun r => r = expectedGuarded e avail cut)"

[[theorems]]
name = "entry_spec"
open_namespaces = ["callsite_demo"]
statement = "theorem entry_spec (flag : Bool) (e avail cut : Std.U32) : WP.spec (entry flag e avail cut) (fun r => r = expectedEntry flag e avail cut)"

[[theorems]]
name = "valid_witness"
open_namespaces = ["callsite_demo"]
statement = "theorem valid_witness : WP.spec (entry false 10#u32 5#u32 20#u32) (fun r => r = core.option.Option.Some 12#u32)"

[[theorems]]
name = "reject_max_witness"
open_namespaces = ["callsite_demo"]
statement = "theorem reject_max_witness : WP.spec (guarded core.num.U32.MAX 0#u32 core.num.U32.MAX) (fun r => r = core.option.Option.None)"

[[obligations]]
function = "callsite_demo::within"
theorems = ["within_spec"]

[[obligations]]
function = "callsite_demo::guarded"
theorems = ["guarded_spec"]

[[obligations]]
function = "callsite_demo::entry"
theorems = ["entry_spec"]

[[callsites]]
obligation_id = "guarded_within_0"
entry = "callsite_demo::entry"
caller = "callsite_demo::guarded"
callee = "callsite_demo::within"
branch_path_signature = "bool:false"
ordinal_in_branch = 0
theorem = "guarded_spec"
callee_theorem = "within_spec"
arg_roles = [
  { position = 0, role = "end_ts", expected_origin = { kind = "caller_param", index = 0 } },
  { position = 1, role = "available_ts", expected_origin = { kind = "caller_param", index = 1 } },
  { position = 2, role = "cutoff_ts", expected_origin = { kind = "caller_param", index = 2 } },
]

[[callsites]]
obligation_id = "entry_true_guarded_0"
entry = "callsite_demo::entry"
caller = "callsite_demo::entry"
callee = "callsite_demo::guarded"
branch_path_signature = "bool:true"
ordinal_in_branch = 0
theorem = "entry_spec"
callee_theorem = "guarded_spec"
arg_roles = [
  { position = 0, role = "end_ts", expected_origin = { kind = "caller_param", index = 1 } },
  { position = 1, role = "available_ts", expected_origin = { kind = "caller_param", index = 2 } },
  { position = 2, role = "cutoff_ts", expected_origin = { kind = "caller_param", index = 3 } },
]

[[callsites]]
obligation_id = "entry_false_guarded_0"
entry = "callsite_demo::entry"
caller = "callsite_demo::entry"
callee = "callsite_demo::guarded"
branch_path_signature = "bool:false"
ordinal_in_branch = 0
theorem = "entry_spec"
callee_theorem = "guarded_spec"
arg_roles = [
  { position = 0, role = "end_ts", expected_origin = { kind = "caller_param", index = 1 } },
  { position = 1, role = "available_ts", expected_origin = { kind = "caller_param", index = 2 } },
  { position = 2, role = "cutoff_ts", expected_origin = { kind = "caller_param", index = 3 } },
]

[[callsites]]
obligation_id = "entry_false_some_guarded_0"
entry = "callsite_demo::entry"
caller = "callsite_demo::entry"
callee = "callsite_demo::guarded"
branch_path_signature = "bool:false/variant:core::option::Option#1"
ordinal_in_branch = 0
theorem = "entry_spec"
callee_theorem = "guarded_spec"
arg_roles = [
  { position = 0, role = "chained_end", expected_origin = { kind = "call_result_field", obligation_id = "entry_false_guarded_0", variant = 1, field = 0 } },
  { position = 1, role = "available_ts", expected_origin = { kind = "caller_param", index = 2 } },
  { position = 2, role = "cutoff_ts", expected_origin = { kind = "caller_param", index = 3 } },
]
"#,
    )
    .unwrap();
    contract_path
}

const MULTI_ENTRY_RUST: &str = r#"
pub fn leaf_a(x: u32, lim: u32) -> bool {
    x <= lim
}

pub fn entry_a(flag: bool, x: u32, lim: u32) -> bool {
    if flag {
        leaf_a(x, lim)
    } else {
        false
    }
}

pub fn leaf_b(y: u32, floor: u32) -> bool {
    y >= floor
}

pub fn entry_b(flag: bool, y: u32, floor: u32) -> bool {
    if flag {
        leaf_b(y, floor)
    } else {
        false
    }
}
"#;

const MULTI_ENTRY_HELPERS: &str = r#"
def expLeafA (x lim : Std.U32) : Bool := decide (x.val ≤ lim.val)
def expEntryA (flag : Bool) (x lim : Std.U32) : Bool := if flag then expLeafA x lim else false
def expLeafB (y floor : Std.U32) : Bool := decide (floor.val ≤ y.val)
def expEntryB (flag : Bool) (y floor : Std.U32) : Bool := if flag then expLeafB y floor else false
"#;

const MULTI_LEAF_A_LEAN: &str = r#"
open multi_entry_demo
@[step]
theorem leaf_a_spec (x lim : Std.U32) :
    WP.spec (leaf_a x lim) (fun r => r = expLeafA x lim) := by
  unfold leaf_a expLeafA
  simp
#print axioms leaf_a_spec
"#;

const MULTI_ENTRY_A_LEAN: &str = r#"
open multi_entry_demo
theorem entry_a_spec (flag : Bool) (x lim : Std.U32) :
    WP.spec (entry_a flag x lim) (fun r => r = expEntryA flag x lim) := by
  unfold entry_a expEntryA
  split
  · step
    simp_all
  · simp_all
#print axioms entry_a_spec
"#;

const MULTI_LEAF_B_LEAN: &str = r#"
open multi_entry_demo
@[step]
theorem leaf_b_spec (y floor : Std.U32) :
    WP.spec (leaf_b y floor) (fun r => r = expLeafB y floor) := by
  unfold leaf_b expLeafB
  simp
#print axioms leaf_b_spec
"#;

const MULTI_ENTRY_B_LEAN: &str = r#"
open multi_entry_demo
theorem entry_b_spec (flag : Bool) (y floor : Std.U32) :
    WP.spec (entry_b flag y floor) (fun r => r = expEntryB flag y floor) := by
  unfold entry_b expEntryB
  split
  · step
    simp_all
  · simp_all
#print axioms entry_b_spec
"#;

fn write_multi_entry_project(root: &Path, entry_a_lean: &str, leaf_a_lean: &str) -> PathBuf {
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("proofs")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"multi_entry_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), MULTI_ENTRY_RUST).unwrap();
    fs::write(root.join("proofs/Helpers.lean"), MULTI_ENTRY_HELPERS).unwrap();
    fs::write(root.join("proofs/LeafA.lean"), leaf_a_lean).unwrap();
    fs::write(root.join("proofs/EntryA.lean"), entry_a_lean).unwrap();
    fs::write(root.join("proofs/LeafB.lean"), MULTI_LEAF_B_LEAN).unwrap();
    fs::write(root.join("proofs/EntryB.lean"), MULTI_ENTRY_B_LEAN).unwrap();
    let contract_path = root.join("proofs/formal-contract.toml");
    fs::write(
        &contract_path,
        r#"version = 1
mode = "critical"

[crate]
manifest = "Cargo.toml"

[lean]
helpers = ["proofs/Helpers.lean"]

[runtime]
profile = "aeneas_core"
aeneas_version = "build-cfd79c8"

[axioms]
allowed = ["propext", "Classical.choice", "Quot.sound"]

[coverage]
enabled = true
visibility = "all"

[callsite_policy]
enabled = true
submodule_layout = true
entries = ["multi_entry_demo::entry_a", "multi_entry_demo::entry_b"]

[[spec_modules]]
name = "LeafA"
file = "proofs/LeafA.lean"
imports = []
functions = ["multi_entry_demo::leaf_a"]
theorems = ["leaf_a_spec"]

[[spec_modules]]
name = "EntryA"
file = "proofs/EntryA.lean"
imports = ["LeafA"]
functions = ["multi_entry_demo::entry_a"]
theorems = ["entry_a_spec"]

[[spec_modules]]
name = "LeafB"
file = "proofs/LeafB.lean"
imports = []
functions = ["multi_entry_demo::leaf_b"]
theorems = ["leaf_b_spec"]

[[spec_modules]]
name = "EntryB"
file = "proofs/EntryB.lean"
imports = ["LeafB"]
functions = ["multi_entry_demo::entry_b"]
theorems = ["entry_b_spec"]

[[theorems]]
name = "leaf_a_spec"
open_namespaces = ["multi_entry_demo"]
statement = "theorem leaf_a_spec (x lim : Std.U32) : WP.spec (leaf_a x lim) (fun r => r = expLeafA x lim)"

[[theorems]]
name = "entry_a_spec"
open_namespaces = ["multi_entry_demo"]
statement = "theorem entry_a_spec (flag : Bool) (x lim : Std.U32) : WP.spec (entry_a flag x lim) (fun r => r = expEntryA flag x lim)"

[[theorems]]
name = "leaf_b_spec"
open_namespaces = ["multi_entry_demo"]
statement = "theorem leaf_b_spec (y floor : Std.U32) : WP.spec (leaf_b y floor) (fun r => r = expLeafB y floor)"

[[theorems]]
name = "entry_b_spec"
open_namespaces = ["multi_entry_demo"]
statement = "theorem entry_b_spec (flag : Bool) (y floor : Std.U32) : WP.spec (entry_b flag y floor) (fun r => r = expEntryB flag y floor)"

[[obligations]]
function = "multi_entry_demo::leaf_a"
theorems = ["leaf_a_spec"]

[[obligations]]
function = "multi_entry_demo::entry_a"
theorems = ["entry_a_spec"]

[[obligations]]
function = "multi_entry_demo::leaf_b"
theorems = ["leaf_b_spec"]

[[obligations]]
function = "multi_entry_demo::entry_b"
theorems = ["entry_b_spec"]

[[callsites]]
obligation_id = "entry_a_leaf_a_0"
entry = "multi_entry_demo::entry_a"
caller = "multi_entry_demo::entry_a"
callee = "multi_entry_demo::leaf_a"
branch_path_signature = "bool:true"
ordinal_in_branch = 0
theorem = "entry_a_spec"
callee_theorem = "leaf_a_spec"
arg_roles = [
  { position = 0, role = "val_x", expected_origin = { kind = "caller_param", index = 1 } },
  { position = 1, role = "limit", expected_origin = { kind = "caller_param", index = 2 } },
]

[[callsites]]
obligation_id = "entry_b_leaf_b_0"
entry = "multi_entry_demo::entry_b"
caller = "multi_entry_demo::entry_b"
callee = "multi_entry_demo::leaf_b"
branch_path_signature = "bool:true"
ordinal_in_branch = 0
theorem = "entry_b_spec"
callee_theorem = "leaf_b_spec"
arg_roles = [
  { position = 0, role = "val_y", expected_origin = { kind = "caller_param", index = 1 } },
  { position = 1, role = "floor", expected_origin = { kind = "caller_param", index = 2 } },
]
"#,
    )
    .unwrap();
    contract_path
}

fn run_cli_verify(
    tools_dir: &Path,
    runtime_bundle: &Path,
    cache_dir: &Path,
    contract: &Path,
    baseline: &Path,
    incremental: bool,
) -> (bool, Value) {
    let mut cmd = Command::new(bin_path());
    cmd.env_remove("RUSTUP_TOOLCHAIN").env_remove("RUSTUP_HOME");
    if let Ok(home) = std::env::var("HOME") {
        let cargo_bin = PathBuf::from(home).join(".cargo/bin");
        if cargo_bin.is_dir() {
            let cur_path = std::env::var_os("PATH").unwrap_or_default();
            let mut paths = vec![cargo_bin];
            paths.extend(std::env::split_paths(&cur_path));
            if let Ok(joined) = std::env::join_paths(paths) {
                cmd.env("PATH", joined);
            }
        }
    }
    cmd.args([
        "--tools-dir",
        tools_dir.to_str().unwrap(),
        "--runtime-bundle",
        runtime_bundle.to_str().unwrap(),
        "--cache-dir",
        cache_dir.to_str().unwrap(),
        "verify",
        "--contract",
        contract.to_str().unwrap(),
        "--baseline-contract",
        baseline.to_str().unwrap(),
        "--require-baseline",
    ]);
    if incremental {
        cmd.arg("--incremental");
    }
    let out = cmd.output().expect("spawn gateprobes-rust-lean verify");
    let json: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON output ({e}): stdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out.status.success(), json)
}

fn snapshot_from_json(
    case_id: &str,
    v: &Value,
    baseline_receipt: Option<String>,
) -> EquivalenceSnapshot {
    EquivalenceSnapshot {
        case_id: case_id.to_string(),
        passed: v["passed"].as_bool().unwrap_or(false),
        entry_properties: json_entry_properties(v),
        callsite_obligations: json_callsite_obligations(v),
        pass_and_reject_reasons: json_normalized_reasons(v),
        pending_obligations: json_pending_obligations(v),
        evidence: json_evidence_summary(v, baseline_receipt),
    }
}

fn json_entry_properties(v: &Value) -> BTreeMap<String, EntryPropertyVerdict> {
    let mut diag_by_thm = BTreeMap::new();
    if let Some(arr) = v["group_diagnostics"]["theorem_diagnostics"].as_array() {
        for item in arr {
            if let (Some(t), Some(a)) = (item["theorem"].as_str(), item["attribution"].as_str()) {
                diag_by_thm.insert(t.to_string(), a.to_string());
            }
        }
    }
    let mut out = BTreeMap::new();
    let Some(arr) = v["theorems"].as_array() else {
        return out;
    };
    for item in arr {
        let thm = item["theorem"].as_str().unwrap_or_default().to_string();
        let verified = item["verified"].as_bool().unwrap_or(false);
        let axioms = json_string_set(&item["axioms"]);
        let forbidden_axioms = json_string_set(&item["forbidden_axioms"]);
        let status = diag_by_thm
            .get(&thm)
            .cloned()
            .unwrap_or_else(|| if verified { "passed" } else { "failed" }.to_string());
        out.insert(
            thm.clone(),
            EntryPropertyVerdict {
                theorem: thm,
                verified,
                status,
                axioms,
                forbidden_axioms,
            },
        );
    }
    out
}

fn json_string_set(val: &Value) -> BTreeSet<String> {
    val.as_array()
        .map(|a| {
            a.iter()
                .filter_map(|x| x.as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default()
}

fn json_callsite_obligations(v: &Value) -> BTreeMap<String, CallsiteObligationVerdict> {
    let mut out = BTreeMap::new();
    let Some(arr) = v["callsite_evaluation"]["obligations"].as_array() else {
        return out;
    };
    for ob in arr {
        let id = ob["obligation_id"].as_str().unwrap_or_default().to_string();
        let passed = ob["passed"].as_bool().unwrap_or(false);
        let violations: Vec<String> = ob["violations"]
            .as_array()
            .map(|a| {
                a.iter()
                    .filter_map(|x| x.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default();
        out.insert(
            id.clone(),
            CallsiteObligationVerdict {
                obligation_id: id,
                caller_def_path: ob["anchor"]["caller_def_path"]
                    .as_str()
                    .unwrap_or_default()
                    .to_string(),
                callee_def_path: ob["anchor"]["callee_def_path"]
                    .as_str()
                    .unwrap_or_default()
                    .to_string(),
                branch_path_signature: ob["anchor"]["branch_path_signature"]
                    .as_str()
                    .unwrap_or_default()
                    .to_string(),
                ordinal_in_branch: ob["anchor"]["ordinal_in_branch"].as_u64().unwrap_or(0) as usize,
                arg_role_passed: ob["arg_roles_ok"].as_bool().unwrap_or(false),
                precondition_passed: ob["matched_in_candidate"].as_bool().unwrap_or(false)
                    && ob["theorem_verified"].as_bool().unwrap_or(false),
                status: if passed { "passed" } else { "failed" }.to_string(),
                reason: (!passed).then(|| violations.join("; ")),
            },
        );
    }
    out
}

fn json_normalized_reasons(v: &Value) -> BTreeSet<String> {
    let mut reasons = BTreeSet::new();
    if let Some(arr) = v["structured_diagnostics"].as_array() {
        for d in arr {
            reasons.insert(format!(
                "{}:{}",
                d["stage"].as_str().unwrap_or(""),
                d["category"].as_str().unwrap_or("")
            ));
        }
    }
    if let Some(arr) = v["callsite_evaluation"]["violations"].as_array() {
        for viol in arr {
            reasons.insert(format!(
                "callsite:{}:{}",
                viol["kind"].as_str().unwrap_or(""),
                viol["obligation_id"]
                    .as_str()
                    .or_else(|| viol["caller"].as_str())
                    .unwrap_or("")
            ));
        }
    }
    if reasons.is_empty() && v["passed"].as_bool() == Some(true) {
        reasons.insert("passed".to_string());
    }
    reasons
}

fn json_pending_obligations(v: &Value) -> BTreeSet<String> {
    v["pending_obligations"]
        .as_array()
        .map(|a| {
            a.iter()
                .map(|p| {
                    format!(
                        "{}:{}:{}",
                        p["source"].as_str().unwrap_or(""),
                        p["function"].as_str().unwrap_or(""),
                        p["reason"].as_str().unwrap_or("")
                    )
                })
                .collect()
        })
        .unwrap_or_default()
}

fn json_evidence_summary(v: &Value, baseline_receipt: Option<String>) -> EvidenceSourceSummary {
    let candidate_receipt_sha256 = v["incremental"]["receipt"]["receipt_sha256"]
        .as_str()
        .or_else(|| v["receipt"]["report_digest_sha256"].as_str())
        .unwrap_or_default()
        .to_string();
    EvidenceSourceSummary {
        model_lean_sha256: v["inputs"]["model_lean_sha256"]
            .as_str()
            .unwrap_or_default()
            .to_string(),
        translation_json_sha256: v["inputs"]["translation_json_sha256"]
            .as_str()
            .unwrap_or_default()
            .to_string(),
        callsite_inventory_sha256: v["inputs"]["callsite_inventory_sha256"]
            .as_str()
            .unwrap_or_default()
            .to_string(),
        lean_kernel_ran: v["comparator"]["lean_kernel_ran"]
            .as_bool()
            .unwrap_or(false),
        lean_kernel_accepted: v["comparator"]["lean_kernel_accepted"]
            .as_bool()
            .unwrap_or(false),
        nanoda_kernel_ran: v["comparator"]["nanoda_kernel_ran"]
            .as_bool()
            .unwrap_or(false),
        nanoda_kernel_accepted: v["comparator"]["nanoda_kernel_accepted"].as_bool(),
        verdicts_cached: v["cache"]["verdicts_cached"].as_bool().unwrap_or(false)
            || v["incremental"]["verdicts_cached"]
                .as_bool()
                .unwrap_or(false),
        full_callsite_inventory_regenerated: v["incremental"]
            ["full_callsite_inventory_regenerated"]
            .as_bool()
            .unwrap_or(true),
        candidate_receipt_sha256,
        baseline_receipt_sha256: baseline_receipt,
    }
}

fn print_six_stage(label: &str, v: &Value) {
    let m = &v["incremental"]["metrics"];
    let t = &m["timings"];
    eprintln!(
        "[gp3-profile] {label}: passed={} mode={} temp={} total={}ms charon={:?} aeneas={:?} model={:?} sol_mods={:?} cmp={:?} nanoda={:?} hit_bps={} reused={} rev={} peak_rss_kib={:?} fallbacks={}",
        v["passed"],
        v["incremental"]["effective_mode"],
        m["temperature"],
        t["total_ms"],
        t["charon_ms"],
        t["aeneas_ms"],
        t["model_olean_ms"],
        t["solution_modules_ms"],
        t["comparator_ms"],
        t["nanoda_ms"],
        m["hit_rate_bps"],
        m["reused_modules"],
        m["reverified_modules"],
        m["resources"]["peak_rss_kib"],
        m["fallback_count"]
    );
}

struct LiveBenchEnv<'a> {
    tools: &'a Path,
    rt: &'a Path,
    full_cache: &'a Path,
    inc_cache: &'a Path,
}

fn compare_case_live(
    env: &LiveBenchEnv<'_>,
    case_id: &str,
    is_neg: bool,
    contract: &Path,
    baseline: &Path,
    baseline_receipt: Option<String>,
) -> (EquivalenceMatrixRow, Value, Value) {
    let (_f_ok, full_v) =
        run_cli_verify(env.tools, env.rt, env.full_cache, contract, baseline, false);
    let (_i_ok, inc_v) = run_cli_verify(env.tools, env.rt, env.inc_cache, contract, baseline, true);
    print_six_stage(&format!("{case_id} (full)"), &full_v);
    print_six_stage(&format!("{case_id} (inc)"), &inc_v);

    let sf = snapshot_from_json(case_id, &full_v, None);
    let si = snapshot_from_json(case_id, &inc_v, baseline_receipt);
    let verdict = compare_full_vs_incremental(&sf, &si);
    assert!(
        verdict.equivalent,
        "equivalence mismatch for {case_id}: {:?}",
        verdict.mismatches
    );

    let row = EquivalenceMatrixRow {
        case_id: case_id.to_string(),
        is_negative_case: is_neg,
        verdict,
        full_ms: full_v["incremental"]["metrics"]["timings"]["total_ms"]
            .as_u64()
            .unwrap_or(0),
        incremental_ms: inc_v["incremental"]["metrics"]["timings"]["total_ms"]
            .as_u64()
            .unwrap_or(0),
        hit_rate_bps: inc_v["incremental"]["metrics"]["hit_rate_bps"]
            .as_u64()
            .unwrap_or(0) as u32,
        peak_rss_kib: inc_v["incremental"]["metrics"]["resources"]["peak_rss_kib"].as_u64(),
        fallback_count: inc_v["incremental"]["metrics"]["fallback_count"]
            .as_u64()
            .unwrap_or(0) as usize,
    };
    (row, full_v, inc_v)
}

#[test]
fn live_dual_kernel_incremental_benchmark_and_equivalence_matrix() {
    let Some((tools, rt)) = live_tools_and_runtime() else {
        eprintln!(
            "skipping live incremental benchmark/equivalence test: set RUST_LEAN_TOOLS_DIR and RUST_LEAN_RUNTIME_DIR"
        );
        return;
    };

    let work = tempdir().unwrap();
    let full_cache = work.path().join("full-cache");
    let inc_cache = work.path().join("inc-cache");
    let bench_env = LiveBenchEnv {
        tools: &tools,
        rt: &rt,
        full_cache: &full_cache,
        inc_cache: &inc_cache,
    };

    // === 1. 3-Layer Corpus (`callsite_demo`): Cold full vs Warm full vs Warm incremental ===
    let base_3l = work.path().join("three_layer_base");
    let c_3l_base =
        write_three_layer_project(&base_3l, THREE_LAYER_RUST_POS, THREE_LAYER_ENTRY_LEAN);

    let (cold_full_ok, cold_full_v) =
        run_cli_verify(&tools, &rt, &full_cache, &c_3l_base, &c_3l_base, false);
    assert!(
        cold_full_ok && cold_full_v["passed"] == true,
        "3layer cold full failed: {cold_full_v}"
    );
    print_six_stage("3layer_cold_full", &cold_full_v);

    // Seed incremental cache on baseline (cold incremental falls back to full-group & publishes oleans + graph).
    let (cold_inc_ok, cold_inc_v) =
        run_cli_verify(&tools, &rt, &inc_cache, &c_3l_base, &c_3l_base, true);
    assert!(
        cold_inc_ok && cold_inc_v["passed"] == true,
        "3layer cold inc seed failed: {cold_inc_v}"
    );
    print_six_stage("3layer_cold_inc_seed", &cold_inc_v);
    let base_3l_receipt = cold_inc_v["incremental"]["receipt"]["receipt_sha256"]
        .as_str()
        .map(str::to_string);

    let mut rows = Vec::new();

    // Case 1: 3-layer caller-only edit (`Entry.lean`) -> reuses LeafWithin + Guarded!
    let caller_3l = work.path().join("three_layer_caller_edit");
    let edited_entry = format!("-- caller-only proof edit\n{THREE_LAYER_ENTRY_LEAN}");
    let c_3l_caller = write_three_layer_project(&caller_3l, THREE_LAYER_RUST_POS, &edited_entry);
    let (r_caller, _, v_caller_inc) = compare_case_live(
        &bench_env,
        "3layer_caller_only_edit",
        false,
        &c_3l_caller,
        &c_3l_base,
        base_3l_receipt.clone(),
    );
    assert_eq!(v_caller_inc["passed"], true);
    assert_eq!(v_caller_inc["incremental"]["effective_mode"], "incremental");
    assert_eq!(v_caller_inc["incremental"]["metrics"]["reused_modules"], 2);
    assert_eq!(
        v_caller_inc["incremental"]["metrics"]["reverified_modules"],
        1
    );
    rows.push(r_caller);

    // === 2. Multi-Entry Contract (`multi_entry_demo`): Cold vs Warm + EntryA-only + LeafA-only ===
    let me_base = work.path().join("multi_entry_base");
    let c_me_base = write_multi_entry_project(&me_base, MULTI_ENTRY_A_LEAN, MULTI_LEAF_A_LEAN);
    let (me_cold_full_ok, me_cold_full_v) =
        run_cli_verify(&tools, &rt, &full_cache, &c_me_base, &c_me_base, false);
    assert!(
        me_cold_full_ok && me_cold_full_v["passed"] == true,
        "multi_entry cold full failed: {me_cold_full_v}"
    );
    print_six_stage("multi_entry_cold_full", &me_cold_full_v);

    let (me_cold_inc_ok, me_cold_inc_v) =
        run_cli_verify(&tools, &rt, &inc_cache, &c_me_base, &c_me_base, true);
    assert!(
        me_cold_inc_ok && me_cold_inc_v["passed"] == true,
        "multi_entry cold inc seed failed: {me_cold_inc_v}"
    );
    print_six_stage("multi_entry_cold_inc_seed", &me_cold_inc_v);
    let base_me_receipt = me_cold_inc_v["incremental"]["receipt"]["receipt_sha256"]
        .as_str()
        .map(str::to_string);

    // Case 2: Multi-entry caller-only edit (`EntryA.lean`) -> reuses 3/4 modules (LeafA, LeafB, EntryB)!
    let me_edit_a = work.path().join("multi_entry_edit_entry_a");
    let c_me_edit_a = write_multi_entry_project(
        &me_edit_a,
        &format!("-- edit EntryA\n{MULTI_ENTRY_A_LEAN}"),
        MULTI_LEAF_A_LEAN,
    );
    let (r_me_a, _, v_me_a_inc) = compare_case_live(
        &bench_env,
        "multi_entry_caller_a_edit",
        false,
        &c_me_edit_a,
        &c_me_base,
        base_me_receipt.clone(),
    );
    assert_eq!(v_me_a_inc["passed"], true);
    assert_eq!(v_me_a_inc["incremental"]["metrics"]["reused_modules"], 3);
    assert_eq!(
        v_me_a_inc["incremental"]["metrics"]["reverified_modules"],
        1
    );
    rows.push(r_me_a);

    // Case 3: Multi-entry leaf-A edit (`LeafA.lean`) -> re-verifies LeafA+EntryA, STILL reuses LeafB+EntryB (50%)!
    let me_edit_la = work.path().join("multi_entry_edit_leaf_a");
    let c_me_edit_la = write_multi_entry_project(
        &me_edit_la,
        MULTI_ENTRY_A_LEAN,
        &format!("-- edit LeafA\n{MULTI_LEAF_A_LEAN}"),
    );
    let (r_me_la, _, v_me_la_inc) = compare_case_live(
        &bench_env,
        "multi_entry_leaf_a_edit",
        false,
        &c_me_edit_la,
        &c_me_base,
        base_me_receipt,
    );
    assert_eq!(v_me_la_inc["passed"], true);
    assert_eq!(v_me_la_inc["incremental"]["metrics"]["reused_modules"], 2);
    assert_eq!(
        v_me_la_inc["incremental"]["metrics"]["reverified_modules"],
        2
    );
    rows.push(r_me_la);

    // === 3. Negative Equivalence Cases on 3-Layer Corpus ===
    // Case 4 (Negative): Symmetric argument swap `within(end, cutoff, available)` -> BLOCKED identically!
    let neg_swap = work.path().join("neg_arg_swap");
    let swap_rs = THREE_LAYER_RUST_POS.replace(
        "if within(end, available, cutoff) {",
        "if within(end, cutoff, available) {",
    );
    let c_neg_swap = write_three_layer_project(&neg_swap, &swap_rs, THREE_LAYER_ENTRY_LEAN);
    let (r_swap, _, v_swap) = compare_case_live(
        &bench_env,
        "neg_symmetric_arg_swap",
        true,
        &c_neg_swap,
        &c_3l_base,
        base_3l_receipt.clone(),
    );
    assert_eq!(v_swap["passed"], false);
    rows.push(r_swap);

    // Case 5 (Negative): Added unregistered call in entry true branch -> BLOCKED identically!
    let neg_extra = work.path().join("neg_unregistered_call");
    let extra_rs = THREE_LAYER_RUST_POS.replace(
        "    if flag {\n        guarded(end, available, cutoff)",
        "    if flag {\n        let _dup = guarded(end, available, cutoff);\n        guarded(end, available, cutoff)",
    );
    let c_neg_extra = write_three_layer_project(&neg_extra, &extra_rs, THREE_LAYER_ENTRY_LEAN);
    let (r_extra, _, v_extra) = compare_case_live(
        &bench_env,
        "neg_unregistered_call",
        true,
        &c_neg_extra,
        &c_3l_base,
        base_3l_receipt.clone(),
    );
    assert_eq!(v_extra["passed"], false);
    rows.push(r_extra);

    // Case 6 (Negative): Broken MAX early-return guard -> BLOCKED identically & kernels not_run!
    let neg_early = work.path().join("neg_early_return");
    let early_rs = THREE_LAYER_RUST_POS.replace("if end == u32::MAX {", "if end == 0 {");
    let c_neg_early = write_three_layer_project(&neg_early, &early_rs, THREE_LAYER_ENTRY_LEAN);
    let (r_early, _, v_early) = compare_case_live(
        &bench_env,
        "neg_early_return_guard",
        true,
        &c_neg_early,
        &c_3l_base,
        base_3l_receipt.clone(),
    );
    assert_eq!(v_early["passed"], false);
    assert_eq!(v_early["comparator"]["lean_kernel_ran"], false);
    assert_eq!(v_early["comparator"]["nanoda_kernel_ran"], false);
    rows.push(r_early);

    // Case 7 (Negative): Invalidated proof in Entry.lean while LeafWithin & Guarded are cached -> BLOCKED identically!
    let neg_proof = work.path().join("neg_invalidated_proof");
    let bad_entry_lean =
        THREE_LAYER_ENTRY_LEAN.replace("simpa [expectedEntry", "exact False.elim (by trivial) --");
    let c_neg_proof = write_three_layer_project(&neg_proof, THREE_LAYER_RUST_POS, &bad_entry_lean);
    let (r_proof, _, v_proof) = compare_case_live(
        &bench_env,
        "neg_invalidated_proof",
        true,
        &c_neg_proof,
        &c_3l_base,
        base_3l_receipt,
    );
    assert_eq!(v_proof["passed"], false);
    assert_eq!(v_proof["comparator"]["lean_kernel_ran"], false);
    assert_eq!(v_proof["comparator"]["nanoda_kernel_ran"], false);
    rows.push(r_proof);

    // Case 8 (Fallback): Tamper cached `LeafWithin.olean` in inc_cache -> fail-closed fallback to full-group & still PASS!
    let mod_cache_dir = inc_cache.join("incremental/modules/v1");
    let mut tampered_any = false;
    if let Ok(entries) = fs::read_dir(&mod_cache_dir) {
        for entry in entries.flatten() {
            let candidate_olean = entry.path().join("payload/out/Solution/LeafWithin.olean");
            if candidate_olean.is_file() {
                fs::write(&candidate_olean, b"corrupted-olean-bytes").unwrap();
                tampered_any = true;
            }
        }
    }
    assert!(
        tampered_any,
        "expected cached LeafWithin.olean to exist before tamper test"
    );
    let (r_tamper, _, v_tamper_inc) = compare_case_live(
        &bench_env,
        "fallback_corrupt_cached_olean",
        true,
        &c_3l_caller,
        &c_3l_base,
        None,
    );
    assert_eq!(v_tamper_inc["passed"], true);
    assert_eq!(v_tamper_inc["incremental"]["effective_mode"], "full_group");
    assert!(
        v_tamper_inc["incremental"]["metrics"]["fallback_count"]
            .as_u64()
            .unwrap_or(0)
            >= 1
    );
    rows.push(r_tamper);

    // Summarize complete equivalence matrix & benefit gate!
    let summary = summarize_equivalence_matrix(&rows, &BenefitGateConfig::default());
    eprintln!(
        "[gp3-summary] {}",
        serde_json::to_string_pretty(&summary).unwrap()
    );
    assert!(summary.all_equivalent);
    assert_eq!(summary.mismatch_cases, 0);
}
