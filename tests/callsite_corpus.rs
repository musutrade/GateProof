#![forbid(unsafe_code)]

#[path = "common/incremental_equivalence.rs"]
mod incremental_equivalence;

use gateprobes_rust_lean::callsite::{
    build_callsite_inventory, build_function_callers_map, build_group_diagnostics,
    compute_report_digest, diff_callsite_inventories, evaluate_callsite_obligations,
    llbc_walk::walk_llbc_value, parse_translation_json, plan_group_reverification,
    plan_lean_submodule_layout, verify_receipt_binding, ArgOrigin, ArgRoleSpec,
    CallsiteDependencyGraph, CallsiteEvalInput, CallsiteInventoryInput, CallsiteObligationSpec,
    CallsiteViolationKind, DiagnosticAttribution, ExpectedArgOrigin, GroupDiagnosticsInput,
    GroupReverificationInput, KernelRunState, ReceiptExpectation, ReverificationScope,
    VerificationReceipt, BRANCH_PATH_SIGNATURE_VERSION, SUBMODULE_LAYOUT_VERSION,
    TRANSLATION_JSON_SCHEMA_VERSION, VERIFICATION_RECEIPT_SCHEMA,
};
use gateprobes_rust_lean::cli::VerificationMode;
use gateprobes_rust_lean::comparator::render_ephemeral_challenge_for_profile;
use gateprobes_rust_lean::contract::{load_formal_contract, verify_against_baseline};
use gateprobes_rust_lean::runtime::RuntimeProfile;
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

const THREE_LAYER_RUST_STABLE_REFACTOR: &str = r#"
// Added doc comment and blank lines plus local let extraction and reordered match arms.

pub fn within(end: u32, available: u32, cutoff: u32) -> bool {
    let lo = available <= end;
    let hi = end <= cutoff;
    lo && hi
}

pub fn guarded(end: u32, available: u32, cutoff: u32) -> Option<u32> {
    if end == u32::MAX {
        return None;
    }
    let e_arg = end;
    let a_arg = available;
    let c_arg = cutoff;
    if within(e_arg, a_arg, c_arg) {
        Some(end + 1)
    } else {
        None
    }
}

pub fn entry(flag: bool, end: u32, available: u32, cutoff: u32) -> Option<u32> {
    match flag {
        true => guarded(end, available, cutoff),
        false => {
            let first = guarded(end, available, cutoff);
            match first {
                None => None,
                Some(v) => guarded(v, available, cutoff),
            }
        }
    }
}
"#;

const HELPERS_LEAN: &str = r#"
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

const LEAF_WITHIN_LEAN: &str = r#"
open callsite_demo

@[step]
theorem within_spec (e avail cut : Std.U32) :
    WP.spec (within e avail cut) (fun r => r = expectedWithin e avail cut) := by
  unfold within expectedWithin
  split <;> simp_all
#print axioms within_spec
"#;

const GUARDED_LEAN: &str = r#"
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

const ENTRY_LEAN: &str = r#"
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

fn three_layer_contract_toml(mode: &str) -> String {
    format!(
        r#"version = 1
mode = "{mode}"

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
pre_predicate = "e != u32::MAX"
post_predicate = "r = expectedWithin e avail cut"
result_spec = "expectedGuarded"
arg_roles = [
  {{ position = 0, role = "end_ts", expected_origin = {{ kind = "caller_param", index = 0 }} }},
  {{ position = 1, role = "available_ts", expected_origin = {{ kind = "caller_param", index = 1 }} }},
  {{ position = 2, role = "cutoff_ts", expected_origin = {{ kind = "caller_param", index = 2 }} }},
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
result_spec = "expectedEntry"
arg_roles = [
  {{ position = 0, role = "end_ts", expected_origin = {{ kind = "caller_param", index = 1 }} }},
  {{ position = 1, role = "available_ts", expected_origin = {{ kind = "caller_param", index = 2 }} }},
  {{ position = 2, role = "cutoff_ts", expected_origin = {{ kind = "caller_param", index = 3 }} }},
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
result_spec = "expectedEntry"
arg_roles = [
  {{ position = 0, role = "end_ts", expected_origin = {{ kind = "caller_param", index = 1 }} }},
  {{ position = 1, role = "available_ts", expected_origin = {{ kind = "caller_param", index = 2 }} }},
  {{ position = 2, role = "cutoff_ts", expected_origin = {{ kind = "caller_param", index = 3 }} }},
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
result_spec = "expectedEntry"
arg_roles = [
  {{ position = 0, role = "chained_end", expected_origin = {{ kind = "call_result_field", obligation_id = "entry_false_guarded_0", variant = 1, field = 0 }} }},
  {{ position = 1, role = "available_ts", expected_origin = {{ kind = "caller_param", index = 2 }} }},
  {{ position = 2, role = "cutoff_ts", expected_origin = {{ kind = "caller_param", index = 3 }} }},
]
"#
    )
}

fn write_three_layer_project(root: &Path, rust_src: &str, mode: &str) -> PathBuf {
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("proofs")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"callsite_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), rust_src).unwrap();
    fs::write(root.join("proofs/Helpers.lean"), HELPERS_LEAN).unwrap();
    fs::write(root.join("proofs/LeafWithin.lean"), LEAF_WITHIN_LEAN).unwrap();
    fs::write(root.join("proofs/Guarded.lean"), GUARDED_LEAN).unwrap();
    fs::write(root.join("proofs/Entry.lean"), ENTRY_LEAN).unwrap();
    let contract_path = root.join("proofs/formal-contract.toml");
    fs::write(&contract_path, three_layer_contract_toml(mode)).unwrap();
    contract_path
}

#[test]
fn callsite_contract_baseline_anti_downgrade_and_spec_isolation() {
    let base_dir = tempdir().unwrap();
    let cand_dir = tempdir().unwrap();
    let base_path = write_three_layer_project(base_dir.path(), THREE_LAYER_RUST_POS, "critical");
    let cand_path = write_three_layer_project(cand_dir.path(), THREE_LAYER_RUST_POS, "critical");

    let base = load_formal_contract(&base_path).unwrap();
    let cand_ok = load_formal_contract(&cand_path).unwrap();
    let ok_audit = verify_against_baseline(&base, cand_ok.mode, Some(&cand_ok));
    assert!(ok_audit.passed, "violations: {:?}", ok_audit.violations);

    // Spec/Challenge import closure MUST NOT import Solution or Solution.*.
    let challenge =
        render_ephemeral_challenge_for_profile(&base, "callsite_demo", RuntimeProfile::AeneasCore);
    assert!(challenge.contains("import Model"));
    assert!(!challenge.contains("import Solution"));

    // Submodule layout preserves leaf -> mid -> entry topological order.
    let layout =
        plan_lean_submodule_layout(&base.spec_modules, &[], &base.callsites, None).unwrap();
    assert_eq!(layout.layout_version, SUBMODULE_LAYOUT_VERSION);
    assert_eq!(layout.modules.len(), 3);
    assert_eq!(layout.modules[0].module_name, "Solution.LeafWithin");
    assert_eq!(layout.modules[1].module_name, "Solution.Guarded");
    assert_eq!(layout.modules[2].module_name, "Solution.Entry");

    // Candidate cannot weaken pre_predicate, delete callsite obligation, disable callsite_policy,
    // remove spec_modules, or self-approve new callsites/primitives.
    let mut weakened = three_layer_contract_toml("critical");
    weakened = weakened.replace(
        "pre_predicate = \"e != u32::MAX\"",
        "pre_predicate = \"e < 10\"",
    );
    weakened = weakened.replace(
        "enabled = true\nsubmodule_layout = true",
        "enabled = false\nsubmodule_layout = false",
    );
    fs::write(&cand_path, weakened).unwrap();
    let cand_weak = load_formal_contract(&cand_path).unwrap();
    let weak_audit = verify_against_baseline(&base, cand_weak.mode, Some(&cand_weak));
    assert!(!weak_audit.passed);
    let joined = weak_audit.violations.join("\n");
    assert!(joined.contains("callsite_policy.enabled disabled"));
    assert!(joined.contains("guarded_within_0"));

    // Candidate self-approving a new callsite obligation is rejected.
    let mut extra = three_layer_contract_toml("critical");
    extra.push_str(
        r#"
[[callsites]]
obligation_id = "candidate_self_added"
entry = "callsite_demo::entry"
caller = "callsite_demo::entry"
callee = "callsite_demo::guarded"
branch_path_signature = "bool:true"
ordinal_in_branch = 1
theorem = "entry_spec"
"#,
    );
    fs::write(&cand_path, extra).unwrap();
    let cand_extra = load_formal_contract(&cand_path).unwrap();
    let extra_audit = verify_against_baseline(&base, cand_extra.mode, Some(&cand_extra));
    assert!(!extra_audit.passed);
    assert!(extra_audit
        .violations
        .iter()
        .any(|v| v.contains("unapproved callsite obligation `candidate_self_added`")));
}

#[test]
fn callsite_branch_signature_positive_and_negative_corpus() {
    let tj_bytes = serde_json::to_vec(&serde_json::json!({
        "aeneas_version": "build-cfd79c8",
        "charon_version": "0.1.333",
        "crate": "sig_demo",
        "functions": [
            { "def_id": 0, "lean_name": "sig_demo.leaf", "extract_name": "sig_demo.leaf", "lean_file": "F.lean", "rust_name": "sig_demo::leaf", "is_local": true, "is_opaque": false, "can_fail": false, "can_diverge": false, "is_rec": false },
            { "def_id": 1, "lean_name": "sig_demo.top", "extract_name": "sig_demo.top", "lean_file": "F.lean", "rust_name": "sig_demo::top", "is_local": true, "is_opaque": false, "can_fail": false, "can_diverge": false, "is_rec": false }
        ],
        "types": [], "globals": [], "trait_decls": [], "trait_impls": []
    }))
    .unwrap();
    let tj = parse_translation_json(&tj_bytes, "sig_demo", "").unwrap();

    // Baseline: `if flag { leaf(a, b) } else { return 0 }` (LLBC bool:false + fallback:0).
    let llbc_if: Value = serde_json::from_str(
        r#"{
        "charon_version": "0.1.333", "has_errors": false,
        "translated": {
            "crate_name": "sig_demo", "files": [], "type_decls": [],
            "fun_decls": [
                { "item_meta": { "is_local": true, "name": [{ "Ident": ["sig_demo", 0] }, { "Ident": ["leaf", 0] }] },
                  "body": { "Structured": { "locals": { "arg_count": 2, "locals": [] }, "body": { "statements": [{ "kind": "Return" }] } } } },
                { "item_meta": { "is_local": true, "name": [{ "Ident": ["sig_demo", 0] }, { "Ident": ["top", 0] }] },
                  "body": { "Structured": { "locals": { "arg_count": 3, "locals": [] }, "body": { "statements": [
                    { "id": 1, "kind": { "Switch": {
                        "data": { "branches": [[{ "Value": [1, [{ "Bool": false }]] }, 1]], "fallback": 0 },
                        "branches": [
                            { "statements": [] },
                            { "statements": [{ "kind": "Return" }] }
                        ]
                    }}},
                    { "id": 2, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 0 } } }, "args": [{ "Move": { "kind": { "Local": 2 } } }, { "Move": { "kind": { "Local": 3 } } }] }, "dest": { "kind": { "Local": 0 } } } } },
                    { "kind": "Return" }
                  ]}}}
                }
            ]
        }}"#,
    )
    .unwrap();

    // Positive refactor: `match flag { true => { let x = a; let y = b; leaf(x, y) }, false => 0 }`
    // Different block/stmt IDs, explicit match bool arms, local let extraction -> IDENTICAL anchor!
    let llbc_match: Value = serde_json::from_str(
        r#"{
        "charon_version": "0.1.333", "has_errors": false,
        "translated": {
            "crate_name": "sig_demo", "files": [], "type_decls": [],
            "fun_decls": [
                { "item_meta": { "is_local": true, "name": [{ "Ident": ["sig_demo", 0] }, { "Ident": ["leaf", 0] }] },
                  "body": { "Structured": { "locals": { "arg_count": 2, "locals": [] }, "body": { "statements": [{ "kind": "Return" }] } } } },
                { "item_meta": { "is_local": true, "name": [{ "Ident": ["sig_demo", 0] }, { "Ident": ["top", 0] }] },
                  "body": { "Structured": { "locals": { "arg_count": 3, "locals": [] }, "body": { "statements": [
                    { "id": 99, "kind": { "Switch": {
                        "data": { "branches": [[{ "Value": [5, [{ "Bool": true }]] }, 0], [{ "Value": [6, [{ "Bool": false }]] }, 1]], "fallback": null },
                        "branches": [
                            { "statements": [
                                { "id": 100, "kind": { "Assign": [{ "kind": { "Local": 4 } }, { "Use": [{ "Copy": [{ "kind": { "Local": 2 } }] }] }] } },
                                { "id": 101, "kind": { "Assign": [{ "kind": { "Local": 5 } }, { "Use": [{ "Copy": [{ "kind": { "Local": 3 } }] }] }] } },
                                { "id": 102, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 0 } } }, "args": [{ "Move": { "kind": { "Local": 4 } } }, { "Move": { "kind": { "Local": 5 } } }] }, "dest": { "kind": { "Local": 0 } } } } },
                                { "kind": "Return" }
                            ]},
                            { "statements": [{ "kind": "Return" }] }
                        ]
                    }}}
                  ]}}}
                }
            ]
        }}"#,
    )
    .unwrap();

    // Negative structural change: call moved to false branch -> anchor DIFFERS!
    let llbc_moved: Value = serde_json::from_str(
        r#"{
        "charon_version": "0.1.333", "has_errors": false,
        "translated": {
            "crate_name": "sig_demo", "files": [], "type_decls": [],
            "fun_decls": [
                { "item_meta": { "is_local": true, "name": [{ "Ident": ["sig_demo", 0] }, { "Ident": ["leaf", 0] }] },
                  "body": { "Structured": { "locals": { "arg_count": 2, "locals": [] }, "body": { "statements": [{ "kind": "Return" }] } } } },
                { "item_meta": { "is_local": true, "name": [{ "Ident": ["sig_demo", 0] }, { "Ident": ["top", 0] }] },
                  "body": { "Structured": { "locals": { "arg_count": 3, "locals": [] }, "body": { "statements": [
                    { "id": 99, "kind": { "Switch": {
                        "data": { "branches": [[{ "Value": [5, [{ "Bool": true }]] }, 0], [{ "Value": [6, [{ "Bool": false }]] }, 1]], "fallback": null },
                        "branches": [
                            { "statements": [{ "kind": "Return" }] },
                            { "statements": [
                                { "id": 102, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 0 } } }, "args": [{ "Move": { "kind": { "Local": 2 } } }, { "Move": { "kind": { "Local": 3 } } }] }, "dest": { "kind": { "Local": 0 } } } } },
                                { "kind": "Return" }
                            ]}
                        ]
                    }}}
                  ]}}}
                }
            ]
        }}"#,
    )
    .unwrap();

    let sig_decls = vec![
        gateprobes_rust_lean::extract::ExtractedLeanDecl {
            lean_fqn: "sig_demo.leaf".to_string(),
            module_name: "SigDemo.Extraction.Funs".to_string(),
            rust_doc_path: None,
            source_file: Some("src/lib.rs".to_string()),
            source_line: Some(1),
            source_col: Some(0),
        },
        gateprobes_rust_lean::extract::ExtractedLeanDecl {
            lean_fqn: "sig_demo.top".to_string(),
            module_name: "SigDemo.Extraction.Funs".to_string(),
            rust_doc_path: None,
            source_file: Some("src/lib.rs".to_string()),
            source_line: Some(2),
            source_col: Some(0),
        },
    ];
    let inv_if = build_callsite_inventory(&CallsiteInventoryInput {
        llbc_walk: &walk_llbc_value(&llbc_if, "sig_demo", "", &[]).unwrap(),
        translation: &tj,
        extracted_decls: &sig_decls,
        entries: &["sig_demo::top".to_string()],
        function_theorems: &BTreeMap::new(),
        helper_modules: &[],
        model_deps: &[],
    });
    assert!(inv_if.mapping_errors.is_empty());
    let inv_match = build_callsite_inventory(&CallsiteInventoryInput {
        llbc_walk: &walk_llbc_value(&llbc_match, "sig_demo", "", &[]).unwrap(),
        translation: &tj,
        extracted_decls: &sig_decls,
        entries: &["sig_demo::top".to_string()],
        function_theorems: &BTreeMap::new(),
        helper_modules: &[],
        model_deps: &[],
    });
    assert!(inv_match.mapping_errors.is_empty());
    let inv_moved = build_callsite_inventory(&CallsiteInventoryInput {
        llbc_walk: &walk_llbc_value(&llbc_moved, "sig_demo", "", &[]).unwrap(),
        translation: &tj,
        extracted_decls: &sig_decls,
        entries: &["sig_demo::top".to_string()],
        function_theorems: &BTreeMap::new(),
        helper_modules: &[],
        model_deps: &[],
    });
    assert!(inv_moved.mapping_errors.is_empty());

    assert!(!diff_callsite_inventories(&inv_if, &inv_match).has_changes());
    assert_eq!(inv_if.callsites[0].anchor, inv_match.callsites[0].anchor);
    assert_eq!(
        inv_if.callsites[0].arg_origins,
        inv_match.callsites[0].arg_origins
    );
    assert_eq!(
        inv_if.callsites[0].arg_origins,
        vec![
            ArgOrigin::Param {
                index: 1,
                name: None
            },
            ArgOrigin::Param {
                index: 2,
                name: None
            }
        ]
    );

    let moved_diff = diff_callsite_inventories(&inv_if, &inv_moved);
    assert!(moved_diff.has_changes());
    assert_eq!(moved_diff.removed_callsites.len(), 1);
    assert_eq!(moved_diff.added_callsites.len(), 1);

    // Arg-role constraint still catches swapped args even when Pre_f = True.
    let spec = vec![CallsiteObligationSpec {
        obligation_id: "top_leaf_0".to_string(),
        entry: "sig_demo::top".to_string(),
        caller: "sig_demo::top".to_string(),
        callee: "sig_demo::leaf".to_string(),
        branch_path_signature: "bool:true".to_string(),
        ordinal_in_branch: 0,
        theorem: "top_spec".to_string(),
        callee_theorem: None,
        pre_predicate: Some("True".to_string()),
        post_predicate: None,
        result_spec: None,
        forbid_panic_as_reject: true,
        arg_roles: vec![
            ArgRoleSpec {
                position: 0,
                role: "available".to_string(),
                expected_origin: ExpectedArgOrigin::CallerParam { index: 1 },
            },
            ArgRoleSpec {
                position: 1,
                role: "cutoff".to_string(),
                expected_origin: ExpectedArgOrigin::CallerParam { index: 2 },
            },
        ],
    }];
    let proved = BTreeSet::from(["top_spec".to_string()]);
    assert!(
        evaluate_callsite_obligations(&CallsiteEvalInput {
            inventory: &inv_match,
            specs: &spec,
            proved_theorems: &proved,
            runtime_profile: RuntimeProfile::AeneasCore,
        })
        .passed
    );

    let mut swapped = inv_match.clone();
    swapped.callsites[0].arg_origins.swap(0, 1);
    let swap_res = evaluate_callsite_obligations(&CallsiteEvalInput {
        inventory: &swapped,
        specs: &spec,
        proved_theorems: &proved,
        runtime_profile: RuntimeProfile::AeneasCore,
    });
    assert!(!swap_res.passed);
    assert!(swap_res
        .violations
        .iter()
        .any(|v| v.kind == CallsiteViolationKind::ArgRoleViolation));
}

#[test]
fn callsite_leaf_edit_covers_two_upstream_layers_and_receipt_prevents_replay() {
    let mut callees = BTreeMap::new();
    callees.insert(
        "callsite_demo::entry".to_string(),
        BTreeSet::from(["callsite_demo::guarded".to_string()]),
    );
    callees.insert(
        "callsite_demo::guarded".to_string(),
        BTreeSet::from(["callsite_demo::within".to_string()]),
    );
    callees.insert("callsite_demo::within".to_string(), BTreeSet::new());
    let callers = build_function_callers_map(&callees);
    let mut thm_fns = BTreeMap::new();
    thm_fns.insert(
        "within_spec".to_string(),
        BTreeSet::from(["callsite_demo::within".to_string()]),
    );
    thm_fns.insert(
        "guarded_spec".to_string(),
        BTreeSet::from(["callsite_demo::guarded".to_string()]),
    );
    thm_fns.insert(
        "entry_spec".to_string(),
        BTreeSet::from(["callsite_demo::entry".to_string()]),
    );
    let graph = CallsiteDependencyGraph {
        entries: vec!["callsite_demo::entry".to_string()],
        function_callees: callees,
        function_callers: callers,
        theorem_functions: thm_fns,
        ..CallsiteDependencyGraph::default()
    };

    let dec = plan_group_reverification(&GroupReverificationInput {
        baseline_graph: &graph,
        candidate_graph: &graph,
        changed_functions: &BTreeSet::from(["callsite_demo::within".to_string()]),
        model_or_spec_or_tool_changed: false,
        scope_unclear: false,
    });
    assert_eq!(dec.scope, ReverificationScope::AffectedContractGroup);
    assert_eq!(dec.selected_functions.len(), 3);
    assert_eq!(dec.selected_theorems.len(), 3);

    // Receipt binds model + translation.json + inventory + profile; stale or cross-model fails.
    let mut receipt = VerificationReceipt {
        schema: VERIFICATION_RECEIPT_SCHEMA.to_string(),
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::AeneasCore,
        passed: true,
        candidate_sources_sha256: Some("src1".to_string()),
        candidate_contract_sha256: Some("c1".to_string()),
        baseline_contract_sha256: Some("b1".to_string()),
        model_lean_sha256: Some("m1".to_string()),
        translation_json_sha256: Some("t1".to_string()),
        translation_json_schema_version: Some(TRANSLATION_JSON_SCHEMA_VERSION.to_string()),
        aeneas_version: Some("build-cfd79c8".to_string()),
        branch_path_signature_version: Some(BRANCH_PATH_SIGNATURE_VERSION.to_string()),
        callsite_inventory_sha256: Some("inv1".to_string()),
        toolchain_digest_sha256: "tc1".to_string(),
        runtime_bundle_sha256: Some("rt1".to_string()),
        report_digest_sha256: String::new(),
    };
    receipt.report_digest_sha256 = compute_report_digest(&receipt);
    let exp = ReceiptExpectation {
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::AeneasCore,
        candidate_sources_sha256: Some("src1"),
        candidate_contract_sha256: Some("c1"),
        baseline_contract_sha256: Some("b1"),
        model_lean_sha256: Some("m1"),
        translation_json_sha256: Some("t1"),
        callsite_inventory_sha256: Some("inv1"),
        toolchain_digest_sha256: "tc1",
        runtime_bundle_sha256: Some("rt1"),
    };
    verify_receipt_binding(&receipt, &exp).unwrap();
    assert!(verify_receipt_binding(
        &receipt,
        &ReceiptExpectation {
            runtime_profile: RuntimeProfile::MinimalPrelude,
            ..exp
        }
    )
    .is_err());

    // Group diagnostics when comparator did not run records kernels as not_run.
    let gd = build_group_diagnostics(&GroupDiagnosticsInput {
        mode: VerificationMode::Critical,
        required_theorems: &["entry_spec".to_string()],
        proved_theorems: &BTreeSet::new(),
        comparator: None,
        solution_compile_output: "",
        solution_sources: &[],
        dep_graph: Some(&graph),
        callsite_specs: &[],
        callsite_eval: None,
        whole_group_passed: false,
    });
    assert!(!gd.whole_group_passed);
    assert_eq!(gd.lean_kernel_state, KernelRunState::NotRun);
    assert_eq!(gd.nanoda_kernel_state, KernelRunState::NotRun);
    assert_eq!(
        gd.theorem_diagnostics[0].attribution,
        DiagnosticAttribution::NotRun
    );
}

fn run_live_verify(
    tools_dir: &Path,
    runtime_bundle: &Path,
    cache_dir: &Path,
    contract: &Path,
    baseline: &Path,
    mode_override: Option<&str>,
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
    ]);
    if let Some(m) = mode_override {
        cmd.args(["--mode", m]);
    }
    let out = cmd.output().expect("execute gateprobes-rust-lean verify");
    let json: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON stdout ({e}):\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out.status.success(), json)
}

#[test]
fn live_dual_kernel_three_layer_positive_refactor_and_negative_matrix() {
    let Some((tools_dir, runtime_bundle)) = live_tools_and_runtime() else {
        eprintln!(
            "skipping live callsite corpus test: set RUST_LEAN_TOOLS_DIR and RUST_LEAN_RUNTIME_DIR"
        );
        return;
    };
    let cache_tmp = tempdir().unwrap();
    let cache_dir = cache_tmp.path().join("gp2-cache");

    // 1. Positive 3-layer critical run with submodule .olean layout -> 5/5 dual-kernel PASS!
    let pos_dir = tempdir().unwrap();
    let pos_contract = write_three_layer_project(pos_dir.path(), THREE_LAYER_RUST_POS, "critical");
    let (ok, rep) = run_live_verify(
        &tools_dir,
        &runtime_bundle,
        &cache_dir,
        &pos_contract,
        &pos_contract,
        None,
    );
    assert!(ok && rep["passed"] == true, "positive failed: {rep}");
    assert_eq!(rep["summary"]["verified_theorems"], 5);
    assert_eq!(rep["summary"]["pending_obligation_count"], 0);
    assert_eq!(rep["comparator"]["lean_kernel_accepted"], true);
    assert_eq!(rep["comparator"]["nanoda_kernel_accepted"], true);
    assert_eq!(rep["callsite_evaluation"]["passed"], true);
    assert_eq!(
        rep["callsite_evaluation"]["summary"]["passed_obligations"],
        4
    );
    assert_eq!(
        rep["submodule_layout"]["modules"].as_array().unwrap().len(),
        3
    );
    assert_eq!(rep["receipt"]["passed"], true);
    let pos_model_sha = rep["inputs"]["model_lean_sha256"]
        .as_str()
        .unwrap()
        .to_string();
    let pos_inv_sha = rep["inputs"]["callsite_inventory_sha256"]
        .as_str()
        .unwrap()
        .to_string();

    // 2. Unified strict & critical model and obligations (strict contract + strict baseline).
    let strict_dir = tempdir().unwrap();
    let strict_contract =
        write_three_layer_project(strict_dir.path(), THREE_LAYER_RUST_POS, "strict");
    let (s_ok, s_rep) = run_live_verify(
        &tools_dir,
        &runtime_bundle,
        &cache_dir,
        &strict_contract,
        &strict_contract,
        None,
    );
    assert!(s_ok && s_rep["passed"] == true, "strict failed: {s_rep}");
    assert_eq!(
        s_rep["inputs"]["model_lean_sha256"].as_str().unwrap(),
        pos_model_sha
    );
    assert_eq!(
        s_rep["inputs"]["callsite_inventory_sha256"]
            .as_str()
            .unwrap(),
        pos_inv_sha
    );

    // 3. Positive branch_path_signature refactor (comments + let extraction + match rewrite + arm reorder) -> STILL PASSES 5/5!
    let ref_dir = tempdir().unwrap();
    let ref_contract =
        write_three_layer_project(ref_dir.path(), THREE_LAYER_RUST_STABLE_REFACTOR, "critical");
    let (r_ok, r_rep) = run_live_verify(
        &tools_dir,
        &runtime_bundle,
        &cache_dir,
        &ref_contract,
        &pos_contract,
        None,
    );
    assert!(
        r_ok && r_rep["passed"] == true,
        "stable refactor failed: {r_rep}"
    );
    assert_eq!(
        r_rep["callsite_evaluation"]["summary"]["passed_obligations"],
        4
    );

    // 4. Swapped symmetric arguments: within(end, cutoff, available) -> BLOCKED by arg_role_violation!
    let swap_rs = THREE_LAYER_RUST_POS.replace(
        "if within(end, available, cutoff) {",
        "if within(end, cutoff, available) {",
    );
    let swap_dir = tempdir().unwrap();
    let swap_contract = write_three_layer_project(swap_dir.path(), &swap_rs, "critical");
    let (sw_ok, sw_rep) = run_live_verify(
        &tools_dir,
        &runtime_bundle,
        &cache_dir,
        &swap_contract,
        &pos_contract,
        None,
    );
    assert!(!sw_ok && sw_rep["passed"] == false);
    assert!(
        sw_rep["callsite_evaluation"]["summary"]["arg_role_violations"]
            .as_u64()
            .unwrap()
            >= 2
    );

    // 5. Added unregistered call in entry true branch (4 -> 5 calls) -> BLOCKED by unregistered_callsite!
    let extra_rs = THREE_LAYER_RUST_POS.replace(
        "    if flag {\n        guarded(end, available, cutoff)",
        "    if flag {\n        let _unused = guarded(end, available, cutoff);\n        guarded(end, available, cutoff)",
    );
    let extra_dir = tempdir().unwrap();
    let extra_contract = write_three_layer_project(extra_dir.path(), &extra_rs, "critical");
    let (ex_ok, ex_rep) = run_live_verify(
        &tools_dir,
        &runtime_bundle,
        &cache_dir,
        &extra_contract,
        &pos_contract,
        None,
    );
    assert!(!ex_ok && ex_rep["passed"] == false);
    assert_eq!(
        ex_rep["callsite_evaluation"]["summary"]["unregistered_callsites"],
        1
    );

    // 6. Semantic fault: broken MAX early-return guard -> whole-group fail-closed + primary_failure vs blocked_by_dependency + kernels not_run!
    let bad_max_rs = THREE_LAYER_RUST_POS.replace("if end == u32::MAX {", "if end == 0 {");
    let max_dir = tempdir().unwrap();
    let max_contract = write_three_layer_project(max_dir.path(), &bad_max_rs, "critical");
    let (m_ok, m_rep) = run_live_verify(
        &tools_dir,
        &runtime_bundle,
        &cache_dir,
        &max_contract,
        &pos_contract,
        None,
    );
    assert!(!m_ok && m_rep["passed"] == false);
    assert_eq!(m_rep["group_diagnostics"]["lean_kernel_state"], "not_run");
    assert_eq!(m_rep["group_diagnostics"]["nanoda_kernel_state"], "not_run");
    assert!(
        m_rep["group_diagnostics"]["primary_failure_count"]
            .as_u64()
            .unwrap()
            >= 1
    );

    // 7. Deleted edge / inline bypass (inline within into guarded) -> BLOCKED by missing_callsites!
    let inline_rs = THREE_LAYER_RUST_POS.replace(
        "if within(end, available, cutoff) {",
        "if available <= end && end <= cutoff {",
    );
    let inl_dir = tempdir().unwrap();
    let inl_contract = write_three_layer_project(inl_dir.path(), &inline_rs, "critical");
    let (i_ok, i_rep) = run_live_verify(
        &tools_dir,
        &runtime_bundle,
        &cache_dir,
        &inl_contract,
        &pos_contract,
        None,
    );
    assert!(!i_ok && i_rep["passed"] == false);
    assert_eq!(
        i_rep["callsite_evaluation"]["summary"]["missing_callsites"],
        1
    );

    // 8. Normal reject changed to panic -> BLOCKED!
    let panic_rs = THREE_LAYER_RUST_POS.replace(
        "if end == u32::MAX {\n        return None;\n    }",
        "if end == u32::MAX {\n        panic!(\"overflow\");\n    }",
    );
    let pan_dir = tempdir().unwrap();
    let pan_contract = write_three_layer_project(pan_dir.path(), &panic_rs, "critical");
    let (p_ok, p_rep) = run_live_verify(
        &tools_dir,
        &runtime_bundle,
        &cache_dir,
        &pan_contract,
        &pos_contract,
        None,
    );
    assert!(!p_ok && p_rep["passed"] == false);
}
