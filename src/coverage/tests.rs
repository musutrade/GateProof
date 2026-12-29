#![cfg(test)]

use super::*;
use tempfile::tempdir;

#[test]
fn syn_scanner_disambiguates_same_name_across_modules_and_tracks_cfg() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"demo-crate\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        "pub mod a;\npub mod b;\n#[cfg(test)]\nmod tests { fn helper() {} }\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("src/a.rs"),
        "pub fn eval(x: u32) -> u32 { x }\n#[cfg(not(hax))]\npub fn hidden(x: u32) -> u32 { x }\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("src/b.rs"),
        "pub fn eval(x: u32) -> u32 { x }\n",
    )
    .unwrap();

    let scanned =
        scan_rust_crate_functions(dir.path(), "demo_crate", &CoverageConfig::default()).unwrap();
    assert!(scanned.contains_key("demo_crate::a::eval"));
    assert!(scanned.contains_key("demo_crate::b::eval"));
    assert!(scanned.contains_key("demo_crate::a::hidden"));
    assert!(!scanned.contains_key("demo_crate::tests::helper"));
    assert_eq!(
        scanned["demo_crate::a::hidden"].cfg_attrs,
        vec!["#[cfg(not(hax))]"]
    );
}

#[test]
fn llbc_parser_rejects_missing_malformed_has_errors_and_crate_mismatch() {
    let dir = tempdir().unwrap();
    let empty = BTreeMap::new();
    assert!(parse_charon_llbc_functions(dir.path(), "demo", &empty).is_err());

    let llbc_dir = dir.path().join("proofs/lean/llbc");
    fs::create_dir_all(&llbc_dir).unwrap();
    fs::write(llbc_dir.join("demo.llbc"), "{ not valid json").unwrap();
    assert!(parse_charon_llbc_functions(dir.path(), "demo", &empty).is_err());

    fs::write(
            llbc_dir.join("demo.llbc"),
            r#"{"charon_version":"0.1.333","has_errors":true,"translated":{"crate_name":"demo","fun_decls":[]}}"#,
        )
        .unwrap();
    assert!(parse_charon_llbc_functions(dir.path(), "demo", &empty)
        .unwrap_err()
        .to_string()
        .contains("has_errors = true"));

    fs::write(
            llbc_dir.join("demo.llbc"),
            r#"{"charon_version":"0.1.333","has_errors":false,"translated":{"crate_name":"other","fun_decls":[]}}"#,
        )
        .unwrap();
    assert!(parse_charon_llbc_functions(dir.path(), "demo", &empty)
        .unwrap_err()
        .to_string()
        .contains("contradicts target crate"));
}

#[test]
fn coverage_blocks_ungrounded_new_mapping_and_accepts_transitive_llbc_dependency() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("proofs")).unwrap();
    fs::write(dir.path().join("proofs/Spec.lean"), "").unwrap();
    let contract_path = dir.path().join("proofs/formal-contract.toml");
    fs::write(
        &contract_path,
        r#"version = 1
mode = "strict"
[lean]
specs = ["proofs/Spec.lean"]
[[theorems]]
name = "outer_ok"
open_namespaces = ["demo"]
statement = "theorem outer_ok (x : UInt32) : demo.outer x = ok true"
[[obligations]]
function = "demo::outer"
theorems = ["outer_ok"]
[[obligations]]
function = "demo::inner"
theorems = ["outer_ok"]
[[obligations]]
function = "demo::unrelated"
theorems = ["outer_ok"]
"#,
    )
    .unwrap();
    let contract = crate::contract::load_formal_contract(&contract_path).unwrap();

    let mut syn_fns = BTreeMap::new();
    for (name, line) in [
        ("demo::outer", 1),
        ("demo::inner", 2),
        ("demo::unrelated", 3),
    ] {
        syn_fns.insert(
            name.into(),
            SynFunctionInfo {
                path: name.into(),
                rel_file: "src/lib.rs".into(),
                fn_name: name.rsplit("::").next().unwrap().into(),
                is_inherent_impl: false,
                is_trait_impl: false,
                self_type: None,
                trait_path: None,
                line,
                col: 0,
                is_public: true,
                cfg_attrs: Vec::new(),
            },
        );
    }
    let mut llbc_fns = BTreeMap::new();
    llbc_fns.insert(
        "demo::outer".into(),
        LlbcFunctionInfo {
            path: "demo::outer".into(),
            rel_file: Some("src/lib.rs".into()),
            line: Some(1),
            col: Some(0),
            trait_path: None,
            self_type_path: None,
            synthetic_trait_impl: false,
            direct_callees: BTreeSet::from(["demo::inner".to_string()]),
        },
    );
    llbc_fns.insert(
        "demo::inner".into(),
        LlbcFunctionInfo {
            path: "demo::inner".into(),
            rel_file: Some("src/lib.rs".into()),
            line: Some(2),
            col: Some(0),
            trait_path: None,
            self_type_path: None,
            synthetic_trait_impl: false,
            direct_callees: BTreeSet::new(),
        },
    );
    llbc_fns.insert(
        "demo::unrelated".into(),
        LlbcFunctionInfo {
            path: "demo::unrelated".into(),
            rel_file: Some("src/lib.rs".into()),
            line: Some(3),
            col: Some(0),
            trait_path: None,
            self_type_path: None,
            synthetic_trait_impl: false,
            direct_callees: BTreeSet::new(),
        },
    );

    let proved = BTreeSet::from(["outer_ok".to_string()]);
    let elaborated = BTreeMap::from([(
        "outer_ok".to_string(),
        BTreeSet::from(["demo.outer".to_string(), "Eq".to_string()]),
    )]);
    let lean_consts = BTreeMap::new();
    let report = evaluate_obligation_coverage(&CoverageEvalInput {
        contract: &contract,
        baseline_contract: None,
        syn_fns: &syn_fns,
        llbc_fns: &llbc_fns,
        llbc_path: None,
        skipped_derived_helper_impls: &[],
        lean_const_by_function: &lean_consts,
        proved_theorems: &proved,
        elaborated_type_constants: &elaborated,
    });
    assert!(!report.passed);
    assert_eq!(
        report.summary.contract_covered_theorems_verified_functions,
        2
    );
    assert_eq!(report.summary.ungrounded_mappings, 1);
    assert!(report
        .pending_obligations
        .iter()
        .any(|p| p.function == "demo::unrelated"));
    let inner = report
        .functions
        .iter()
        .find(|f| f.function == "demo::inner")
        .unwrap();
    assert_eq!(inner.mapping_grounding, "transitive_llbc_call");
    assert_eq!(inner.line, Some(2));
    assert_eq!(inner.col, Some(0));
    let pend = report
        .pending_obligations
        .iter()
        .find(|p| p.function == "demo::unrelated")
        .unwrap();
    assert_eq!(pend.file.as_deref(), Some("src/lib.rs"));
    assert_eq!(pend.line, Some(3));
    assert_eq!(pend.col, Some(0));
}

#[test]
fn separates_mapped_unproved_from_unmapped_gaps() {
    let dir = tempdir().unwrap();
    let contract_path = dir.path().join("formal-contract.toml");
    fs::create_dir_all(dir.path().join("proofs")).unwrap();
    fs::write(dir.path().join("proofs/Spec.lean"), "").unwrap();
    fs::write(
        &contract_path,
        r#"
version = 1
mode = "critical"
[lean]
specs = ["proofs/Spec.lean"]
[[theorems]]
name = "outer_ok"
statement = "theorem outer_ok : True"
[[obligations]]
function = "demo::outer"
theorems = ["outer_ok"]
"#,
    )
    .unwrap();
    let contract = crate::contract::load_formal_contract(&contract_path).unwrap();
    let mut syn_fns = BTreeMap::new();
    syn_fns.insert(
        "demo::outer".into(),
        SynFunctionInfo {
            path: "demo::outer".into(),
            rel_file: "src/lib.rs".into(),
            fn_name: "outer".into(),
            is_inherent_impl: false,
            is_trait_impl: false,
            self_type: None,
            trait_path: None,
            line: 1,
            col: 0,
            is_public: true,
            cfg_attrs: Vec::new(),
        },
    );
    let mut llbc_fns = BTreeMap::new();
    llbc_fns.insert(
        "demo::outer".into(),
        LlbcFunctionInfo {
            path: "demo::outer".into(),
            rel_file: Some("src/lib.rs".into()),
            line: Some(1),
            col: Some(0),
            trait_path: None,
            self_type_path: None,
            synthetic_trait_impl: false,
            direct_callees: BTreeSet::new(),
        },
    );
    let proved = BTreeSet::new();
    let elaborated = BTreeMap::from([(
        "outer_ok".to_string(),
        BTreeSet::from(["demo.outer".to_string()]),
    )]);
    let lean_consts = BTreeMap::new();
    let report = evaluate_obligation_coverage(&CoverageEvalInput {
        contract: &contract,
        baseline_contract: None,
        syn_fns: &syn_fns,
        llbc_fns: &llbc_fns,
        llbc_path: None,
        skipped_derived_helper_impls: &[],
        lean_const_by_function: &lean_consts,
        proved_theorems: &proved,
        elaborated_type_constants: &elaborated,
    });
    assert!(!report.passed);
    assert!(report.errors.is_empty());
    assert_eq!(report.summary.mapped_theorem_failed_functions, 1);
    assert_eq!(report.summary.ungrounded_mappings, 0);
    assert_eq!(report.summary.unmapped_functions, 0);
    assert_eq!(report.summary.syn_only_unextracted_functions, 0);
    assert_eq!(report.pending_obligations.len(), 1);

    // Contrast: Model build failed before Challenge elaborated (empty elaborated_type_constants,
    // no baseline) -> ungrounded_mappings=1 and mapped_theorem_failed_functions=0 (no double count).
    let ungrounded_report = evaluate_obligation_coverage(&CoverageEvalInput {
        contract: &contract,
        baseline_contract: None,
        syn_fns: &syn_fns,
        llbc_fns: &llbc_fns,
        llbc_path: None,
        skipped_derived_helper_impls: &[],
        lean_const_by_function: &lean_consts,
        proved_theorems: &proved,
        elaborated_type_constants: &BTreeMap::new(),
    });
    assert!(!ungrounded_report.passed);
    assert!(!ungrounded_report.errors.is_empty());
    assert_eq!(ungrounded_report.summary.ungrounded_mappings, 1);
    assert_eq!(ungrounded_report.summary.mapped_theorem_failed_functions, 0);
    assert_eq!(ungrounded_report.summary.unmapped_functions, 0);
    assert_eq!(ungrounded_report.pending_obligations.len(), 1);
    assert_eq!(
        ungrounded_report.functions[0].registration_status,
        "mapped_ungrounded"
    );
    assert_eq!(
        ungrounded_report.functions[0].mapping_grounding,
        "ungrounded_pending_arbitration"
    );
    assert_eq!(
        ungrounded_report.functions[0].theorem_verification_status,
        "failed"
    );
}

#[test]
fn trait_impl_alignment_distinguishes_derives_same_name_methods_and_hardens_baseline() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::create_dir_all(dir.path().join("proofs/lean/llbc")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"tr_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PolicyA { pub floor: u32 }
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PolicyB { pub cap: u32 }
pub trait Evaluator { fn evaluate(&self, x: u32) -> u32; }
pub trait Scorer { fn evaluate(&self, x: u32) -> u32; }
impl Evaluator for PolicyA {
    fn evaluate(&self, x: u32) -> u32 { x }
}
impl Scorer for PolicyA {
    fn evaluate(&self, x: u32) -> u32 { x }
}
impl Evaluator for PolicyB {
    fn evaluate(&self, x: u32) -> u32 { x }
}
#[cfg(not(hax))]
impl Scorer for PolicyB {
    fn evaluate(&self, x: u32) -> u32 { x }
}
"#,
    )
    .unwrap();

    let syn_scan = scan_rust_crate_full(dir.path(), "tr_demo", &CoverageConfig::default()).unwrap();
    assert!(syn_scan
        .derive_sites
        .iter()
        .any(|s| s.rel_file == "src/lib.rs"
            && s.start_line == 1
            && s.target_type_short == "PolicyA"
            && s.derived_traits.contains("Clone")));
    assert!(syn_scan
        .derive_sites
        .iter()
        .any(|s| s.rel_file == "src/lib.rs"
            && s.start_line == 3
            && s.target_type_short == "PolicyB"
            && s.derived_traits.contains("Clone")));
    assert!(syn_scan
        .filtered_fns
        .contains_key("tr_demo::<PolicyA as Evaluator>::evaluate"));
    assert!(syn_scan
        .filtered_fns
        .contains_key("tr_demo::<PolicyA as Scorer>::evaluate"));
    assert!(syn_scan
        .filtered_fns
        .contains_key("tr_demo::<PolicyB as Evaluator>::evaluate"));
    assert!(syn_scan
        .filtered_fns
        .contains_key("tr_demo::<PolicyB as Scorer>::evaluate"));

    // Synthetic Charon LLBC with derived Clone (line 1) + 3 extracted business trait impls
    // (PolicyB as Scorer on line 18 is omitted because of #[cfg(not(hax))]).
    fs::write(
            dir.path().join("proofs/lean/llbc/tr_demo.llbc"),
            r#"{
  "charon_version": "0.1.333",
  "has_errors": false,
  "translated": {
    "crate_name": "tr_demo",
    "files": [{"id": 0, "name": {"Local": "src/lib.rs"}}],
    "type_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["tr_demo", 0]}, {"Ident": ["PolicyA", 0]}]}},
      {"item_meta": {"is_local": true, "name": [{"Ident": ["tr_demo", 0]}, {"Ident": ["PolicyB", 0]}]}}
    ],
    "trait_decls": [
      {"item_meta": {"is_local": false, "name": [{"Ident": ["core", 0]}, {"Ident": ["clone", 0]}, {"Ident": ["Clone", 0]}]}},
      {"item_meta": {"is_local": true, "name": [{"Ident": ["tr_demo", 0]}, {"Ident": ["Evaluator", 0]}]}},
      {"item_meta": {"is_local": true, "name": [{"Ident": ["tr_demo", 0]}, {"Ident": ["Scorer", 0]}]}}
    ],
    "trait_impls": [
      {"impl_trait": {"id": 0, "generics": {"types": [{"Adt": {"id": 0}}]}}, "methods": []},
      {"impl_trait": {"id": 1, "generics": {"types": [{"Adt": {"id": 0}}]}}, "methods": []},
      {"impl_trait": {"id": 2, "generics": {"types": [{"Adt": {"id": 0}}]}}, "methods": []},
      {"impl_trait": {"id": 1, "generics": {"types": [{"Adt": {"id": 1}}]}}, "methods": []}
    ],
    "fun_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["tr_demo", 0]}, {"Impl": {"Trait": 0}}, {"Ident": ["clone", 0]}], "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 1, "col": 9}}}}}},
      {"item_meta": {"is_local": true, "name": [{"Ident": ["tr_demo", 0]}, {"Impl": {"Trait": 1}}, {"Ident": ["evaluate", 0]}], "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 8, "col": 4}}}}}},
      {"item_meta": {"is_local": true, "name": [{"Ident": ["tr_demo", 0]}, {"Impl": {"Trait": 2}}, {"Ident": ["evaluate", 0]}], "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 11, "col": 4}}}}}},
      {"item_meta": {"is_local": true, "name": [{"Ident": ["tr_demo", 0]}, {"Impl": {"Trait": 3}}, {"Ident": ["evaluate", 0]}], "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 14, "col": 4}}}}}}
    ]
  }
}"#,
        )
        .unwrap();

    let llbc = parse_charon_llbc_with_context(
        dir.path(),
        "tr_demo",
        &syn_scan.all_fns,
        &syn_scan.derive_sites,
    )
    .unwrap();
    assert_eq!(llbc.skipped_derived_helper_impls.len(), 1);
    assert_eq!(
        llbc.skipped_derived_helper_impls[0].trait_path,
        "core::clone::Clone"
    );
    assert_eq!(
        llbc.skipped_derived_helper_impls[0].self_type.as_deref(),
        Some("tr_demo::PolicyA")
    );
    assert_eq!(llbc.functions.len(), 3);
    assert!(llbc
        .functions
        .contains_key("tr_demo::<PolicyA as Evaluator>::evaluate"));
    assert!(llbc
        .functions
        .contains_key("tr_demo::<PolicyA as Scorer>::evaluate"));
    assert!(llbc
        .functions
        .contains_key("tr_demo::<PolicyB as Evaluator>::evaluate"));

    let extracted_decls = vec![
        ExtractedLeanDecl {
            lean_fqn: "tr_demo.PolicyA.Insts.Tr_demoEvaluator.evaluate".into(),
            module_name: "TrDemo.Extraction.Funs".into(),
            rust_doc_path: Some(
                "tr_demo::{impl tr_demo::Evaluator for tr_demo::PolicyA}::evaluate".into(),
            ),
            source_file: Some("src/lib.rs".into()),
            source_line: Some(8),
            source_col: Some(4),
        },
        ExtractedLeanDecl {
            lean_fqn: "tr_demo.PolicyA.Insts.Tr_demoScorer.evaluate".into(),
            module_name: "TrDemo.Extraction.Funs".into(),
            rust_doc_path: Some(
                "tr_demo::{impl tr_demo::Scorer for tr_demo::PolicyA}::evaluate".into(),
            ),
            source_file: Some("src/lib.rs".into()),
            source_line: Some(11),
            source_col: Some(4),
        },
        ExtractedLeanDecl {
            lean_fqn: "tr_demo.PolicyB.Insts.Tr_demoEvaluator.evaluate".into(),
            module_name: "TrDemo.Extraction.Funs".into(),
            rust_doc_path: Some(
                "tr_demo::{impl tr_demo::Evaluator for tr_demo::PolicyB}::evaluate".into(),
            ),
            source_file: Some("src/lib.rs".into()),
            source_line: Some(14),
            source_col: Some(4),
        },
    ];
    let lean_consts =
        build_lean_const_map(&llbc.functions, &syn_scan.all_fns, &extracted_decls).unwrap();
    assert_eq!(
        lean_consts["tr_demo::<PolicyA as Evaluator>::evaluate"],
        "tr_demo.PolicyA.Insts.Tr_demoEvaluator.evaluate"
    );
    assert_eq!(
        lean_consts["tr_demo::<PolicyA as Scorer>::evaluate"],
        "tr_demo.PolicyA.Insts.Tr_demoScorer.evaluate"
    );
    assert_eq!(
        lean_consts["tr_demo::<PolicyB as Evaluator>::evaluate"],
        "tr_demo.PolicyB.Insts.Tr_demoEvaluator.evaluate"
    );

    // Wrong mapping: PolicyA as Scorer mapped to PolicyA as Evaluator's theorem + PolicyB as Evaluator unmapped + cfg hidden PolicyB as Scorer!
    fs::write(dir.path().join("proofs/Spec.lean"), "").unwrap();
    let contract_path = dir.path().join("proofs/formal-contract.toml");
    fs::write(
        &contract_path,
        r#"version = 1
mode = "critical"
[lean]
specs = ["proofs/Spec.lean"]
[[theorems]]
name = "thm_eval_a"
statement = "theorem thm_eval_a : True"
[[obligations]]
function = "tr_demo::<PolicyA as Evaluator>::evaluate"
theorems = ["thm_eval_a"]
[[obligations]]
function = "tr_demo::<PolicyA as Scorer>::evaluate"
theorems = ["thm_eval_a"]
"#,
    )
    .unwrap();
    let contract = crate::contract::load_formal_contract(&contract_path).unwrap();
    let proved = BTreeSet::from(["thm_eval_a".to_string()]);
    let elaborated = BTreeMap::from([(
        "thm_eval_a".to_string(),
        BTreeSet::from(["tr_demo.PolicyA.Insts.Tr_demoEvaluator.evaluate".to_string()]),
    )]);
    let rep = evaluate_obligation_coverage(&CoverageEvalInput {
        contract: &contract,
        baseline_contract: Some(&contract),
        syn_fns: &syn_scan.filtered_fns,
        llbc_fns: &llbc.functions,
        llbc_path: Some(&llbc.llbc_path),
        skipped_derived_helper_impls: &llbc.skipped_derived_helper_impls,
        lean_const_by_function: &lean_consts,
        proved_theorems: &proved,
        elaborated_type_constants: &elaborated,
    });
    assert!(!rep.passed);
    assert_eq!(rep.summary.skipped_derived_helper_impls, 1);
    assert_eq!(rep.skipped_derived_helper_impls.len(), 1);
    // PolicyA as Evaluator -> baseline_approved (direct elaborated match!)
    let eval_a = rep
        .functions
        .iter()
        .find(|f| f.function == "tr_demo::<PolicyA as Evaluator>::evaluate")
        .unwrap();
    assert_eq!(eval_a.mapping_grounding, "baseline_approved");
    // PolicyA as Scorer -> even though registered in baseline, elaborated const does NOT match Scorer -> ungrounded!
    let scor_a = rep
        .functions
        .iter()
        .find(|f| f.function == "tr_demo::<PolicyA as Scorer>::evaluate")
        .unwrap();
    assert_eq!(scor_a.mapping_grounding, "ungrounded_pending_arbitration");
    assert_eq!(rep.summary.ungrounded_mappings, 1);
    // PolicyB as Evaluator -> unmapped!
    assert_eq!(rep.summary.unmapped_functions, 1);
    // PolicyB as Scorer -> #[cfg(not(hax))] syn_only_unextracted!
    assert_eq!(rep.summary.syn_only_unextracted_functions, 1);
}

#[test]
fn hardened_baseline_rejects_transitive_only_and_moved_out_of_scope_business_logic() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("proofs")).unwrap();
    fs::write(dir.path().join("proofs/Spec.lean"), "").unwrap();
    let contract_path = dir.path().join("proofs/formal-contract.toml");
    fs::write(
        &contract_path,
        r#"version = 1
mode = "critical"
[lean]
specs = ["proofs/Spec.lean"]
[[theorems]]
name = "outer_ok"
statement = "theorem outer_ok : True"
[[obligations]]
function = "demo::outer"
theorems = ["outer_ok"]
[[obligations]]
function = "demo::helper"
theorems = ["outer_ok"]
"#,
    )
    .unwrap();
    let contract = crate::contract::load_formal_contract(&contract_path).unwrap();

    let mut syn_fns = BTreeMap::new();
    for (name, line) in [("demo::outer", 1), ("demo::helper", 2)] {
        syn_fns.insert(
            name.into(),
            SynFunctionInfo {
                path: name.into(),
                rel_file: "src/lib.rs".into(),
                fn_name: name.rsplit("::").next().unwrap().into(),
                is_inherent_impl: false,
                is_trait_impl: false,
                self_type: None,
                trait_path: None,
                line,
                col: 0,
                is_public: true,
                cfg_attrs: Vec::new(),
            },
        );
    }
    let mut llbc_fns = BTreeMap::new();
    llbc_fns.insert(
        "demo::outer".into(),
        LlbcFunctionInfo {
            path: "demo::outer".into(),
            rel_file: Some("src/lib.rs".into()),
            line: Some(1),
            col: Some(0),
            trait_path: None,
            self_type_path: None,
            synthetic_trait_impl: false,
            direct_callees: BTreeSet::from(["demo::helper".to_string()]),
        },
    );
    llbc_fns.insert(
        "demo::helper".into(),
        LlbcFunctionInfo {
            path: "demo::helper".into(),
            rel_file: Some("src/lib.rs".into()),
            line: Some(2),
            col: Some(0),
            trait_path: None,
            self_type_path: None,
            synthetic_trait_impl: false,
            direct_callees: BTreeSet::new(),
        },
    );
    // Moved business logic in an excluded file still present in LLBC -> llbc_only unmapped!
    llbc_fns.insert(
        "demo::moved::secret_logic".into(),
        LlbcFunctionInfo {
            path: "demo::moved::secret_logic".into(),
            rel_file: Some("src/moved.rs".into()),
            line: Some(1),
            col: Some(0),
            trait_path: None,
            self_type_path: None,
            synthetic_trait_impl: false,
            direct_callees: BTreeSet::new(),
        },
    );

    let proved = BTreeSet::from(["outer_ok".to_string()]);
    let elaborated = BTreeMap::from([(
        "outer_ok".to_string(),
        BTreeSet::from(["demo.outer".to_string()]),
    )]);
    let lean_consts = BTreeMap::new();

    // With baseline_contract: `demo::outer` has direct elaborated constant -> baseline_approved;
    // `demo::helper` ONLY has transitive call reachability (no direct elaborated constant) ->
    // MUST be rejected as ungrounded_pending_arbitration on baseline path!
    // `demo::moved::secret_logic` -> llbc_only + unmapped!
    let rep = evaluate_obligation_coverage(&CoverageEvalInput {
        contract: &contract,
        baseline_contract: Some(&contract),
        syn_fns: &syn_fns,
        llbc_fns: &llbc_fns,
        llbc_path: None,
        skipped_derived_helper_impls: &[],
        lean_const_by_function: &lean_consts,
        proved_theorems: &proved,
        elaborated_type_constants: &elaborated,
    });
    assert!(!rep.passed);
    let outer = rep
        .functions
        .iter()
        .find(|f| f.function == "demo::outer")
        .unwrap();
    assert_eq!(outer.mapping_grounding, "baseline_approved");
    let helper = rep
        .functions
        .iter()
        .find(|f| f.function == "demo::helper")
        .unwrap();
    assert_eq!(helper.mapping_grounding, "ungrounded_pending_arbitration");
    assert_eq!(rep.summary.ungrounded_mappings, 1);
    assert_eq!(rep.summary.llbc_only_functions, 1);
    assert_eq!(rep.summary.unmapped_functions, 1);

    // Defect E regression: candidate appends a SECOND proved theorem `outer_ok_2` (which ALSO
    // only references `demo::outer`) to baseline function `demo::helper` -> MUST NOT relax to
    // `transitive_llbc_call`, MUST remain `ungrounded_pending_arbitration`!
    let cand_path = dir.path().join("proofs/candidate-contract.toml");
    fs::write(
        &cand_path,
        r#"version = 1
mode = "critical"
[lean]
specs = ["proofs/Spec.lean"]
[[theorems]]
name = "outer_ok"
statement = "theorem outer_ok : True"
[[theorems]]
name = "outer_ok_2"
statement = "theorem outer_ok_2 : True"
[[obligations]]
function = "demo::outer"
theorems = ["outer_ok"]
[[obligations]]
function = "demo::helper"
theorems = ["outer_ok", "outer_ok_2"]
"#,
    )
    .unwrap();
    let cand = crate::contract::load_formal_contract(&cand_path).unwrap();
    let proved2 = BTreeSet::from(["outer_ok".to_string(), "outer_ok_2".to_string()]);
    let elaborated2 = BTreeMap::from([
        (
            "outer_ok".to_string(),
            BTreeSet::from(["demo.outer".to_string()]),
        ),
        (
            "outer_ok_2".to_string(),
            BTreeSet::from(["demo.outer".to_string()]),
        ),
    ]);
    let mut llbc_only_two = llbc_fns.clone();
    llbc_only_two.remove("demo::moved::secret_logic");
    let rep_append = evaluate_obligation_coverage(&CoverageEvalInput {
        contract: &cand,
        baseline_contract: Some(&contract),
        syn_fns: &syn_fns,
        llbc_fns: &llbc_only_two,
        llbc_path: None,
        skipped_derived_helper_impls: &[],
        lean_const_by_function: &lean_consts,
        proved_theorems: &proved2,
        elaborated_type_constants: &elaborated2,
    });
    assert!(!rep_append.passed);
    let helper_app = rep_append
        .functions
        .iter()
        .find(|f| f.function == "demo::helper")
        .unwrap();
    assert_eq!(
        helper_app.mapping_grounding,
        "ungrounded_pending_arbitration"
    );
    assert_eq!(rep_append.summary.ungrounded_mappings, 1);
}

#[test]
fn syn_preserves_qualified_self_and_rejects_missing_doc_or_many_to_one_lean_const() {
    // 1. Same module: `#[cfg(not(hax))] impl Evaluator for a::Policy` + `impl Evaluator for b::Policy`
    //    MUST NOT collide in `syn` and MUST report `a::Policy` as `syn_only_unextracted`.
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::create_dir_all(dir.path().join("proofs/lean/llbc")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"qual_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"pub mod a { pub struct Policy; }
pub mod b { pub struct Policy; }
pub trait Evaluator { fn evaluate(&self, x: u32) -> u32; }
#[cfg(not(hax))]
impl Evaluator for a::Policy {
    fn evaluate(&self, x: u32) -> u32 { x }
}
impl Evaluator for b::Policy {
    fn evaluate(&self, x: u32) -> u32 { x + 1 }
}
"#,
    )
    .unwrap();

    let scan = scan_rust_crate_full(dir.path(), "qual_demo", &CoverageConfig::default()).unwrap();
    assert!(scan
        .filtered_fns
        .contains_key("qual_demo::<a::Policy as Evaluator>::evaluate"));
    assert!(scan
        .filtered_fns
        .contains_key("qual_demo::<b::Policy as Evaluator>::evaluate"));

    // LLBC contains only `b::Policy` (line 9) -> `a::Policy` MUST be `syn_only_unextracted`
    fs::write(
            dir.path().join("proofs/lean/llbc/qual_demo.llbc"),
            r#"{
  "charon_version": "0.1.333",
  "has_errors": false,
  "translated": {
    "crate_name": "qual_demo",
    "files": [{"id": 0, "name": {"Local": "src/lib.rs"}}],
    "type_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["qual_demo", 0]}, {"Ident": ["b", 0]}, {"Ident": ["Policy", 0]}]}}
    ],
    "trait_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["qual_demo", 0]}, {"Ident": ["Evaluator", 0]}]}}
    ],
    "trait_impls": [
      {"impl_trait": {"id": 0, "generics": {"types": [{"Adt": {"id": 0}}]}}, "methods": []}
    ],
    "fun_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["qual_demo", 0]}, {"Impl": {"Trait": 0}}, {"Ident": ["evaluate", 0]}], "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 9, "col": 4}}}}}}
    ]
  }
}"#,
        )
        .unwrap();
    let llbc =
        parse_charon_llbc_with_context(dir.path(), "qual_demo", &scan.all_fns, &scan.derive_sites)
            .unwrap();
    assert_eq!(llbc.functions.len(), 1);
    assert!(llbc
        .functions
        .contains_key("qual_demo::<b::Policy as Evaluator>::evaluate"));

    fs::write(dir.path().join("proofs/Spec.lean"), "").unwrap();
    let cp = dir.path().join("proofs/formal-contract.toml");
    fs::write(
        &cp,
        r#"version = 1
mode = "critical"
[lean]
specs = ["proofs/Spec.lean"]
[[theorems]]
name = "b_ok"
statement = "theorem b_ok : True"
[[obligations]]
function = "qual_demo::<b::Policy as Evaluator>::evaluate"
theorems = ["b_ok"]
"#,
    )
    .unwrap();
    let contract = crate::contract::load_formal_contract(&cp).unwrap();
    let rep = evaluate_obligation_coverage(&CoverageEvalInput {
        contract: &contract,
        baseline_contract: None,
        syn_fns: &scan.filtered_fns,
        llbc_fns: &llbc.functions,
        llbc_path: Some(&llbc.llbc_path),
        skipped_derived_helper_impls: &llbc.skipped_derived_helper_impls,
        lean_const_by_function: &BTreeMap::from([(
            "qual_demo::<b::Policy as Evaluator>::evaluate".into(),
            "qual_demo.b.Policy.Insts.Qual_demoEvaluator.evaluate".into(),
        )]),
        proved_theorems: &BTreeSet::from(["b_ok".into()]),
        elaborated_type_constants: &BTreeMap::from([(
            "b_ok".into(),
            BTreeSet::from(["qual_demo.b.Policy.Insts.Qual_demoEvaluator.evaluate".into()]),
        )]),
    });
    assert!(!rep.passed);
    assert_eq!(rep.summary.syn_only_unextracted_functions, 1);
    assert!(rep.functions.iter().any(|f| {
        f.function == "qual_demo::<a::Policy as Evaluator>::evaluate"
            && f.registration_status == "syn_only_unextracted"
    }));

    // 2. Same-line two same-name trait methods with ONE doc-less Lean decl -> Fail-Closed Err!
    let mut two_syn = BTreeMap::new();
    for key in ["demo::<A as Tr>::run", "demo::<B as Tr>::run"] {
        two_syn.insert(
            key.into(),
            SynFunctionInfo {
                path: key.into(),
                rel_file: "src/lib.rs".into(),
                fn_name: "run".into(),
                is_inherent_impl: false,
                is_trait_impl: true,
                self_type: Some("A".into()),
                trait_path: Some("Tr".into()),
                line: 10,
                col: 4,
                is_public: true,
                cfg_attrs: Vec::new(),
            },
        );
    }
    let mut two_llbc = BTreeMap::new();
    two_llbc.insert(
        "demo::<A as Tr>::run".into(),
        LlbcFunctionInfo {
            path: "demo::<A as Tr>::run".into(),
            rel_file: Some("src/lib.rs".into()),
            line: Some(10),
            col: Some(4),
            trait_path: Some("demo::Tr".into()),
            self_type_path: Some("demo::A".into()),
            synthetic_trait_impl: false,
            direct_callees: BTreeSet::new(),
        },
    );
    two_llbc.insert(
        "demo::<B as Tr>::run".into(),
        LlbcFunctionInfo {
            path: "demo::<B as Tr>::run".into(),
            rel_file: Some("src/lib.rs".into()),
            line: Some(10),
            col: Some(4),
            trait_path: Some("demo::Tr".into()),
            self_type_path: Some("demo::A".into()),
            synthetic_trait_impl: false,
            direct_callees: BTreeSet::new(),
        },
    );
    let docless_decl = vec![ExtractedLeanDecl {
        lean_fqn: "demo.A.Insts.DemoTr.run".into(),
        module_name: "Demo.Extraction.Funs".into(),
        rust_doc_path: None,
        source_file: Some("src/lib.rs".into()),
        source_line: Some(10),
        source_col: Some(4),
    }];
    let err_docless = build_lean_const_map(&two_llbc, &two_syn, &docless_decl)
        .unwrap_err()
        .to_string();
    assert!(
        err_docless.contains("lacks Rust doc identity"),
        "expected missing-doc rejection, got: {err_docless}"
    );

    // 3. Many-to-one attempt (two distinct functions matching the same Lean constant) -> Err!
    let shared_decl = vec![ExtractedLeanDecl {
        lean_fqn: "demo.A.Insts.DemoTr.run".into(),
        module_name: "Demo.Extraction.Funs".into(),
        rust_doc_path: Some("demo::{impl demo::Tr for demo::A}::run".into()),
        source_file: Some("src/lib.rs".into()),
        source_line: Some(10),
        source_col: Some(4),
    }];
    let err_m2o = build_lean_const_map(&two_llbc, &two_syn, &shared_decl)
        .unwrap_err()
        .to_string();
    assert!(
        err_m2o.contains("ambiguous many-to-one Lean constant binding"),
        "expected many-to-one rejection, got: {err_m2o}"
    );

    // 4. Duplicate syn normalized key in the same module -> Fail-Closed Err (never silently overwrite)
    let dup_dir = tempdir().unwrap();
    fs::create_dir_all(dup_dir.path().join("src")).unwrap();
    fs::write(
        dup_dir.path().join("Cargo.toml"),
        "[package]\nname = \"dup_syn\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        dup_dir.path().join("src/lib.rs"),
        r#"pub struct P;
pub trait Ev { fn eval(&self, x: u32) -> u32; }
#[cfg(feature = "a")]
impl Ev for P { fn eval(&self, x: u32) -> u32 { x } }
#[cfg(not(feature = "a"))]
impl Ev for P { fn eval(&self, x: u32) -> u32 { x + 1 } }
"#,
    )
    .unwrap();
    let dup_err = scan_rust_crate_full(dup_dir.path(), "dup_syn", &CoverageConfig::default())
        .unwrap_err()
        .to_string();
    assert!(
        dup_err.contains("ambiguous duplicate Rust syn function/impl key"),
        "expected duplicate syn key rejection, got: {dup_err}"
    );
}

#[test]
fn handwritten_standard_trait_and_same_line_ref_impl_never_skipped_as_derive() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::create_dir_all(dir.path().join("proofs/lean/llbc")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"derive_guard\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    // Line 1 combines `#[derive(Clone)] pub struct A;` with `pub struct B;` and
    // `impl Default for &B { fn default() -> Self { ... } }` on the SAME line!
    // Line 3 is a handwritten `impl Default for Policy`.
    fs::write(
            dir.path().join("src/lib.rs"),
            concat!(
                "#[derive(Clone)] pub struct A; pub struct B; impl Default for &B { fn default() -> Self { loop {} } }\n",
                "pub struct Policy { pub x: u32 }\n",
                "impl Default for Policy { fn default() -> Self { Policy { x: 7 } } }\n",
            ),
        )
        .unwrap();

    let scan =
        scan_rust_crate_full(dir.path(), "derive_guard", &CoverageConfig::default()).unwrap();
    // `syn` MUST record BOTH `impl Default for &B` AND handwritten `impl Default for Policy`!
    assert!(
        scan.filtered_fns
            .contains_key("derive_guard::<&B as Default>::default"),
        "non-path &B trait impl must be captured by syn: {:?}",
        scan.filtered_fns.keys().collect::<Vec<_>>()
    );
    assert!(scan
        .filtered_fns
        .contains_key("derive_guard::<Policy as Default>::default"));
    assert_eq!(scan.derive_sites.len(), 1);
    assert_eq!(scan.derive_sites[0].target_type_short, "A");
    assert!(scan.derive_sites[0].derived_traits.contains("Clone"));
    assert!(!scan.derive_sites[0].derived_traits.contains("Default"));

    // LLBC reports:
    // - derived `Clone` on A at line 1 col 9 -> skipped (derive_macro)
    // - handwritten `Default` on `&B` at line 1 col 67 -> MUST NOT be skipped!
    // - handwritten `Default` on `Policy` at line 3 col 26 -> MUST NOT be skipped!
    fs::write(
            dir.path().join("proofs/lean/llbc/derive_guard.llbc"),
            r#"{
  "charon_version": "0.1.333",
  "has_errors": false,
  "translated": {
    "crate_name": "derive_guard",
    "files": [{"id": 0, "name": {"Local": "src/lib.rs"}}],
    "type_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["derive_guard", 0]}, {"Ident": ["A", 0]}]}},
      {"item_meta": {"is_local": true, "name": [{"Ident": ["derive_guard", 0]}, {"Ident": ["B", 0]}]}},
      {"item_meta": {"is_local": true, "name": [{"Ident": ["derive_guard", 0]}, {"Ident": ["Policy", 0]}]}}
    ],
    "trait_decls": [
      {"item_meta": {"is_local": false, "name": [{"Ident": ["core", 0]}, {"Ident": ["clone", 0]}, {"Ident": ["Clone", 0]}]}},
      {"item_meta": {"is_local": false, "name": [{"Ident": ["core", 0]}, {"Ident": ["default", 0]}, {"Ident": ["Default", 0]}]}}
    ],
    "trait_impls": [
      {"impl_trait": {"id": 0, "generics": {"types": [{"Adt": {"id": 0}}]}}, "methods": []},
      {"impl_trait": {"id": 1, "generics": {"types": [{"Ref": [0, {"Adt": {"id": 1}}, "Shared"]}]}}, "methods": []},
      {"impl_trait": {"id": 1, "generics": {"types": [{"Adt": {"id": 2}}]}}, "methods": []}
    ],
    "fun_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["derive_guard", 0]}, {"Impl": {"Trait": 0}}, {"Ident": ["clone", 0]}], "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 1, "col": 9}}}}}},
      {"item_meta": {"is_local": true, "name": [{"Ident": ["derive_guard", 0]}, {"Impl": {"Trait": 1}}, {"Ident": ["default", 0]}], "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 1, "col": 67}}}}}},
      {"item_meta": {"is_local": true, "name": [{"Ident": ["derive_guard", 0]}, {"Impl": {"Trait": 2}}, {"Ident": ["default", 0]}], "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 3, "col": 26}}}}}}
    ]
  }
}"#,
        )
        .unwrap();

    let llbc = parse_charon_llbc_with_context(
        dir.path(),
        "derive_guard",
        &scan.all_fns,
        &scan.derive_sites,
    )
    .unwrap();
    assert_eq!(llbc.skipped_derived_helper_impls.len(), 1);
    assert_eq!(
        llbc.skipped_derived_helper_impls[0].trait_path,
        "core::clone::Clone"
    );
    assert!(llbc
        .functions
        .contains_key("derive_guard::<&B as Default>::default"));
    assert!(llbc
        .functions
        .contains_key("derive_guard::<Policy as Default>::default"));

    // Even if syn did NOT contain `&B` (simulating unmatched LLBC), `#[derive(Clone)]` on A
    // on line 1 STILL must NOT cause `core::default::Default` on `&B` to be skipped!
    let llbc_no_syn = parse_charon_llbc_with_context(
        dir.path(),
        "derive_guard",
        &BTreeMap::new(),
        &scan.derive_sites,
    )
    .unwrap();
    assert_eq!(llbc_no_syn.skipped_derived_helper_impls.len(), 1);
    assert_eq!(llbc_no_syn.functions.len(), 2);
}

#[test]
fn trait_method_callee_does_not_broadcast_sibling_methods_in_same_impl() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::create_dir_all(dir.path().join("proofs/lean/llbc")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"tm_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"pub struct P { pub x: u32 }
pub trait Dual {
    fn a(&self, v: u32) -> u32;
    fn b(&self, v: u32) -> u32;
}
impl Dual for P {
    fn a(&self, v: u32) -> u32 { self.x + v }
    fn b(&self, v: u32) -> u32 { v }
}
pub fn outer(p: &P, v: u32) -> u32 {
    <P as Dual>::a(p, v)
}
"#,
    )
    .unwrap();

    let scan = scan_rust_crate_full(dir.path(), "tm_demo", &CoverageConfig::default()).unwrap();

    // LLBC where `outer` calls ONLY `a` (fun_id=3) via `TraitMethod`, while same impl also
    // defines `b` (fun_id=4). Both `[TraitImpl, "a", 3]` and `[TraitImpl, "a", null]` forms
    // must ONLY add `a` to `outer.direct_callees` and NEVER broadcast `b`.
    for tm_call in [
        r#"{"Regular":{"kind":{"TraitMethod":[{"kind":{"TraitImpl":{"id":0}}},"a",3]}}}"#,
        r#"{"Regular":{"kind":{"TraitMethod":[{"kind":{"TraitImpl":{"id":0}}},"a",null]}}}"#,
        r#"{"Regular":{"kind":{"Trait":[{"kind":{"TraitImpl":{"id":0}}},0]}}}"#,
    ] {
        let llbc_json = format!(
            r#"{{
  "charon_version": "0.1.333",
  "has_errors": false,
  "translated": {{
    "crate_name": "tm_demo",
    "files": [{{"id": 0, "name": {{"Local": "src/lib.rs"}}}}],
    "type_decls": [
      {{"item_meta": {{"is_local": true, "name": [{{"Ident": ["tm_demo", 0]}}, {{"Ident": ["P", 0]}}]}}}}
    ],
    "trait_decls": [
      {{
        "item_meta": {{"is_local": true, "name": [{{"Ident": ["tm_demo", 0]}}, {{"Ident": ["Dual", 0]}}]}},
        "methods": [
          {{"skip_binder": {{"name": "a"}}, "kind": {{"TraitMethod": [0, 0]}}}},
          {{"skip_binder": {{"name": "b"}}, "kind": {{"TraitMethod": [0, 1]}}}}
        ]
      }}
    ],
    "trait_impls": [
      {{
        "impl_trait": {{"id": 0, "generics": {{"types": [{{"Adt": {{"id": 0}}}}]}}}},
        "methods": [
          {{"skip_binder": {{"id": 3}}, "kind": {{"TraitMethod": [0, 0]}}}},
          {{"skip_binder": {{"id": 4}}, "kind": {{"TraitMethod": [0, 1]}}}}
        ]
      }}
    ],
    "fun_decls": [
      null,
      null,
      {{
        "item_meta": {{"is_local": true, "name": [{{"Ident": ["tm_demo", 0]}}, {{"Ident": ["outer", 0]}}], "span": {{"Untagged": {{"data": {{"file_id": 0, "beg": {{"line": 10, "col": 0}}}}}}}}}},
        "body": {tm_call}
      }},
      {{
        "item_meta": {{"is_local": true, "name": [{{"Ident": ["tm_demo", 0]}}, {{"Impl": {{"Trait": 0}}}}, {{"Ident": ["a", 0]}}], "span": {{"Untagged": {{"data": {{"file_id": 0, "beg": {{"line": 7, "col": 4}}}}}}}}}}
      }},
      {{
        "item_meta": {{"is_local": true, "name": [{{"Ident": ["tm_demo", 0]}}, {{"Impl": {{"Trait": 0}}}}, {{"Ident": ["b", 0]}}], "span": {{"Untagged": {{"data": {{"file_id": 0, "beg": {{"line": 8, "col": 4}}}}}}}}}}
      }}
    ]
  }}
}}"#
        );
        fs::write(dir.path().join("proofs/lean/llbc/tm_demo.llbc"), llbc_json).unwrap();
        let llbc = parse_charon_llbc_with_context(
            dir.path(),
            "tm_demo",
            &scan.all_fns,
            &scan.derive_sites,
        )
        .unwrap();
        let outer_callees = &llbc.functions["tm_demo::outer"].direct_callees;
        assert!(
            outer_callees.contains("tm_demo::<P as Dual>::a"),
            "expected `a` in direct_callees for {tm_call}: {outer_callees:?}"
        );
        assert!(
                !outer_callees.contains("tm_demo::<P as Dual>::b"),
                "sibling method `b` MUST NOT be broadcast into direct_callees for {tm_call}: {outer_callees:?}"
            );

        // Coverage: unbaselined `a` -> `transitive_llbc_call` PASS; unbaselined `b` -> REJECTED!
        fs::write(dir.path().join("proofs/Spec.lean"), "").unwrap();
        let cp = dir.path().join("proofs/formal-contract.toml");
        fs::write(
            &cp,
            r#"version = 1
mode = "critical"
[lean]
specs = ["proofs/Spec.lean"]
[[theorems]]
name = "outer_ok"
statement = "theorem outer_ok : True"
[[obligations]]
function = "tm_demo::outer"
theorems = ["outer_ok"]
[[obligations]]
function = "tm_demo::<P as Dual>::a"
theorems = ["outer_ok"]
[[obligations]]
function = "tm_demo::<P as Dual>::b"
theorems = ["outer_ok"]
"#,
        )
        .unwrap();
        let contract = crate::contract::load_formal_contract(&cp).unwrap();
        let rep = evaluate_obligation_coverage(&CoverageEvalInput {
            contract: &contract,
            baseline_contract: None,
            syn_fns: &scan.filtered_fns,
            llbc_fns: &llbc.functions,
            llbc_path: Some(&llbc.llbc_path),
            skipped_derived_helper_impls: &llbc.skipped_derived_helper_impls,
            lean_const_by_function: &BTreeMap::from([
                ("tm_demo::outer".into(), "tm_demo.outer".into()),
                (
                    "tm_demo::<P as Dual>::a".into(),
                    "tm_demo.P.Insts.Tm_demoDual.a".into(),
                ),
                (
                    "tm_demo::<P as Dual>::b".into(),
                    "tm_demo.P.Insts.Tm_demoDual.b".into(),
                ),
            ]),
            proved_theorems: &BTreeSet::from(["outer_ok".into()]),
            elaborated_type_constants: &BTreeMap::from([(
                "outer_ok".into(),
                BTreeSet::from(["tm_demo.outer".into()]),
            )]),
        });
        assert!(!rep.passed);
        let rec_a = rep
            .functions
            .iter()
            .find(|f| f.function == "tm_demo::<P as Dual>::a")
            .unwrap();
        assert_eq!(rec_a.mapping_grounding, "transitive_llbc_call");
        let rec_b = rep
            .functions
            .iter()
            .find(|f| f.function == "tm_demo::<P as Dual>::b")
            .unwrap();
        assert_eq!(rec_b.mapping_grounding, "ungrounded_pending_arbitration");
        assert_eq!(rep.summary.ungrounded_mappings, 1);
    }

    // Contradictory dual-identity `TraitMethod`: selector resolves `a=3`, explicit fun_id=`4` (`b`)!
    // MUST fail closed so `b` NEVER receives a fabricated call edge or `transitive_llbc_call`.
    for conflict_call in [
        r#"{"Regular":{"kind":{"TraitMethod":[{"kind":{"TraitImpl":{"id":0}}},"a",4]}}}"#,
        r#"{"Regular":{"kind":{"TraitMethod":[{"kind":{"TraitImpl":{"id":0}}},0,4]}}}"#,
    ] {
        let conflict_llbc = format!(
            r#"{{
  "charon_version": "0.1.333",
  "has_errors": false,
  "translated": {{
    "crate_name": "tm_demo",
    "files": [{{"id": 0, "name": {{"Local": "src/lib.rs"}}}}],
    "type_decls": [
      {{"item_meta": {{"is_local": true, "name": [{{"Ident": ["tm_demo", 0]}}, {{"Ident": ["P", 0]}}]}}}}
    ],
    "trait_decls": [
      {{
        "item_meta": {{"is_local": true, "name": [{{"Ident": ["tm_demo", 0]}}, {{"Ident": ["Dual", 0]}}]}},
        "methods": [
          {{"skip_binder": {{"name": "a"}}, "kind": {{"TraitMethod": [0, 0]}}}},
          {{"skip_binder": {{"name": "b"}}, "kind": {{"TraitMethod": [0, 1]}}}}
        ]
      }}
    ],
    "trait_impls": [
      {{
        "impl_trait": {{"id": 0, "generics": {{"types": [{{"Adt": {{"id": 0}}}}]}}}},
        "methods": [
          {{"skip_binder": {{"id": 3}}, "kind": {{"TraitMethod": [0, 0]}}}},
          {{"skip_binder": {{"id": 4}}, "kind": {{"TraitMethod": [0, 1]}}}}
        ]
      }}
    ],
    "fun_decls": [
      null,
      null,
      {{
        "item_meta": {{"is_local": true, "name": [{{"Ident": ["tm_demo", 0]}}, {{"Ident": ["outer", 0]}}], "span": {{"Untagged": {{"data": {{"file_id": 0, "beg": {{"line": 10, "col": 0}}}}}}}}}},
        "body": {conflict_call}
      }},
      {{
        "item_meta": {{"is_local": true, "name": [{{"Ident": ["tm_demo", 0]}}, {{"Impl": {{"Trait": 0}}}}, {{"Ident": ["a", 0]}}], "span": {{"Untagged": {{"data": {{"file_id": 0, "beg": {{"line": 7, "col": 4}}}}}}}}}}
      }},
      {{
        "item_meta": {{"is_local": true, "name": [{{"Ident": ["tm_demo", 0]}}, {{"Impl": {{"Trait": 0}}}}, {{"Ident": ["b", 0]}}], "span": {{"Untagged": {{"data": {{"file_id": 0, "beg": {{"line": 8, "col": 4}}}}}}}}}}
      }}
    ]
  }}
}}"#
        );
        fs::write(
            dir.path().join("proofs/lean/llbc/tm_demo.llbc"),
            conflict_llbc,
        )
        .unwrap();
        let err = parse_charon_llbc_with_context(
            dir.path(),
            "tm_demo",
            &scan.all_fns,
            &scan.derive_sites,
        )
        .unwrap_err()
        .to_string();
        assert!(
            err.contains("contradictory LLBC `TraitMethod` callee identities"),
            "expected contradictory TraitMethod rejection for {conflict_call}, got: {err}"
        );
    }
}

#[test]
fn same_line_derive_default_and_handwritten_default_missing_self_and_cross_mod_names() {
    // 1. Same line: `#[derive(Default)] pub struct A; pub struct B; impl Default for B { fn default() -> Self { B } }`
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::create_dir_all(dir.path().join("proofs/lean/llbc")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"sl_def\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    let line1 = "#[derive(Default)] pub struct A; pub struct B; impl Default for B { fn default() -> Self { B } }\n";
    let b_fn_col = line1.find("fn default").unwrap();
    fs::write(dir.path().join("src/lib.rs"), line1).unwrap();

    let scan = scan_rust_crate_full(dir.path(), "sl_def", &CoverageConfig::default()).unwrap();
    assert!(scan
        .filtered_fns
        .contains_key("sl_def::<B as Default>::default"));
    assert_eq!(scan.derive_sites.len(), 1);
    assert_eq!(scan.derive_sites[0].target_type_path, "sl_def::A");

    let llbc_json = format!(
        r#"{{
  "charon_version": "0.1.333",
  "has_errors": false,
  "translated": {{
    "crate_name": "sl_def",
    "files": [{{"id": 0, "name": {{"Local": "src/lib.rs"}}}}],
    "type_decls": [
      {{"item_meta": {{"is_local": true, "name": [{{"Ident": ["sl_def", 0]}}, {{"Ident": ["A", 0]}}]}}}},
      {{"item_meta": {{"is_local": true, "name": [{{"Ident": ["sl_def", 0]}}, {{"Ident": ["B", 0]}}]}}}}
    ],
    "trait_decls": [
      {{"item_meta": {{"is_local": false, "name": [{{"Ident": ["core", 0]}}, {{"Ident": ["default", 0]}}, {{"Ident": ["Default", 0]}}]}}}}
    ],
    "trait_impls": [
      {{"impl_trait": {{"id": 0, "generics": {{"types": [{{"Adt": {{"id": 0}}}}]}}}}, "methods": []}},
      {{"impl_trait": {{"id": 0, "generics": {{"types": [{{"Adt": {{"id": 1}}}}]}}}}, "methods": []}}
    ],
    "fun_decls": [
      {{"item_meta": {{"is_local": true, "name": [{{"Ident": ["sl_def", 0]}}, {{"Impl": {{"Trait": 0}}}}, {{"Ident": ["default", 0]}}], "span": {{"Untagged": {{"data": {{"file_id": 0, "beg": {{"line": 1, "col": 9}}}}}}}}}}}},
      {{"item_meta": {{"is_local": true, "name": [{{"Ident": ["sl_def", 0]}}, {{"Impl": {{"Trait": 1}}}}, {{"Ident": ["default", 0]}}], "span": {{"Untagged": {{"data": {{"file_id": 0, "beg": {{"line": 1, "col": {b_fn_col}}}}}}}}}}}}}
    ]
  }}
}}"#
    );
    fs::write(dir.path().join("proofs/lean/llbc/sl_def.llbc"), llbc_json).unwrap();
    let llbc =
        parse_charon_llbc_with_context(dir.path(), "sl_def", &scan.all_fns, &scan.derive_sites)
            .unwrap();
    // A's derived Default -> skipped with verified self_type `sl_def::A`;
    // B's handwritten Default -> kept as mandatory business impl!
    assert_eq!(llbc.skipped_derived_helper_impls.len(), 1);
    assert_eq!(
        llbc.skipped_derived_helper_impls[0].self_type.as_deref(),
        Some("sl_def::A")
    );
    assert_eq!(llbc.functions.len(), 1);
    assert!(llbc
        .functions
        .contains_key("sl_def::<B as Default>::default"));

    // 2. Missing LLBC Self type MUST NOT be assumed derived (`unwrap_or(true)` removed!)
    let missing_self_llbc = r#"{
  "charon_version": "0.1.333",
  "has_errors": false,
  "translated": {
    "crate_name": "sl_def",
    "files": [{"id": 0, "name": {"Local": "src/lib.rs"}}],
    "trait_decls": [
      {"item_meta": {"is_local": false, "name": [{"Ident": ["core", 0]}, {"Ident": ["default", 0]}, {"Ident": ["Default", 0]}]}}
    ],
    "trait_impls": [
      {"impl_trait": {"id": 0, "generics": {"types": []}}, "methods": []}
    ],
    "fun_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["sl_def", 0]}, {"Impl": {"Trait": 0}}, {"Ident": ["default", 0]}], "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 1, "col": 9}}}}}}
    ]
  }
}"#;
    fs::write(
        dir.path().join("proofs/lean/llbc/sl_def.llbc"),
        missing_self_llbc,
    )
    .unwrap();
    let llbc_ms =
        parse_charon_llbc_with_context(dir.path(), "sl_def", &scan.all_fns, &scan.derive_sites)
            .unwrap();
    assert!(
        llbc_ms.skipped_derived_helper_impls.is_empty(),
        "missing LLBC Self must NOT be skipped as verified derive"
    );
    assert_eq!(llbc_ms.functions.len(), 1);

    // 3. Cross-module same short name (`demo::a::Policy` derived != `demo::b::Policy`)
    let site_a = DeriveSite {
        rel_file: "src/lib.rs".into(),
        start_line: 1,
        start_col: 0,
        end_line: 1,
        end_col: 20,
        target_type_path: "demo::a::Policy".into(),
        target_type_short: "Policy".into(),
        derived_traits: BTreeSet::from(["Default".into(), "PartialEq".into()]),
    };
    assert!(site_a.matches_target_type("demo::a::Policy"));
    assert!(site_a.matches_target_type("a::Policy"));
    assert!(!site_a.matches_target_type("demo::b::Policy"));
    assert!(!site_a.matches_target_type("b::Policy"));
    assert!(!site_a.matches_target_type("Policy"));
    assert!(site_a.matches_derived_trait("core::cmp::PartialEq<demo::a::Policy>"));
    assert!(!site_a.matches_derived_trait("core::cmp::PartialEq<demo::b::Policy>"));

    // 4. Handwritten B missing key identity (empty `types`, missing `beg.col`, or missing
    //    `trait_path`) MUST NOT bind to `syn` `B` via `unwrap_or(true)` AND MUST fail closed in
    //    `build_lean_const_map`!
    let b_lean_decl = vec![ExtractedLeanDecl {
        lean_fqn: "sl_def.B.Insts.CoreDefaultDefault.default".into(),
        module_name: "SlDef.Extraction.Funs".into(),
        rust_doc_path: Some("sl_def::{impl core::default::Default for sl_def::B}::default".into()),
        source_file: Some("src/lib.rs".into()),
        source_line: Some(1),
        source_col: Some(b_fn_col),
    }];

    // (a) Empty `generics.types` on handwritten B
    let b_empty_types = format!(
        r#"{{
  "charon_version": "0.1.333",
  "has_errors": false,
  "translated": {{
    "crate_name": "sl_def",
    "files": [{{"id": 0, "name": {{"Local": "src/lib.rs"}}}}],
    "type_decls": [
      {{"item_meta": {{"is_local": true, "name": [{{"Ident": ["sl_def", 0]}}, {{"Ident": ["A", 0]}}]}}}},
      {{"item_meta": {{"is_local": true, "name": [{{"Ident": ["sl_def", 0]}}, {{"Ident": ["B", 0]}}]}}}}
    ],
    "trait_decls": [
      {{"item_meta": {{"is_local": false, "name": [{{"Ident": ["core", 0]}}, {{"Ident": ["default", 0]}}, {{"Ident": ["Default", 0]}}]}}}}
    ],
    "trait_impls": [
      {{"impl_trait": {{"id": 0, "generics": {{"types": []}}}}, "methods": []}}
    ],
    "fun_decls": [
      {{"item_meta": {{"is_local": true, "name": [{{"Ident": ["sl_def", 0]}}, {{"Impl": {{"Trait": 0}}}}, {{"Ident": ["default", 0]}}], "span": {{"Untagged": {{"data": {{"file_id": 0, "beg": {{"line": 1, "col": {b_fn_col}}}}}}}}}}}}}
    ]
  }}
}}"#
    );
    fs::write(
        dir.path().join("proofs/lean/llbc/sl_def.llbc"),
        b_empty_types,
    )
    .unwrap();
    let llbc_no_ty =
        parse_charon_llbc_with_context(dir.path(), "sl_def", &scan.all_fns, &scan.derive_sites)
            .unwrap();
    assert!(
        !llbc_no_ty
            .functions
            .contains_key("sl_def::<B as Default>::default"),
        "missing LLBC Self type must NOT bind to handwritten B: {:?}",
        llbc_no_ty.functions.keys().collect::<Vec<_>>()
    );
    let err_no_ty = build_lean_const_map(&llbc_no_ty.functions, &scan.all_fns, &b_lean_decl)
        .unwrap_err()
        .to_string();
    assert!(
        err_no_ty.contains("lacks verified LLBC Self type identity"),
        "expected missing Self identity error, got: {err_no_ty}"
    );

    // (b) Missing `beg.col` on handwritten B
    let b_no_col = r#"{
  "charon_version": "0.1.333",
  "has_errors": false,
  "translated": {
    "crate_name": "sl_def",
    "files": [{"id": 0, "name": {"Local": "src/lib.rs"}}],
    "type_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["sl_def", 0]}, {"Ident": ["A", 0]}]}},
      {"item_meta": {"is_local": true, "name": [{"Ident": ["sl_def", 0]}, {"Ident": ["B", 0]}]}}
    ],
    "trait_decls": [
      {"item_meta": {"is_local": false, "name": [{"Ident": ["core", 0]}, {"Ident": ["default", 0]}, {"Ident": ["Default", 0]}]}}
    ],
    "trait_impls": [
      {"impl_trait": {"id": 0, "generics": {"types": [{"Adt": {"id": 1}}]}}, "methods": []}
    ],
    "fun_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["sl_def", 0]}, {"Impl": {"Trait": 0}}, {"Ident": ["default", 0]}], "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 1}}}}}}
    ]
  }
}"#;
    fs::write(dir.path().join("proofs/lean/llbc/sl_def.llbc"), b_no_col).unwrap();
    let llbc_no_col =
        parse_charon_llbc_with_context(dir.path(), "sl_def", &scan.all_fns, &scan.derive_sites)
            .unwrap();
    assert!(
        !llbc_no_col
            .functions
            .contains_key("sl_def::<B as Default>::default"),
        "missing beg.col must NOT bind to handwritten B: {:?}",
        llbc_no_col.functions.keys().collect::<Vec<_>>()
    );
    let err_no_col = build_lean_const_map(&llbc_no_col.functions, &scan.all_fns, &b_lean_decl)
        .unwrap_err()
        .to_string();
    assert!(
        err_no_col.contains("lacks complete source span (file/line/col)"),
        "expected missing column span error, got: {err_no_col}"
    );

    // (c) Missing `trait_path` (unknown trait_decl id) on handwritten B
    let b_no_trait = format!(
        r#"{{
  "charon_version": "0.1.333",
  "has_errors": false,
  "translated": {{
    "crate_name": "sl_def",
    "files": [{{"id": 0, "name": {{"Local": "src/lib.rs"}}}}],
    "type_decls": [
      {{"item_meta": {{"is_local": true, "name": [{{"Ident": ["sl_def", 0]}}, {{"Ident": ["A", 0]}}]}}}},
      {{"item_meta": {{"is_local": true, "name": [{{"Ident": ["sl_def", 0]}}, {{"Ident": ["B", 0]}}]}}}}
    ],
    "trait_decls": [],
    "trait_impls": [
      {{"impl_trait": {{"id": 0, "generics": {{"types": [{{"Adt": {{"id": 1}}}}]}}}}, "methods": []}}
    ],
    "fun_decls": [
      {{"item_meta": {{"is_local": true, "name": [{{"Ident": ["sl_def", 0]}}, {{"Impl": {{"Trait": 0}}}}, {{"Ident": ["default", 0]}}], "span": {{"Untagged": {{"data": {{"file_id": 0, "beg": {{"line": 1, "col": {b_fn_col}}}}}}}}}}}}}
    ]
  }}
}}"#
    );
    fs::write(dir.path().join("proofs/lean/llbc/sl_def.llbc"), b_no_trait).unwrap();
    let llbc_no_tr =
        parse_charon_llbc_with_context(dir.path(), "sl_def", &scan.all_fns, &scan.derive_sites)
            .unwrap();
    assert!(
        !llbc_no_tr
            .functions
            .contains_key("sl_def::<B as Default>::default"),
        "missing trait_path must NOT bind to handwritten B: {:?}",
        llbc_no_tr.functions.keys().collect::<Vec<_>>()
    );
    let err_no_tr = build_lean_const_map(&llbc_no_tr.functions, &scan.all_fns, &b_lean_decl)
        .unwrap_err()
        .to_string();
    assert!(
        err_no_tr.contains("lacks verified LLBC trait path identity"),
        "expected missing trait_path error, got: {err_no_tr}"
    );
}

#[test]
fn distinguishes_generics_and_ref_mutability_and_fails_closed_on_doc_or_col_conflict() {
    assert!(rust_types_compatible("Policy<u32>", "demo::Policy<u32>"));
    assert!(!rust_types_compatible("Policy<u32>", "demo::Policy<u64>"));
    assert!(rust_types_compatible("&mut B", "&'a mut demo::B"));
    assert!(rust_types_compatible("&B", "&'a demo::B"));
    assert!(!rust_types_compatible("&mut B", "&demo::B"));
    assert!(!rust_types_compatible("&B", "&mut demo::B"));

    // 1. Generic Self mismatch in `build_lean_const_map` (`Policy<u32>` vs Lean doc `Policy<u64>`) -> Fail-Closed Err!
    let mut syn_map = BTreeMap::new();
    syn_map.insert(
        "demo::<Policy<u32> as Tr>::run".into(),
        SynFunctionInfo {
            path: "demo::<Policy<u32> as Tr>::run".into(),
            rel_file: "src/lib.rs".into(),
            fn_name: "run".into(),
            is_inherent_impl: false,
            is_trait_impl: true,
            self_type: Some("Policy<u32>".into()),
            trait_path: Some("Tr".into()),
            line: 5,
            col: 4,
            is_public: true,
            cfg_attrs: Vec::new(),
        },
    );
    let mut llbc_map = BTreeMap::new();
    llbc_map.insert(
        "demo::<Policy<u32> as Tr>::run".into(),
        LlbcFunctionInfo {
            path: "demo::<Policy<u32> as Tr>::run".into(),
            rel_file: Some("src/lib.rs".into()),
            line: Some(5),
            col: Some(4),
            trait_path: Some("demo::Tr".into()),
            self_type_path: Some("demo::Policy<u32>".into()),
            synthetic_trait_impl: false,
            direct_callees: BTreeSet::new(),
        },
    );
    let wrong_gen_decl = vec![ExtractedLeanDecl {
        lean_fqn: "demo.Policy.Insts.DemoTr.run".into(),
        module_name: "Demo.Extraction.Funs".into(),
        rust_doc_path: Some("demo::{impl demo::Tr for demo::Policy<u64>}::run".into()),
        source_file: Some("src/lib.rs".into()),
        source_line: Some(5),
        source_col: Some(4),
    }];
    let err_gen = build_lean_const_map(&llbc_map, &syn_map, &wrong_gen_decl)
        .unwrap_err()
        .to_string();
    assert!(
        err_gen.contains("failed exact column/doc identity match"),
        "expected generic doc mismatch Err, got: {err_gen}"
    );

    // 2. Column mismatch in `build_lean_const_map` (col 4 vs col 24) -> Fail-Closed Err (cannot fall through to Ok(None) / transitive call!)
    let wrong_col_decl = vec![ExtractedLeanDecl {
        lean_fqn: "demo.Policy.Insts.DemoTr.run".into(),
        module_name: "Demo.Extraction.Funs".into(),
        rust_doc_path: Some("demo::{impl demo::Tr for demo::Policy<u32>}::run".into()),
        source_file: Some("src/lib.rs".into()),
        source_line: Some(5),
        source_col: Some(24),
    }];
    let err_col = build_lean_const_map(&llbc_map, &syn_map, &wrong_col_decl)
        .unwrap_err()
        .to_string();
    assert!(
        err_col.contains("failed exact column/doc identity match"),
        "expected column mismatch Err, got: {err_col}"
    );

    // 3. Ref mutability mismatch (`&mut B` vs `&demo::B`) -> Fail-Closed Err!
    let mut syn_ref = BTreeMap::new();
    syn_ref.insert(
        "demo::<&mut B as Tr>::run".into(),
        SynFunctionInfo {
            path: "demo::<&mut B as Tr>::run".into(),
            rel_file: "src/lib.rs".into(),
            fn_name: "run".into(),
            is_inherent_impl: false,
            is_trait_impl: true,
            self_type: Some("&mut B".into()),
            trait_path: Some("Tr".into()),
            line: 8,
            col: 4,
            is_public: true,
            cfg_attrs: Vec::new(),
        },
    );
    let mut llbc_ref = BTreeMap::new();
    llbc_ref.insert(
        "demo::<&mut B as Tr>::run".into(),
        LlbcFunctionInfo {
            path: "demo::<&mut B as Tr>::run".into(),
            rel_file: Some("src/lib.rs".into()),
            line: Some(8),
            col: Some(4),
            trait_path: Some("demo::Tr".into()),
            self_type_path: Some("&mut demo::B".into()),
            synthetic_trait_impl: false,
            direct_callees: BTreeSet::new(),
        },
    );
    let wrong_ref_decl = vec![ExtractedLeanDecl {
        lean_fqn: "demo.B.Insts.DemoTr.run".into(),
        module_name: "Demo.Extraction.Funs".into(),
        rust_doc_path: Some("demo::{impl demo::Tr for &demo::B}::run".into()),
        source_file: Some("src/lib.rs".into()),
        source_line: Some(8),
        source_col: Some(4),
    }];
    assert!(build_lean_const_map(&llbc_ref, &syn_ref, &wrong_ref_decl).is_err());
}

#[test]
fn preserves_llbc_qualified_self_and_rejects_short_syn_doc_mismatch() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::create_dir_all(dir.path().join("proofs/lean/llbc")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"qual_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"pub mod a { pub struct Policy; }
pub mod b { pub struct Policy; }
pub trait Evaluator { fn evaluate(&self, x: u32) -> u32; }
use b::Policy;
impl Evaluator for Policy {
    fn evaluate(&self, x: u32) -> u32 { x + 1 }
}
"#,
    )
    .unwrap();

    let scan = scan_rust_crate_full(dir.path(), "qual_demo", &CoverageConfig::default()).unwrap();
    assert!(scan
        .all_fns
        .contains_key("qual_demo::<Policy as Evaluator>::evaluate"));
    assert_eq!(
        scan.all_fns["qual_demo::<Policy as Evaluator>::evaluate"]
            .self_type
            .as_deref(),
        Some("Policy")
    );

    // LLBC resolves `Self` to `qual_demo::b::Policy` on line 6 col 4
    fs::write(
            dir.path().join("proofs/lean/llbc/qual_demo.llbc"),
            r#"{
  "charon_version": "0.1.333",
  "has_errors": false,
  "translated": {
    "crate_name": "qual_demo",
    "files": [{"id": 0, "name": {"Local": "src/lib.rs"}}],
    "type_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["qual_demo", 0]}, {"Ident": ["a", 0]}, {"Ident": ["Policy", 0]}]}},
      {"item_meta": {"is_local": true, "name": [{"Ident": ["qual_demo", 0]}, {"Ident": ["b", 0]}, {"Ident": ["Policy", 0]}]}}
    ],
    "trait_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["qual_demo", 0]}, {"Ident": ["Evaluator", 0]}]}}
    ],
    "trait_impls": [
      {"impl_trait": {"id": 0, "generics": {"types": [{"Adt": {"id": 1}}]}}, "methods": []}
    ],
    "fun_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["qual_demo", 0]}, {"Impl": {"Trait": 0}}, {"Ident": ["evaluate", 0]}], "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 6, "col": 4}}}}}}
    ]
  }
}"#,
        )
        .unwrap();

    let llbc =
        parse_charon_llbc_with_context(dir.path(), "qual_demo", &scan.all_fns, &scan.derive_sites)
            .unwrap();
    let info = &llbc.functions["qual_demo::<Policy as Evaluator>::evaluate"];
    assert_eq!(info.self_type_path.as_deref(), Some("qual_demo::b::Policy"));
    assert_eq!(info.trait_path.as_deref(), Some("qual_demo::Evaluator"));

    // Mismatched Lean doc pointing to `qual_demo::a::Policy` MUST be rejected Fail-Closed!
    let wrong_doc = vec![ExtractedLeanDecl {
        lean_fqn: "qual_demo.a.Policy.Insts.Qual_demoEvaluator.evaluate".into(),
        module_name: "QualDemo.Extraction.Funs".into(),
        rust_doc_path: Some(
            "qual_demo::{impl qual_demo::Evaluator for qual_demo::a::Policy}::evaluate".into(),
        ),
        source_file: Some("src/lib.rs".into()),
        source_line: Some(6),
        source_col: Some(4),
    }];
    let err = build_lean_const_map(&llbc.functions, &scan.all_fns, &wrong_doc)
        .unwrap_err()
        .to_string();
    assert!(
        err.contains("failed exact column/doc identity match"),
        "expected qualified Self mismatch rejection (b::Policy vs a::Policy), got: {err}"
    );

    // Matching Lean doc pointing to `qual_demo::b::Policy` succeeds cleanly
    let ok_doc = vec![ExtractedLeanDecl {
        lean_fqn: "qual_demo.b.Policy.Insts.Qual_demoEvaluator.evaluate".into(),
        module_name: "QualDemo.Extraction.Funs".into(),
        rust_doc_path: Some(
            "qual_demo::{impl qual_demo::Evaluator for qual_demo::b::Policy}::evaluate".into(),
        ),
        source_file: Some("src/lib.rs".into()),
        source_line: Some(6),
        source_col: Some(4),
    }];
    let bound = build_lean_const_map(&llbc.functions, &scan.all_fns, &ok_doc).unwrap();
    assert_eq!(
        bound["qual_demo::<Policy as Evaluator>::evaluate"],
        "qual_demo.b.Policy.Insts.Qual_demoEvaluator.evaluate"
    );
}

#[test]
fn missing_syn_synthetic_trait_key_cannot_pass_coverage_even_when_contract_maps_it() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("proofs/lean/llbc")).unwrap();
    fs::write(
            dir.path().join("proofs/lean/llbc/qual_demo.llbc"),
            r#"{
  "charon_version": "0.1.333",
  "has_errors": false,
  "translated": {
    "crate_name": "qual_demo",
    "files": [{"id": 0, "name": {"Local": "src/lib.rs"}}],
    "type_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["qual_demo", 0]}, {"Ident": ["b", 0]}, {"Ident": ["Policy", 0]}]}}
    ],
    "trait_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["qual_demo", 0]}, {"Ident": ["Evaluator", 0]}]}}
    ],
    "trait_impls": [
      {"impl_trait": {"id": 0, "generics": {"types": [{"Adt": {"id": 0}}]}}, "methods": []}
    ],
    "fun_decls": [
      {"item_meta": {"is_local": true, "name": [{"Ident": ["qual_demo", 0]}, {"Impl": {"Trait": 0}}, {"Ident": ["evaluate", 0]}], "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 6, "col": 4}}}}}}
    ]
  }
}"#,
        )
        .unwrap();

    let empty_syn = BTreeMap::new();
    let llbc = parse_charon_llbc_with_context(dir.path(), "qual_demo", &empty_syn, &[]).unwrap();
    let synthetic_key = "qual_demo::<qual_demo::b::Policy#0 as qual_demo::Evaluator>::evaluate";
    assert!(llbc.functions.contains_key(synthetic_key));
    assert!(llbc.functions[synthetic_key].synthetic_trait_impl);

    let ok_doc = vec![ExtractedLeanDecl {
        lean_fqn: "qual_demo.b.Policy.Insts.Qual_demoEvaluator.evaluate".into(),
        module_name: "QualDemo.Extraction.Funs".into(),
        rust_doc_path: Some(
            "qual_demo::{impl qual_demo::Evaluator for qual_demo::b::Policy}::evaluate".into(),
        ),
        source_file: Some("src/lib.rs".into()),
        source_line: Some(6),
        source_col: Some(4),
    }];

    // With empty `all_fns`, `build_lean_const_map` MUST NOT bind a Lean constant to the
    // synthetic key, yet succeeds so `evaluate_obligation_coverage` keeps the gap visible.
    let lean_consts = build_lean_const_map(&llbc.functions, &empty_syn, &ok_doc).unwrap();
    assert!(
        !lean_consts.contains_key(synthetic_key),
        "synthetic key lacking syn record must not bind Lean constant: {lean_consts:?}"
    );

    fs::write(dir.path().join("proofs/Spec.lean"), "").unwrap();
    let cp = dir.path().join("proofs/formal-contract.toml");
    fs::write(
        &cp,
        format!(
            r#"version = 1
mode = "critical"
[lean]
specs = ["proofs/Spec.lean"]
[[theorems]]
name = "b_ok"
statement = "theorem b_ok : True"
[[obligations]]
function = "{synthetic_key}"
theorems = ["b_ok"]
"#
        ),
    )
    .unwrap();
    let contract = crate::contract::load_formal_contract(&cp).unwrap();
    let proved = BTreeSet::from(["b_ok".to_string()]);
    let elaborated = BTreeMap::from([(
        "b_ok".to_string(),
        BTreeSet::from(["qual_demo.b.Policy.Insts.Qual_demoEvaluator.evaluate".to_string()]),
    )]);

    let rep = evaluate_obligation_coverage(&CoverageEvalInput {
        contract: &contract,
        baseline_contract: None,
        syn_fns: &empty_syn,
        llbc_fns: &llbc.functions,
        llbc_path: Some(&llbc.llbc_path),
        skipped_derived_helper_impls: &llbc.skipped_derived_helper_impls,
        lean_const_by_function: &lean_consts,
        proved_theorems: &proved,
        elaborated_type_constants: &elaborated,
    });
    assert!(
        !rep.passed,
        "synthetic key without syn record must fail coverage"
    );
    assert_eq!(rep.summary.contract_covered_theorems_verified_functions, 0);
    assert_eq!(rep.summary.llbc_only_functions, 1);
    assert_eq!(rep.summary.ungrounded_mappings, 1);
    assert_eq!(rep.pending_obligations.len(), 1);
    assert_eq!(rep.pending_obligations[0].function, synthetic_key);
    let rec = rep
        .functions
        .iter()
        .find(|f| f.function == synthetic_key)
        .expect("unmatched business impl must remain visible in coverage.functions");
    assert_eq!(rec.source, "llbc_only");
    assert_eq!(rec.mapping_grounding, "ungrounded_pending_arbitration");
    assert_eq!(rec.theorem_verification_status, "pending_arbitration");

    // Even if `lean_const_by_function` and `baseline_contract` were manually supplied for the
    // synthetic key, `evaluate_obligation_coverage` MUST still reject it Fail-Closed!
    let forced_consts = BTreeMap::from([(
        synthetic_key.to_string(),
        "qual_demo.b.Policy.Insts.Qual_demoEvaluator.evaluate".to_string(),
    )]);
    let rep_forced = evaluate_obligation_coverage(&CoverageEvalInput {
        contract: &contract,
        baseline_contract: Some(&contract),
        syn_fns: &empty_syn,
        llbc_fns: &llbc.functions,
        llbc_path: Some(&llbc.llbc_path),
        skipped_derived_helper_impls: &llbc.skipped_derived_helper_impls,
        lean_const_by_function: &forced_consts,
        proved_theorems: &proved,
        elaborated_type_constants: &elaborated,
    });
    assert!(!rep_forced.passed);
    assert_eq!(
        rep_forced
            .summary
            .contract_covered_theorems_verified_functions,
        0
    );
    assert_eq!(rep_forced.summary.ungrounded_mappings, 1);
}

fn make_clamp_llbc_fixture(scalar_json: Value, extra_case: &str) -> Value {
    let empty_gen = serde_json::json!({
        "regions": [],
        "types": [],
        "const_generics": [],
        "trait_refs": []
    });
    let empty_params = serde_json::json!({
        "regions": [],
        "types": [],
        "const_generics": [],
        "trait_clauses": [],
        "outlives": [],
        "trait_type_constraints": []
    });
    let target_is_local = extra_case == "local_shadow";
    let trait_name = if extra_case == "local_shadow" {
        serde_json::json!([{"Ident": ["demo", 0]}, {"Ident": ["Ord", 0]}])
    } else {
        serde_json::json!([{"Ident": ["core", 0]}, {"Ident": ["cmp", 0]}, {"Ident": ["Ord", 0]}])
    };
    let target_src = if extra_case == "trait_default" {
        serde_json::json!({
            "TraitDefault": {
                "trait_ref": { "id": 0, "generics": { "regions": [], "types": [scalar_json.clone()], "const_generics": [], "trait_refs": [] } },
                "item_id": 3
            }
        })
    } else {
        serde_json::json!({
            "TraitImpl": {
                "impl_ref": { "id": 0, "generics": empty_gen.clone() },
                "trait_ref": { "id": 0, "generics": { "regions": [], "types": [scalar_json.clone()], "const_generics": [], "trait_refs": [] } },
                "item_id": 3,
                "reuses_default": false
            }
        })
    };
    let target_name = if extra_case == "local_shadow" {
        serde_json::json!([{"Ident": ["demo", 0]}, {"Impl": {"Trait": 0}}, {"Ident": ["clamp", 0]}])
    } else {
        serde_json::json!([{"Ident": ["core", 0]}, {"Ident": ["cmp", 0]}, {"Ident": ["impls", 0]}, {"Impl": {"Trait": 0}}, {"Ident": ["clamp", 0]}])
    };
    let call_func = if extra_case == "generic_trait_dispatch" {
        serde_json::json!({
            "Regular": {
                "kind": {
                    "Trait": [
                        {
                            "Value": [3, {
                                "kind": { "Clause": [{ "Free": 0 }, { "regions": [] }] },
                                "trait_decl_ref": { "id": 0, "generics": { "regions": [], "types": [scalar_json.clone()], "const_generics": [], "trait_refs": [] } }
                            }]
                        },
                        3
                    ]
                },
                "generics": empty_gen.clone()
            }
        })
    } else {
        serde_json::json!({
            "Regular": {
                "kind": { "Fun": 1 },
                "generics": if extra_case == "non_empty_generics" {
                    serde_json::json!({ "regions": [], "types": [scalar_json.clone()], "const_generics": [], "trait_refs": [] })
                } else {
                    empty_gen.clone()
                }
            }
        })
    };
    let call_args = if extra_case == "wrong_arity" {
        serde_json::json!([
            { "Move": { "kind": { "Local": 1 }, "ty": scalar_json.clone() } },
            { "Move": { "kind": { "Local": 2 }, "ty": scalar_json.clone() } }
        ])
    } else {
        serde_json::json!([
            { "Move": { "kind": { "Local": 1 }, "ty": scalar_json.clone() } },
            { "Move": { "kind": { "Local": 2 }, "ty": scalar_json.clone() } },
            { "Move": { "kind": { "Local": 3 }, "ty": scalar_json.clone() } }
        ])
    };
    let local_body = if extra_case == "zero_calls" {
        serde_json::json!({ "Structured": { "body": { "statements": [] } } })
    } else if extra_case == "indirect_fn_ref" {
        serde_json::json!({
            "Structured": {
                "body": {
                    "statements": [{
                        "kind": {
                            "Assign": [
                                { "kind": { "Local": 4 }, "ty": scalar_json.clone() },
                                { "FnPtr": call_func }
                            ]
                        }
                    }]
                }
            }
        })
    } else {
        serde_json::json!({
            "Structured": {
                "body": {
                    "statements": [{
                        "span": { "data": { "file_id": 0, "beg": { "line": 2, "col": 4 }, "end": { "line": 2, "col": 18 } } },
                        "kind": {
                            "Call": {
                                "call": { "func": call_func, "args": call_args },
                                "dest": { "kind": { "Local": 0 }, "ty": scalar_json.clone() }
                            }
                        }
                    }]
                }
            }
        })
    };

    serde_json::json!({
        "charon_version": "0.1.333",
        "has_errors": false,
        "translated": {
            "crate_name": "demo",
            "files": [{ "id": 0, "name": { "Local": "src/lib.rs" } }],
            "type_decls": [],
            "trait_decls": [{
                "item_meta": { "name": trait_name, "is_local": target_is_local },
                "methods": [{
                    "kind": { "TraitMethod": [0, 3] },
                    "skip_binder": {
                        "name": "clamp",
                        "signature": {
                            "inputs": [{ "TypeVar": { "Free": 0 } }, { "TypeVar": { "Free": 0 } }, { "TypeVar": { "Free": 0 } }],
                            "output": { "TypeVar": { "Free": 0 } }
                        }
                    }
                }]
            }],
            "trait_impls": [{
                "item_meta": {
                    "name": if target_is_local {
                        serde_json::json!([{"Ident": ["demo", 0]}, {"Impl": {"Trait": 0}}])
                    } else {
                        serde_json::json!([{"Ident": ["core", 0]}, {"Ident": ["cmp", 0]}, {"Ident": ["impls", 0]}, {"Impl": {"Trait": 0}}])
                    },
                    "is_local": target_is_local
                },
                "is_negative": false,
                "is_unsafe": false,
                "generics": empty_params.clone(),
                "impl_trait": {
                    "id": 0,
                    "generics": { "regions": [], "types": [scalar_json.clone()], "const_generics": [], "trait_refs": [] }
                },
                "methods": [{
                    "kind": { "TraitMethod": [0, 3] },
                    "skip_binder": { "id": 1 }
                }]
            }],
            "fun_decls": [
                {
                    "item_meta": {
                        "name": [{"Ident": ["demo", 0]}, {"Ident": ["clamp_fn", 0]}],
                        "is_local": true,
                        "span": { "data": { "file_id": 0, "beg": { "line": 1, "col": 0 }, "end": { "line": 3, "col": 1 } } }
                    },
                    "body": local_body
                },
                {
                    "item_meta": { "name": target_name, "is_local": target_is_local },
                    "generics": empty_params,
                    "signature": {
                        "is_unsafe": false,
                        "is_variadic": false,
                        "inputs": [scalar_json.clone(), scalar_json.clone(), scalar_json.clone()],
                        "output": scalar_json
                    },
                    "src": target_src,
                    "body": "Opaque"
                }
            ]
        }
    })
}

#[test]
fn llbc_native_clamp_verifier_accepts_static_i64_u32_and_rejects_all_disallowed_forms() {
    let i64_ty = serde_json::json!({ "Scalar": { "Integer": { "Signed": "I64" } } });
    let u32_ty = serde_json::json!({ "Scalar": { "Integer": { "Unsigned": "U32" } } });
    let i32_ty = serde_json::json!({ "Scalar": { "Integer": { "Signed": "I32" } } });
    let dummy_path = Path::new("demo.llbc");

    let ok_i64 = verify_llbc_native_clamp_json(
        &make_clamp_llbc_fixture(i64_ty.clone(), "ok"),
        "demo",
        dummy_path,
    )
    .unwrap();
    assert!(ok_i64.llbc_verified, "rejected={:?}", ok_i64.rejected_calls);
    assert_eq!(ok_i64.verified_scalars, vec!["i64".to_string()]);
    assert_eq!(ok_i64.verified_calls.len(), 1);
    assert_eq!(ok_i64.verified_calls[0].arity, 3);

    let ok_u32 =
        verify_llbc_native_clamp_json(&make_clamp_llbc_fixture(u32_ty, "ok"), "demo", dummy_path)
            .unwrap();
    assert!(ok_u32.llbc_verified, "rejected={:?}", ok_u32.rejected_calls);
    assert_eq!(ok_u32.verified_scalars, vec!["u32".to_string()]);

    // Disallowed scalar i32
    let bad_i32 =
        verify_llbc_native_clamp_json(&make_clamp_llbc_fixture(i32_ty, "ok"), "demo", dummy_path)
            .unwrap();
    assert!(!bad_i32.llbc_verified);
    assert!(bad_i32
        .rejected_calls
        .iter()
        .any(|r| r.contains("unsupported type `i32`")));

    // Custom Ord impl (TraitDefault), local shadowed trait, generic T: Ord, non-empty generics,
    // wrong arity, indirect fn ref, and zero clamp calls must all fail closed.
    for (kind, expected_substr) in [
        ("trait_default", "TraitDefault"),
        ("local_shadow", "local/shadowed"),
        ("generic_trait_dispatch", "generic/dynamic"),
        ("non_empty_generics", "non-empty generics"),
        ("wrong_arity", "expected 3"),
        ("indirect_fn_ref", "indirect/non-call"),
    ] {
        let rep = verify_llbc_native_clamp_json(
            &make_clamp_llbc_fixture(i64_ty.clone(), kind),
            "demo",
            dummy_path,
        )
        .unwrap();
        assert!(!rep.llbc_verified, "case `{kind}` must be rejected");
        assert!(
            rep.rejected_calls
                .iter()
                .any(|r| r.contains(expected_substr)),
            "case `{kind}` expected `{expected_substr}` in {:?}",
            rep.rejected_calls
        );
    }

    let zero = verify_llbc_native_clamp_json(
        &make_clamp_llbc_fixture(i64_ty.clone(), "zero_calls"),
        "demo",
        dummy_path,
    )
    .unwrap();
    assert!(!zero.llbc_verified);
    assert!(zero.verified_calls.is_empty());

    // Strict field/type validation: missing or malformed generics / booleans MUST fail closed
    let mut missing_reg_gen = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    missing_reg_gen["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"][0]
        ["kind"]["Call"]["call"]["func"]["Regular"]
        .as_object_mut()
        .unwrap()
        .remove("generics");
    let rep = verify_llbc_native_clamp_json(&missing_reg_gen, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "missing Regular.generics must fail closed"
    );

    let mut non_array_types = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    non_array_types["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"][0]
        ["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["types"] =
        serde_json::json!("not_an_array");
    let rep = verify_llbc_native_clamp_json(&non_array_types, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "non-array generics.types must fail closed"
    );

    let mut missing_is_unsafe = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    missing_is_unsafe["translated"]["fun_decls"][1]["signature"]
        .as_object_mut()
        .unwrap()
        .remove("is_unsafe");
    let rep = verify_llbc_native_clamp_json(&missing_is_unsafe, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "missing signature.is_unsafe must fail closed"
    );

    let mut bad_is_variadic = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    bad_is_variadic["translated"]["fun_decls"][1]["signature"]["is_variadic"] =
        serde_json::json!("false");
    let rep = verify_llbc_native_clamp_json(&bad_is_variadic, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "non-bool signature.is_variadic must fail closed"
    );

    // Mixed 1 valid i64 clamp + 1 unresolved Fun(999) call -> MUST fail closed
    let mut mixed_unresolved = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    mixed_unresolved["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({
                "kind": {
                    "Call": {
                        "call": {
                            "func": { "Regular": { "kind": { "Fun": 999 }, "generics": { "regions": [], "types": [], "const_generics": [], "trait_refs": [] } } },
                            "args": []
                        },
                        "dest": { "kind": { "Local": 0 }, "ty": i64_ty.clone() }
                    }
                }
            }));
    let rep = verify_llbc_native_clamp_json(&mixed_unresolved, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "valid call + unresolved Fun(999) must fail closed"
    );
    assert!(rep
        .rejected_calls
        .iter()
        .any(|r| r.contains("unresolved/null fun_decl[999]")));

    // Mixed 1 valid i64 clamp + 1 TraitMethod missing trait_decl_ref with tm[2]=1 (clamp) -> MUST fail closed
    let mut mixed_tm = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    mixed_tm["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({
                "kind": {
                    "Call": {
                        "call": {
                            "func": { "Regular": { "kind": { "TraitMethod": [{ "kind": { "TraitImpl": { "id": 0 } } }, 3, 1] }, "generics": { "regions": [], "types": [], "const_generics": [], "trait_refs": [] } } },
                            "args": []
                        },
                        "dest": { "kind": { "Local": 0 }, "ty": i64_ty.clone() }
                    }
                }
            }));
    let rep = verify_llbc_native_clamp_json(&mixed_tm, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "valid call + TraitMethod missing trait_decl_ref targeting clamp must fail closed"
    );
    assert!(rep
        .rejected_calls
        .iter()
        .any(|r| r.contains("explicit fun_id[1] targets clamp")));

    // Mixed 1 valid i64 clamp + 1 contradictory TraitMethod (selector=3 -> fun 1, explicit tm[2]=0) -> MUST fail closed
    let mut mixed_contra = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    mixed_contra["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({
                "kind": {
                    "Call": {
                        "call": {
                            "func": { "Regular": { "kind": { "TraitMethod": [{ "kind": { "TraitImpl": { "id": 0 } }, "trait_decl_ref": { "id": 0 } }, 3, 0] }, "generics": { "regions": [], "types": [], "const_generics": [], "trait_refs": [] } } },
                            "args": []
                        },
                        "dest": { "kind": { "Local": 0 }, "ty": i64_ty.clone() }
                    }
                }
            }));
    let rep = verify_llbc_native_clamp_json(&mixed_contra, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "contradictory TraitMethod must fail closed"
    );
    assert!(rep
        .rejected_calls
        .iter()
        .any(|r| r.contains("contradictory `TraitMethod`")));

    // Mixed 1 valid i64 clamp + 1 FnDef reference to clamp OR global_decl referencing clamp -> MUST fail closed
    let mut mixed_fndef = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    mixed_fndef["translated"]["global_decls"] = serde_json::json!([
        {
            "item_meta": { "name": [{"Ident": ["demo", 0]}, {"Ident": ["CLAMP_PTR", 0]}], "is_local": true },
            "value": { "FnDef": { "kind": { "Fun": 1 }, "generics": { "regions": [], "types": [], "const_generics": [], "trait_refs": [] } } }
        }
    ]);
    let rep = verify_llbc_native_clamp_json(&mixed_fndef, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "local global_decl holding FnDef to clamp must fail closed"
    );
    assert!(rep
        .rejected_calls
        .iter()
        .any(|r| r.contains("FnDef/function-pointer")));

    // Present but malformed non-array `global_decls` alongside valid direct call -> fail closed
    let mut bad_globals_table = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    bad_globals_table["translated"]["global_decls"] = serde_json::json!({"not": "an_array"});
    let rep = verify_llbc_native_clamp_json(&bad_globals_table, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "non-array translated.global_decls must fail closed"
    );
    assert!(rep
        .rejected_calls
        .iter()
        .any(|r| r.contains("translated.global_decls")));

    // Mixed 1 valid direct call + FnDef with unknown `kind` variant -> fail closed
    let mut mixed_fndef_unknown = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    mixed_fndef_unknown["translated"]["global_decls"] = serde_json::json!([{
        "item_meta": { "name": [{"Ident": ["demo", 0]}, {"Ident": ["G1", 0]}], "is_local": true },
        "value": { "FnDef": { "kind": { "MysteryVariant": 42 } } }
    }]);
    let rep = verify_llbc_native_clamp_json(&mixed_fndef_unknown, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "FnDef with unknown kind variant must fail closed"
    );
    assert!(rep
        .rejected_calls
        .iter()
        .any(|r| r.contains("unsupported/unknown `kind`")));

    // Mixed 1 valid direct call + FnDef.skip_binder missing `kind` -> fail closed
    let mut mixed_fndef_skip_no_kind = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    mixed_fndef_skip_no_kind["translated"]["global_decls"] = serde_json::json!([{
        "item_meta": { "name": [{"Ident": ["demo", 0]}, {"Ident": ["G2", 0]}], "is_local": true },
        "value": { "FnDef": { "regions": [], "skip_binder": { "generics": {} } } }
    }]);
    let rep = verify_llbc_native_clamp_json(&mixed_fndef_skip_no_kind, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "FnDef.skip_binder missing kind must fail closed"
    );
    assert!(rep
        .rejected_calls
        .iter()
        .any(|r| r.contains("FnDef.skip_binder` is missing `kind`")));

    // Mixed 1 valid direct call + array-form const `Call` missing `callee.kind` -> fail closed
    let mut mixed_const_call_no_kind = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    mixed_const_call_no_kind["translated"]["global_decls"] = serde_json::json!([{
        "item_meta": { "name": [{"Ident": ["demo", 0]}, {"Ident": ["G3", 0]}], "is_local": true },
        "value": { "Call": [{ "generics": {} }, []] }
    }]);
    let rep = verify_llbc_native_clamp_json(&mixed_const_call_no_kind, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "array-form const Call missing callee.kind must fail closed"
    );
    assert!(rep
        .rejected_calls
        .iter()
        .any(|r| r.contains("constant expression `Call` callee is missing `kind`")));

    // Mixed 1 valid direct call + Trait dispatch on trait 0 with nonexistent string selector -> fail closed
    let mut mixed_bad_str_sel = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    mixed_bad_str_sel["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({
                "kind": {
                    "Call": {
                        "call": {
                            "func": {
                                "Regular": {
                                    "kind": {
                                        "Trait": [
                                            { "trait_decl_ref": { "id": 0 } },
                                            "nonexistent_method"
                                        ]
                                    },
                                    "generics": { "regions": [], "types": [], "const_generics": [], "trait_refs": [] }
                                }
                            },
                            "args": []
                        },
                        "dest": { "kind": { "Local": 0 }, "ty": i64_ty.clone() }
                    }
                }
            }));
    let rep = verify_llbc_native_clamp_json(&mixed_bad_str_sel, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "Trait dispatch with undeclared string method selector must fail closed"
    );
    assert!(rep
        .rejected_calls
        .iter()
        .any(|r| r.contains("unresolvable method selector on trait")));

    // Three-state `item_meta.is_local` checks on `global_decls` and `fun_decls`:
    // 1) missing `is_local` on non-null global_decl -> fail closed
    let mut missing_gd_local = mixed_fndef.clone();
    missing_gd_local["translated"]["global_decls"][0]["item_meta"]
        .as_object_mut()
        .unwrap()
        .remove("is_local");
    let rep = verify_llbc_native_clamp_json(&missing_gd_local, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "global_decl missing item_meta.is_local must fail closed"
    );
    assert!(rep
        .rejected_calls
        .iter()
        .any(|r| r.contains("global_decls[0]` is missing boolean `item_meta.is_local`")));

    // 2) non-bool `is_local: "true"` on non-null global_decl -> fail closed
    let mut str_gd_local = mixed_fndef.clone();
    str_gd_local["translated"]["global_decls"][0]["item_meta"]["is_local"] =
        serde_json::json!("true");
    let rep = verify_llbc_native_clamp_json(&str_gd_local, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "global_decl with string item_meta.is_local must fail closed"
    );
    assert!(rep
        .rejected_calls
        .iter()
        .any(|r| r.contains("global_decls[0]` is missing boolean `item_meta.is_local`")));

    // 3) missing `is_local` on extra non-null fun_decl -> fail closed
    let mut missing_fd_local = make_clamp_llbc_fixture(i64_ty.clone(), "ok");
    missing_fd_local["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .push(serde_json::json!({
            "item_meta": { "name": [{"Ident": ["demo", 0]}, {"Ident": ["hidden_fn", 0]}] },
            "body": { "FnDef": { "kind": { "Fun": 1 } } }
        }));
    let rep = verify_llbc_native_clamp_json(&missing_fd_local, "demo", dummy_path).unwrap();
    assert!(
        !rep.llbc_verified,
        "fun_decl missing item_meta.is_local must fail closed"
    );
    assert!(rep
        .rejected_calls
        .iter()
        .any(|r| r.contains("fun_decls[2]` is missing boolean `item_meta.is_local`")));

    // 4) sparse `null` slots + explicit `is_local: false` external entries in both tables -> allowed
    let mut sparse_and_ext = make_clamp_llbc_fixture(i64_ty, "ok");
    sparse_and_ext["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .push(Value::Null);
    sparse_and_ext["translated"]["global_decls"] = serde_json::json!([
        null,
        {
            "item_meta": { "name": [{"Ident": ["core", 0]}, {"Ident": ["EXT_CONST", 0]}], "is_local": false },
            "value": { "Constant": 0 }
        }
    ]);
    let rep = verify_llbc_native_clamp_json(&sparse_and_ext, "demo", dummy_path).unwrap();
    assert!(
            rep.llbc_verified,
            "sparse null slots and explicit is_local=false externals must not be falsely rejected: {:?}",
            rep.rejected_calls
        );
}

#[test]
fn active_cfg_filter_evaluates_features_and_configured_cfgs_while_preserving_not_hax_detection() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"cfg_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"
#[cfg(feature = "bonus")]
pub fn pick() -> u32 { 2 }

#[cfg(not(feature = "bonus"))]
pub fn pick() -> u32 { 1 }

#[cfg(my_mode)]
pub fn mode_only() -> u32 { 7 }

#[cfg(not(my_mode))]
pub fn mode_only() -> u32 { 0 }

#[cfg(not(hax))]
pub fn hidden_from_hax() -> u32 { 9 }
"#,
    )
    .unwrap();

    let filter = ActiveCfgFilter::from_resolved(&["bonus".to_string()], &["my_mode".to_string()]);
    let scan =
        scan_rust_crate_full_with_cfg(dir.path(), "cfg_demo", &CoverageConfig::default(), &filter)
            .unwrap();
    assert_eq!(scan.all_fns["cfg_demo::pick"].line, 3);
    assert_eq!(scan.all_fns["cfg_demo::mode_only"].line, 9);
    // `#[cfg(not(hax))]` MUST remain visible so coverage catches `syn_only_unextracted`!
    assert!(scan.all_fns.contains_key("cfg_demo::hidden_from_hax"));
}

#[test]
fn cfg_any_all_not_with_test_preserves_production_fn_and_unextracted_detection() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"cfg_combo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"
#[cfg(test)]
pub fn only_test() -> u32 { 0 }

#[cfg(all(feature = "bonus", test))]
pub fn bonus_and_test() -> u32 { 1 }

#[cfg(any(feature = "bonus", test))]
pub fn bonus_or_test() -> u32 { 2 }

#[cfg(any(feature = "bonus", test))]
#[cfg(not(hax))]
pub fn bonus_or_test_not_hax() -> u32 { 3 }

#[cfg(not(any(feature = "bonus", test)))]
pub fn neither_bonus_nor_test() -> u32 { 4 }

#[cfg(not(test))]
pub fn prod_only() -> u32 { 5 }
"#,
    )
    .unwrap();

    // When feature = "bonus" is active:
    let filter_on = ActiveCfgFilter::from_resolved(&["bonus".to_string()], &[]);
    let scan_on = scan_rust_crate_full_with_cfg(
        dir.path(),
        "cfg_combo",
        &CoverageConfig::default(),
        &filter_on,
    )
    .unwrap();
    assert!(!scan_on.all_fns.contains_key("cfg_combo::only_test"));
    assert!(!scan_on.all_fns.contains_key("cfg_combo::bonus_and_test"));
    assert!(scan_on.all_fns.contains_key("cfg_combo::bonus_or_test"));
    assert!(scan_on
        .all_fns
        .contains_key("cfg_combo::bonus_or_test_not_hax"));
    assert!(!scan_on
        .all_fns
        .contains_key("cfg_combo::neither_bonus_nor_test"));
    assert!(scan_on.all_fns.contains_key("cfg_combo::prod_only"));

    // Verify evaluate_obligation_coverage flags `bonus_or_test_not_hax` as syn_only_unextracted
    fs::create_dir_all(dir.path().join("proofs")).unwrap();
    fs::write(dir.path().join("proofs/Spec.lean"), "").unwrap();
    let contract_path = dir.path().join("proofs/formal-contract.toml");
    fs::write(
        &contract_path,
        r#"version = 1
mode = "critical"
[lean]
specs = ["proofs/Spec.lean"]
[[theorems]]
name = "t_ok"
statement = "theorem t_ok : True"
[[obligations]]
function = "cfg_combo::bonus_or_test"
theorems = ["t_ok"]
[[obligations]]
function = "cfg_combo::prod_only"
theorems = ["t_ok"]
"#,
    )
    .unwrap();
    let contract = crate::contract::load_formal_contract(&contract_path).unwrap();
    let mut llbc_fns = BTreeMap::new();
    for name in ["cfg_combo::bonus_or_test", "cfg_combo::prod_only"] {
        llbc_fns.insert(
            name.to_string(),
            LlbcFunctionInfo {
                path: name.to_string(),
                rel_file: Some("src/lib.rs".to_string()),
                line: Some(1),
                col: Some(0),
                direct_callees: BTreeSet::new(),
                trait_path: None,
                self_type_path: None,
                synthetic_trait_impl: false,
            },
        );
    }
    let mut lean_consts = BTreeMap::new();
    lean_consts.insert(
        "cfg_combo::bonus_or_test".to_string(),
        "cfg_combo.bonus_or_test".to_string(),
    );
    lean_consts.insert(
        "cfg_combo::prod_only".to_string(),
        "cfg_combo.prod_only".to_string(),
    );
    let proved = BTreeSet::from(["t_ok".to_string()]);
    let elab = BTreeMap::from([(
        "t_ok".to_string(),
        BTreeSet::from([
            "cfg_combo.bonus_or_test".to_string(),
            "cfg_combo.prod_only".to_string(),
        ]),
    )]);
    let cov = evaluate_obligation_coverage(&CoverageEvalInput {
        contract: &contract,
        baseline_contract: None,
        syn_fns: &scan_on.filtered_fns,
        llbc_fns: &llbc_fns,
        llbc_path: None,
        skipped_derived_helper_impls: &[],
        lean_const_by_function: &lean_consts,
        proved_theorems: &proved,
        elaborated_type_constants: &elab,
    });
    assert!(!cov.passed);
    assert_eq!(cov.summary.syn_only_unextracted_functions, 1);
    assert!(cov
        .pending_obligations
        .iter()
        .any(|p| p.function == "cfg_combo::bonus_or_test_not_hax"));

    // When feature = "bonus" is NOT active:
    let filter_off = ActiveCfgFilter::from_resolved(&[], &[]);
    let scan_off = scan_rust_crate_full_with_cfg(
        dir.path(),
        "cfg_combo",
        &CoverageConfig::default(),
        &filter_off,
    )
    .unwrap();
    assert!(!scan_off.all_fns.contains_key("cfg_combo::bonus_or_test"));
    assert!(!scan_off
        .all_fns
        .contains_key("cfg_combo::bonus_or_test_not_hax"));
    assert!(scan_off
        .all_fns
        .contains_key("cfg_combo::neither_bonus_nor_test"));
    assert!(scan_off.all_fns.contains_key("cfg_combo::prod_only"));
}

#[test]
fn multi_crate_native_clamp_audit_aggregates_deps_and_rejects_unauthorized_dep() {
    let dir = tempdir().unwrap();
    let i64_ty = serde_json::json!({ "Scalar": { "Integer": { "Signed": "I64" } } });
    let i32_ty = serde_json::json!({ "Scalar": { "Integer": { "Signed": "I32" } } });

    let write_llbc = |crate_dir: &Path, crate_ident: &str, mut val: Value| {
        val["translated"]["crate_name"] = serde_json::json!(crate_ident);
        let llbc_dir = crate_dir.join("proofs/lean/llbc");
        fs::create_dir_all(&llbc_dir).unwrap();
        fs::write(
            llbc_dir.join(format!("{crate_ident}.llbc")),
            serde_json::to_string(&val).unwrap(),
        )
        .unwrap();
    };

    // 1) Both sibling and consumer have valid static i64 clamp -> aggregated 2 verified calls
    let sib_ok = dir.path().join("sib_ok");
    let con_ok = dir.path().join("con_ok");
    write_llbc(
        &sib_ok,
        "sibling",
        make_clamp_llbc_fixture(i64_ty.clone(), "ok"),
    );
    write_llbc(
        &con_ok,
        "consumer",
        make_clamp_llbc_fixture(i64_ty.clone(), "ok"),
    );
    let merged = verify_llbc_native_clamp_calls_for_crates(&[
        ("sibling", sib_ok.as_path(), "sibling"),
        ("consumer", con_ok.as_path(), "consumer"),
    ])
    .unwrap();
    assert!(
        merged.llbc_verified,
        "multi-crate valid i64 clamps must pass: {:?}",
        merged.rejected_calls
    );
    assert_eq!(merged.verified_calls.len(), 2);
    assert_eq!(merged.verified_scalars, vec!["i64".to_string()]);

    // 2) Consumer has valid i64 clamp, but sibling has unauthorized i32 clamp -> rejected!
    let sib_bad = dir.path().join("sib_bad");
    write_llbc(&sib_bad, "sibling", make_clamp_llbc_fixture(i32_ty, "ok"));
    let bad_merged = verify_llbc_native_clamp_calls_for_crates(&[
        ("sibling", sib_bad.as_path(), "sibling"),
        ("consumer", con_ok.as_path(), "consumer"),
    ])
    .unwrap();
    assert!(
        !bad_merged.llbc_verified,
        "unauthorized clamp in workspace dep must fail closed even when consumer is valid"
    );
    assert!(bad_merged
        .rejected_calls
        .iter()
        .any(|r| r.contains("[crate sibling]")));
}

#[test]
fn rejects_escaping_mod_path_attr_and_normalizes_workspace_llbc_file_table() {
    let dir = tempdir().unwrap();
    let outside = dir.path().join("outside.rs");
    fs::write(&outside, "pub fn leak() -> u32 { 1 }\n").unwrap();
    let crate_dir = dir.path().join("crate_a");
    fs::create_dir_all(crate_dir.join("src")).unwrap();
    fs::write(
        crate_dir.join("Cargo.toml"),
        "[package]\nname = \"crate_a\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("src/lib.rs"),
        "#[path = \"../../outside.rs\"]\nmod leak;\n",
    )
    .unwrap();
    let err = scan_rust_crate_full(&crate_dir, "crate_a", &CoverageConfig::default())
        .unwrap_err()
        .to_string();
    assert!(err.contains("escaping crate root"), "err={err}");

    let translated = serde_json::json!({
        "files": [
            { "id": 0, "name": { "Local": "crates/consumer/src/lib.rs" } },
            { "id": 1, "name": { "Local": "sibling/src/lib.rs" } }
        ]
    });
    let ft = parse_llbc_file_table_for_crate(&translated, "crates/consumer").unwrap();
    assert_eq!(ft.get(&0).map(String::as_str), Some("src/lib.rs"));
    assert_eq!(ft.get(&1).map(String::as_str), Some("sibling/src/lib.rs"));
}

#[test]
fn resolves_non_mod_rs_inline_submodule_path_attr() {
    let dir = tempdir().unwrap();
    let crate_dir = dir.path().join("crate_non_modrs");
    fs::create_dir_all(crate_dir.join("src/b/inner")).unwrap();
    fs::write(
        crate_dir.join("Cargo.toml"),
        "[package]\nname = \"crate_non_modrs\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("src/lib.rs"),
        "pub mod b;\npub fn check() -> bool { b::inner::data::flag() }\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("src/b.rs"),
        "pub mod inner {\n    #[path = \"settings.inc\"]\n    pub mod data;\n}\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("src/b/inner/settings.inc"),
        "pub fn flag() -> bool { false }\n",
    )
    .unwrap();
    let scan =
        scan_rust_crate_full(&crate_dir, "crate_non_modrs", &CoverageConfig::default()).unwrap();
    assert!(
        scan.all_fns
            .contains_key("crate_non_modrs::b::inner::data::flag"),
        "missing non-mod.rs inline submodule function: {:?}",
        scan.all_fns.keys().collect::<Vec<_>>()
    );
}

#[test]
fn cfg_attr_path_rejects_unknown_cfg_and_honors_known_false_or_true() {
    let dir = tempdir().unwrap();
    let crate_dir = dir.path().join("crate_cfg_attr_path");
    fs::create_dir_all(crate_dir.join("src")).unwrap();
    fs::write(
        crate_dir.join("Cargo.toml"),
        "[package]\nname = \"crate_cfg_attr_path\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("src/policy.rs"),
        "pub fn flag() -> bool { false }\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("src/real.rs"),
        "pub fn flag() -> bool { true }\n#[cfg(not(hax))]\npub fn hidden() -> u32 { 1 }\n",
    )
    .unwrap();

    // Unknown cfg `unix` on `#[cfg_attr(unix, path = "real.rs")]` must Fail-Close (never guess policy.rs)
    fs::write(
        crate_dir.join("src/lib.rs"),
        "#[cfg_attr(unix, path = \"real.rs\")]\npub mod policy;\n",
    )
    .unwrap();
    let err = scan_rust_crate_full_with_cfg(
        &crate_dir,
        "crate_cfg_attr_path",
        &CoverageConfig::default(),
        &ActiveCfgFilter::default(),
    )
    .unwrap_err()
    .to_string();
    assert!(
        err.contains("unevaluable cfg predicate"),
        "expected fail-closed unknown cfg_attr path error, got: {err}"
    );

    // Known False `any()` safely skips real.rs and reads default policy.rs
    fs::write(
        crate_dir.join("src/lib.rs"),
        "#[cfg_attr(any(), path = \"real.rs\")]\npub mod policy;\n",
    )
    .unwrap();
    let scan_false = scan_rust_crate_full_with_cfg(
        &crate_dir,
        "crate_cfg_attr_path",
        &CoverageConfig::default(),
        &ActiveCfgFilter::default(),
    )
    .unwrap();
    assert_eq!(
        scan_false.all_fns["crate_cfg_attr_path::policy::flag"].rel_file,
        "src/policy.rs"
    );
    assert!(!scan_false
        .all_fns
        .contains_key("crate_cfg_attr_path::policy::hidden"));

    // Known True `all()` reads real.rs and discovers both `flag` and `#[cfg(not(hax))] hidden`
    fs::write(
        crate_dir.join("src/lib.rs"),
        "#[cfg_attr(all(), path = \"real.rs\")]\npub mod policy;\n",
    )
    .unwrap();
    let scan_true = scan_rust_crate_full_with_cfg(
        &crate_dir,
        "crate_cfg_attr_path",
        &CoverageConfig::default(),
        &ActiveCfgFilter::default(),
    )
    .unwrap();
    assert_eq!(
        scan_true.all_fns["crate_cfg_attr_path::policy::flag"].rel_file,
        "src/real.rs"
    );
    assert!(scan_true
        .all_fns
        .contains_key("crate_cfg_attr_path::policy::hidden"));

    // Non-path cfg_attr under unknown cfg `unix` remains allowed
    fs::write(
        crate_dir.join("src/lib.rs"),
        "#[cfg_attr(unix, allow(dead_code))]\npub mod policy;\n",
    )
    .unwrap();
    let scan_non_path = scan_rust_crate_full_with_cfg(
        &crate_dir,
        "crate_cfg_attr_path",
        &CoverageConfig::default(),
        &ActiveCfgFilter::default(),
    )
    .unwrap();
    assert_eq!(
        scan_non_path.all_fns["crate_cfg_attr_path::policy::flag"].rel_file,
        "src/policy.rs"
    );
}

#[test]
fn raw_ident_attrs_cfg_path_and_mod_names_are_normalized() {
    let dir = tempdir().unwrap();
    let crate_dir = dir.path().join("crate_raw_ident");
    fs::create_dir_all(crate_dir.join("src/mod")).unwrap();
    fs::write(
        crate_dir.join("Cargo.toml"),
        "[package]\nname = \"crate_raw_ident\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("src/policy.rs"),
        "pub fn flag() -> bool { false }\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("src/real.rs"),
        "pub fn flag() -> bool { true }\n#[r#cfg(r#not(r#hax))]\npub fn hidden() -> u32 { 1 }\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("src/type.rs"),
        "#[r#derive(r#Clone)]\npub struct r#struct;\npub fn r#match() -> u32 { 7 }\n\
             #[r#cfg(r#test)]\npub fn test_only() -> u32 { 0 }\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("src/mod/settings.inc"),
        "pub fn val() -> u32 { 1 }\n",
    )
    .unwrap();

    // 1) `#[cfg_attr(unix, r#path = "real.rs")]` must Fail-Close (unknown cfg)
    fs::write(
        crate_dir.join("src/lib.rs"),
        "#[cfg_attr(unix, r#path = \"real.rs\")]\npub mod policy;\n",
    )
    .unwrap();
    let err1 = scan_rust_crate_full_with_cfg(
        &crate_dir,
        "crate_raw_ident",
        &CoverageConfig::default(),
        &ActiveCfgFilter::default(),
    )
    .unwrap_err()
    .to_string();
    assert!(err1.contains("unevaluable cfg predicate"), "err1={err1}");

    // 2) `#[r#cfg_attr(unix, r#path = "real.rs")]` must Fail-Close (unknown cfg)
    fs::write(
        crate_dir.join("src/lib.rs"),
        "#[r#cfg_attr(unix, r#path = \"real.rs\")]\npub mod policy;\n",
    )
    .unwrap();
    let err2 = scan_rust_crate_full_with_cfg(
        &crate_dir,
        "crate_raw_ident",
        &CoverageConfig::default(),
        &ActiveCfgFilter::default(),
    )
    .unwrap_err()
    .to_string();
    assert!(err2.contains("unevaluable cfg predicate"), "err2={err2}");

    // 3) Multi-segment/qualified `#[foo::path = "real.rs"]` must Fail-Close
    fs::write(
        crate_dir.join("src/lib.rs"),
        "#[foo::path = \"real.rs\"]\npub mod policy;\n",
    )
    .unwrap();
    let err3 = scan_rust_crate_full_with_cfg(
        &crate_dir,
        "crate_raw_ident",
        &CoverageConfig::default(),
        &ActiveCfgFilter::default(),
    )
    .unwrap_err()
    .to_string();
    assert!(
        err3.contains("multi-segment or qualified path/cfg_attr"),
        "err3={err3}"
    );

    // 4) Known `r#any()` skips `real.rs` and reads default `policy.rs`, while `mod r#type;`
    //    and `mod r#mod { #[r#path = "settings.inc"] pub mod data; }` resolve cleanly without `r#`.
    fs::write(
        crate_dir.join("src/lib.rs"),
        "#[r#cfg_attr(r#any(), r#path = \"real.rs\")]\npub mod policy;\n\
             pub mod r#type;\n\
             pub mod r#mod {\n\
                 #[r#path = \"settings.inc\"]\n\
                 pub mod data;\n\
             }\n",
    )
    .unwrap();
    let scan_any = scan_rust_crate_full_with_cfg(
        &crate_dir,
        "crate_raw_ident",
        &CoverageConfig::default(),
        &ActiveCfgFilter::default(),
    )
    .unwrap();
    assert_eq!(
        scan_any.all_fns["crate_raw_ident::policy::flag"].rel_file,
        "src/policy.rs"
    );
    assert!(!scan_any
        .all_fns
        .contains_key("crate_raw_ident::policy::hidden"));
    assert!(scan_any
        .all_fns
        .contains_key("crate_raw_ident::type::match"));
    assert!(!scan_any
        .all_fns
        .contains_key("crate_raw_ident::type::test_only"));
    assert!(scan_any
        .all_fns
        .contains_key("crate_raw_ident::mod::data::val"));
    assert!(scan_any
        .derive_sites
        .iter()
        .any(|d| d.target_type_path == "crate_raw_ident::type::struct"
            && d.derived_traits.contains("Clone")));

    // 5) Known `r#all()` activates `r#path = "real.rs"` and discovers `hidden`
    fs::write(
        crate_dir.join("src/lib.rs"),
        "#[r#cfg_attr(r#all(), r#path = \"real.rs\")]\npub mod policy;\n",
    )
    .unwrap();
    let scan_all = scan_rust_crate_full_with_cfg(
        &crate_dir,
        "crate_raw_ident",
        &CoverageConfig::default(),
        &ActiveCfgFilter::default(),
    )
    .unwrap();
    assert_eq!(
        scan_all.all_fns["crate_raw_ident::policy::flag"].rel_file,
        "src/real.rs"
    );
    assert!(scan_all
        .all_fns
        .contains_key("crate_raw_ident::policy::hidden"));
}

#[test]
fn resolve_inherent_llbc_path_and_match_by_exact_span_cover_all_branches() {
    let mut syn_fns = BTreeMap::new();
    let mk_syn = |path: &str, col: usize| SynFunctionInfo {
        path: path.to_string(),
        rel_file: "src/lib.rs".to_string(),
        fn_name: "eval".to_string(),
        is_inherent_impl: true,
        is_trait_impl: false,
        self_type: Some("A".to_string()),
        trait_path: None,
        line: 10,
        col,
        is_public: true,
        cfg_attrs: Vec::new(),
    };
    syn_fns.insert("demo::A::eval".into(), mk_syn("demo::A::eval", 4));

    let mk_raw = |rel_file: Option<&str>, line: Option<usize>, col: Option<usize>| RawLlbcDecl {
        decl_index: 0,
        path_parts: vec!["demo".into(), "eval".into()],
        impl_kind: LlbcImplKind::Inherent,
        has_closure_segment: false,
        method_name: "eval".into(),
        rel_file: rel_file.map(str::to_string),
        line,
        col,
        callee_indices: BTreeSet::new(),
    };

    assert!(resolve_inherent_llbc_path(&mk_raw(None, Some(10), Some(4)), &syn_fns).is_err());
    assert!(
        resolve_inherent_llbc_path(&mk_raw(Some("src/lib.rs"), None, Some(4)), &syn_fns).is_err()
    );
    assert_eq!(
        resolve_inherent_llbc_path(&mk_raw(Some("src/lib.rs"), Some(10), Some(4)), &syn_fns)
            .unwrap(),
        "demo::A::eval"
    );
    assert!(
        resolve_inherent_llbc_path(&mk_raw(Some("src/lib.rs"), Some(99), Some(4)), &syn_fns)
            .is_err()
    );

    // Two methods on the same line: disambiguated by column, or ambiguous when columns overlap.
    syn_fns.insert("demo::B::eval".into(), mk_syn("demo::B::eval", 40));
    assert_eq!(
        resolve_inherent_llbc_path(&mk_raw(Some("src/lib.rs"), Some(10), Some(38)), &syn_fns)
            .unwrap(),
        "demo::B::eval"
    );
    assert!(
        resolve_inherent_llbc_path(&mk_raw(Some("src/lib.rs"), Some(10), None), &syn_fns).is_err()
    );

    // match_non_trait_lean_const & match_by_exact_span
    let llbc = LlbcFunctionInfo {
        path: "demo::A::eval".into(),
        rel_file: Some("src/lib.rs".into()),
        line: Some(10),
        col: Some(4),
        trait_path: None,
        self_type_path: None,
        synthetic_trait_impl: false,
        direct_callees: BTreeSet::new(),
    };
    assert_eq!(
        match_non_trait_lean_const("demo::A::eval", &llbc, &[]).unwrap(),
        Some("demo.A.eval".into())
    );
    let d1 = ExtractedLeanDecl {
        module_name: "Demo".into(),
        lean_fqn: "demo.custom.eval".into(),
        source_file: Some("src/lib.rs".into()),
        source_line: Some(10),
        source_col: Some(4),
        rust_doc_path: None,
    };
    let d2 = ExtractedLeanDecl {
        module_name: "Demo".into(),
        lean_fqn: "demo.other.eval".into(),
        source_file: Some("src/lib.rs".into()),
        source_line: Some(10),
        source_col: Some(4),
        rust_doc_path: None,
    };
    assert_eq!(
        match_non_trait_lean_const("demo::A::eval", &llbc, std::slice::from_ref(&d1)).unwrap(),
        Some("demo.custom.eval".into())
    );
    assert!(match_by_exact_span(&llbc, "demo::A::eval", &[d1, d2]).is_err());
    let no_span = LlbcFunctionInfo {
        rel_file: None,
        line: None,
        ..llbc
    };
    assert_eq!(
        match_by_exact_span(&no_span, "demo::A::eval", &[]).unwrap(),
        None
    );
}

#[test]
fn find_llbc_file_handles_preferred_single_empty_missing_and_ambiguous() {
    let dir = tempdir().unwrap();
    assert!(find_llbc_file(dir.path(), "demo").is_err());

    let llbc_dir = dir.path().join("proofs/lean/llbc");
    fs::create_dir_all(&llbc_dir).unwrap();
    assert!(find_llbc_file(dir.path(), "demo").is_err());

    let other = llbc_dir.join("alt.llbc");
    fs::write(&other, "{}").unwrap();
    assert_eq!(find_llbc_file(dir.path(), "demo").unwrap(), other);

    let second = llbc_dir.join("alt2.llbc");
    fs::write(&second, "{}").unwrap();
    assert!(find_llbc_file(dir.path(), "demo").is_err());

    let preferred = llbc_dir.join("demo.llbc");
    fs::write(&preferred, "{}").unwrap();
    assert_eq!(find_llbc_file(dir.path(), "demo").unwrap(), preferred);
}

#[test]
fn format_syn_types_generics_globs_and_derive_trait_matching() {
    let cases = [
        ("Foo", "Foo"),
        ("&Foo", "&Foo"),
        ("&mut Foo", "&mut Foo"),
        ("[u8]", "[u8]"),
        ("[u8; 4]", "[u8; _]"),
        ("(u8, i32)", "(u8, i32)"),
        ("*const u8", "*const u8"),
        ("*mut u8", "*mut u8"),
        ("(Foo)", "Foo"),
        ("fn() -> u8", "<unsupported_self_ty>"),
    ];
    for (src, expected) in cases {
        let ty: syn::Type = syn::parse_str(src).unwrap();
        assert_eq!(format_syn_type(&ty), expected, "src={src}");
    }

    let tr_path: syn::Path = syn::parse_str("my::Trait<'a, u32, 4, Output = bool>").unwrap();
    assert_eq!(
        format_syn_trait_path(&tr_path),
        "my::Trait<u32, _, Output=bool>"
    );

    assert!(simple_glob_match("src/**", "src"));
    assert!(simple_glob_match("src/**", "src/a/b.rs"));
    assert!(!simple_glob_match("src/**", "tests/a.rs"));
    assert!(simple_glob_match("src/*", "src/a.rs"));
    assert!(!simple_glob_match("src/*", "src/a/b.rs"));
    assert!(!simple_glob_match("src/*", "other/a.rs"));
    assert!(simple_glob_match("src/lib.rs", "src/lib.rs"));
    assert!(!simple_glob_match("src/lib.rs", "src/main.rs"));

    // DeriveSite::matches_derived_trait
    let site = DeriveSite {
        rel_file: "src/lib.rs".into(),
        start_line: 1,
        start_col: 0,
        end_line: 1,
        end_col: 30,
        target_type_path: "demo::Point".into(),
        target_type_short: "Point".into(),
        derived_traits: BTreeSet::from(["PartialEq".into(), "core::fmt::Debug".into()]),
    };
    assert!(site.matches_derived_trait("core::cmp::PartialEq<demo::Point>"));
    assert!(!site.matches_derived_trait("core::cmp::PartialEq<demo::Other>"));
    assert!(site.matches_derived_trait("core::marker::StructuralPartialEq"));
    assert!(site.matches_derived_trait("core::fmt::Debug"));
    assert!(!site.matches_derived_trait("demo::CustomTrait"));

    // rust_types_compatible & split_top_level_commas
    assert!(rust_types_compatible("&mut [u8]", "&mut [u8]"));
    assert!(!rust_types_compatible("&u8", "&mut u8"));
    assert!(!rust_types_compatible("u8", "&u8"));
    assert!(rust_types_compatible(
        "(Point, [u8])",
        "(demo::Point, [u8])"
    ));
    assert_eq!(
        split_top_level_commas("A<B, (C, [D; 2])>, E,"),
        vec!["A<B, (C, [D; 2])>", "E"]
    );
}

#[test]
fn resolve_crate_entries_custom_mod_dir_and_submodule_errors() {
    let dir = tempdir().unwrap();
    let crate_dir = dir.path().join("crate_a");
    fs::create_dir_all(crate_dir.join("src/nested")).unwrap();
    fs::write(
        crate_dir.join("Cargo.toml"),
        "[package]\nname = \"crate_a\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    // Missing lib.rs and main.rs fails closed.
    assert!(resolve_crate_entry_files(&crate_dir).is_err());

    // main.rs fallback works when no lib.rs exists.
    fs::write(crate_dir.join("src/main.rs"), "fn main() {}\n").unwrap();
    assert_eq!(
        resolve_crate_entry_files(&crate_dir).unwrap(),
        vec![crate_dir.join("src/main.rs")]
    );

    // Explicit [lib] path works.
    fs::write(crate_dir.join("src/custom_lib.rs"), "pub fn f() {}\n").unwrap();
    fs::write(
        crate_dir.join("Cargo.toml"),
        "[package]\nname = \"crate_a\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[lib]\npath = \"src/custom_lib.rs\"\n",
    )
    .unwrap();
    assert_eq!(
        resolve_crate_entry_files(&crate_dir).unwrap(),
        vec![crate_dir.join("src/custom_lib.rs")]
    );

    // resolve_custom_mod_dir: relative inside crate, absolute error, escape error.
    let ok_dir = resolve_custom_mod_dir(&crate_dir, &crate_dir.join("src"), "m", "nested").unwrap();
    assert!(ok_dir.ends_with("src/nested"));
    assert!(resolve_custom_mod_dir(&crate_dir, &crate_dir.join("src"), "m", "/etc").is_err());
    fs::write(dir.path().join("outside.rs"), "pub fn bad() {}\n").unwrap();
    assert!(
        resolve_custom_mod_dir(&crate_dir, &crate_dir.join("src"), "m", "../../outside.rs")
            .is_err()
    );

    // resolve_submodule_file: foo/mod.rs, missing mod, absolute path, escape path, missing custom path.
    fs::write(crate_dir.join("src/nested/mod.rs"), "pub fn n() {}\n").unwrap();
    let scope = SynModDirScope {
        attr_base: &crate_dir.join("src"),
        inline_child_base: &crate_dir.join("src"),
    };
    let (resolved, is_mod) = resolve_submodule_file(
        &crate_dir,
        &crate_dir.join("src/lib.rs"),
        scope,
        "nested",
        &[],
        &ActiveCfgFilter::default(),
    )
    .unwrap();
    assert!(is_mod && resolved.ends_with("src/nested/mod.rs"));
    assert!(resolve_submodule_file(
        &crate_dir,
        &crate_dir.join("src/lib.rs"),
        scope,
        "missing_mod",
        &[],
        &ActiveCfgFilter::default(),
    )
    .is_err());

    let parse_attrs = |src: &str| -> Vec<Attribute> {
        let item: ItemMod = syn::parse_str(src).unwrap();
        item.attrs
    };
    assert!(resolve_submodule_file(
        &crate_dir,
        &crate_dir.join("src/lib.rs"),
        scope,
        "m",
        &parse_attrs("#[path = \"/tmp/nope.rs\"] mod m;"),
        &ActiveCfgFilter::default(),
    )
    .is_err());
    assert!(resolve_submodule_file(
        &crate_dir,
        &crate_dir.join("src/lib.rs"),
        scope,
        "m",
        &parse_attrs("#[path = \"../../outside.rs\"] mod m;"),
        &ActiveCfgFilter::default(),
    )
    .is_err());
    assert!(resolve_submodule_file(
        &crate_dir,
        &crate_dir.join("src/lib.rs"),
        scope,
        "m",
        &parse_attrs("#[path = \"does_not_exist.rs\"] mod m;"),
        &ActiveCfgFilter::default(),
    )
    .is_err());

    // Inline mod with #[path = "nested"] + nested cfg_attr path check
    let inline_attrs = parse_attrs("#[cfg_attr(all(), cfg_attr(any(), path = \"x.rs\"), cfg_attr(all(), path = \"nested/mod.rs\"))] mod m;");
    let filter = ActiveCfgFilter::default();
    assert_eq!(
        extract_active_path_attr(&inline_attrs, &filter, "m").unwrap(),
        Some("nested/mod.rs".to_string())
    );
    let ambig_inner = parse_attrs("#[cfg_attr(all(), foo::path = \"x.rs\")] mod m;");
    assert!(extract_active_path_attr(&ambig_inner, &filter, "m").is_err());
}

#[test]
fn extract_llbc_name_parts_and_closure_helper_and_clamp_decl_detection() {
    let closure_elems = vec![
        serde_json::json!({"Ident": ["demo", 0]}),
        serde_json::json!({"Ident": ["{closure}", 0]}),
        serde_json::json!({"Impl": {"Ty": 0}}),
    ];
    let (parts, kind, is_closure) = extract_llbc_name_parts(&closure_elems, 0).unwrap();
    assert_eq!(parts, vec!["demo", "{closure}"]);
    assert_eq!(kind, LlbcImplKind::Inherent);
    assert!(is_closure);

    assert!(extract_llbc_name_parts(&[], 0).is_err());
    assert!(extract_llbc_name_parts(&[serde_json::json!({"Impl": {"Other": 1}})], 0).is_err());
    assert!(extract_llbc_name_parts(&[serde_json::json!({"Unknown": 1})], 0).is_err());

    // classify_compiler_or_derive_helper_impl: closure skip & non-standard trait None
    let closure_raw = RawLlbcDecl {
        decl_index: 0,
        path_parts: vec!["demo".into(), "{closure}".into()],
        impl_kind: LlbcImplKind::Trait(0),
        has_closure_segment: true,
        method_name: "call_once".into(),
        rel_file: Some("src/lib.rs".into()),
        line: Some(5),
        col: Some(2),
        callee_indices: BTreeSet::new(),
    };
    let skipped = classify_compiler_or_derive_helper_impl(
        &closure_raw,
        Some("core::ops::function::FnOnce"),
        Some("demo::Clo"),
        &[],
    )
    .unwrap();
    assert_eq!(skipped.reason, "compiler_closure");
    assert!(classify_compiler_or_derive_helper_impl(
        &closure_raw,
        Some("demo::BizTrait"),
        Some("demo::Clo"),
        &[],
    )
    .is_none());

    // is_clamp_fun_decl via TraitImpl and TraitDefault
    let mut trait_decls_meta = BTreeMap::new();
    trait_decls_meta.insert(
        7,
        LlbcTraitDeclMeta {
            full_path: "core::cmp::Ord".into(),
            method_names_by_index: BTreeMap::from([(2, "clamp".into())]),
        },
    );
    let ctx = ClampLlbcCtx {
        file_table: BTreeMap::new(),
        ty_dedup: BTreeMap::new(),
        trait_ref_dedup: BTreeMap::new(),
        type_decls: BTreeMap::new(),
        trait_decls_meta,
        trait_impls_meta: BTreeMap::new(),
        fun_decls: &[],
        global_decls: &[],
        trait_decls: &[],
        trait_impls: &[],
    };
    let via_ti = serde_json::json!({
        "item_meta": {"name": [{"Ident": ["core", 0]}, {"Ident": ["other", 0]}]},
        "src": {"TraitImpl": {"trait_ref": {"id": 7}, "item_id": 2}}
    });
    assert!(is_clamp_fun_decl(&via_ti, &ctx));
    let via_td = serde_json::json!({
        "item_meta": {"name": [{"Ident": ["core", 0]}, {"Ident": ["other", 0]}]},
        "src": {"TraitDefault": {"trait_ref": {"id": 7}, "item_id": 2}}
    });
    assert!(is_clamp_fun_decl(&via_td, &ctx));
    let non_clamp = serde_json::json!({
        "item_meta": {"name": [{"Ident": ["core", 0]}, {"Ident": ["other", 0]}]},
        "src": {"TopLevelItem": null}
    });
    assert!(!is_clamp_fun_decl(&non_clamp, &ctx));
}

#[test]
fn clamp_verify_signature_src_and_trait_impl_reject_invalid_shapes() {
    let trait_impls = vec![
        serde_json::json!({
            "item_meta": {"is_local": true, "name": [{"Ident": ["demo", 0]}]}
        }),
        serde_json::json!({
            "item_meta": {"is_local": false, "name": [{"Ident": ["other", 0]}]}
        }),
        serde_json::json!({
            "item_meta": {"is_local": false, "name": [{"Ident": ["core", 0]}, {"Ident": ["cmp", 0]}, {"Ident": ["impls", 0]}]},
            "is_negative": false,
            "is_unsafe": false,
            "generics": {"regions": [], "types": [], "const_generics": [], "trait_clauses": [], "trait_type_constraints": []},
            "impl_trait": {"id": 99, "generics": {"regions": [], "types": [{"Scalar": "I64"}], "const_generics": [], "trait_refs": []}}
        }),
    ];
    let ctx = ClampLlbcCtx {
        file_table: BTreeMap::new(),
        ty_dedup: BTreeMap::new(),
        trait_ref_dedup: BTreeMap::new(),
        type_decls: BTreeMap::new(),
        trait_decls_meta: BTreeMap::new(),
        trait_impls_meta: BTreeMap::new(),
        fun_decls: &[],
        global_decls: &[],
        trait_decls: &[],
        trait_impls: &trait_impls,
    };

    // Signature checks: arity != 3, unsupported scalar, mismatched input, mismatched output.
    let bad_arity = serde_json::json!({
        "signature": {"is_unsafe": false, "is_variadic": false, "inputs": [{"Scalar": "I64"}], "output": {"Scalar": "I64"}}
    });
    assert!(verify_clamp_fun_signature(&bad_arity, "c", "clamp", &ctx).is_err());

    let bad_scalar = serde_json::json!({
        "signature": {"is_unsafe": false, "is_variadic": false, "inputs": [{"Scalar": "U8"}, {"Scalar": "U8"}, {"Scalar": "U8"}], "output": {"Scalar": "U8"}}
    });
    assert!(verify_clamp_fun_signature(&bad_scalar, "c", "clamp", &ctx).is_err());

    let bad_inp = serde_json::json!({
        "signature": {"is_unsafe": false, "is_variadic": false, "inputs": [{"Scalar": "I64"}, {"Scalar": "U32"}, {"Scalar": "I64"}], "output": {"Scalar": "I64"}}
    });
    assert!(verify_clamp_fun_signature(&bad_inp, "c", "clamp", &ctx).is_err());

    let bad_out = serde_json::json!({
        "signature": {"is_unsafe": false, "is_variadic": false, "inputs": [{"Scalar": "I64"}, {"Scalar": "I64"}, {"Scalar": "I64"}], "output": {"Scalar": "U32"}}
    });
    assert!(verify_clamp_fun_signature(&bad_out, "c", "clamp", &ctx).is_err());

    // Src checks: TraitDefault, non-TraitImpl, reuses_default: true.
    let td_src = serde_json::json!({"src": {"TraitDefault": {}}});
    assert!(verify_clamp_fun_src(&td_src, "i64", "c", "clamp", &ctx).is_err());
    let reuse_src = serde_json::json!({"src": {"TraitImpl": {"reuses_default": true}}});
    assert!(verify_clamp_fun_src(&reuse_src, "i64", "c", "clamp", &ctx).is_err());

    // TraitImpl checks: local impl, wrong name, wrong impl_trait.id, unknown impl_id.
    assert!(verify_clamp_trait_impl(0, 1, 0, 0, "i64", "c", &ctx).is_err());
    assert!(verify_clamp_trait_impl(1, 1, 0, 0, "i64", "c", &ctx).is_err());
    assert!(verify_clamp_trait_impl(2, 1, 0, 0, "i64", "c", &ctx).is_err());
    assert!(verify_clamp_trait_impl(99, 1, 0, 0, "i64", "c", &ctx).is_err());
}
