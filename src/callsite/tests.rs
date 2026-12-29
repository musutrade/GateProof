#![cfg(test)]

use super::*;
use crate::cli::VerificationMode;
use crate::comparator::ComparatorReport;
use crate::diagnostics::SourceSpan;
use crate::extract::ExtractedLeanDecl;
use crate::runtime::RuntimeProfile;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use tempfile::tempdir;

fn sample_translation_json_bytes() -> Vec<u8> {
    serde_json::to_vec(&json!({
        "aeneas_version": "build-cfd79c8",
        "charon_version": "0.1.333",
        "crate": "demo",
        "functions": [
            {
                "def_id": 20,
                "lean_name": "demo.within",
                "extract_name": "demo.within",
                "lean_file": "Demo/Extraction/Funs.lean",
                "rust_name": "demo::within",
                "rust_pattern": "demo::within",
                "is_local": true,
                "source": { "file": "src/lib.rs", "begin_line": 1, "end_line": 3 },
                "is_opaque": false,
                "can_fail": true,
                "can_diverge": false,
                "is_rec": false,
                "reducible": false
            },
            {
                "def_id": 21,
                "lean_name": "demo.guarded",
                "extract_name": "demo.guarded",
                "lean_file": "Demo/Extraction/Funs.lean",
                "rust_name": "demo::guarded",
                "rust_pattern": "demo::guarded",
                "is_local": true,
                "source": { "file": "src/lib.rs", "begin_line": 5, "end_line": 14 },
                "is_opaque": false,
                "can_fail": true,
                "can_diverge": false,
                "is_rec": false,
                "reducible": false
            },
            {
                "def_id": 22,
                "lean_name": "demo.entry",
                "extract_name": "demo.entry",
                "lean_file": "Demo/Extraction/Funs.lean",
                "rust_name": "demo::entry",
                "rust_pattern": "demo::entry",
                "is_local": true,
                "source": { "file": "src/lib.rs", "begin_line": 16, "end_line": 26 },
                "is_opaque": false,
                "can_fail": true,
                "can_diverge": false,
                "is_rec": false,
                "reducible": false
            }
        ],
        "types": [],
        "globals": [],
        "trait_decls": [],
        "trait_impls": []
    }))
    .unwrap()
}

fn sample_llbc_three_layer() -> serde_json::Value {
    serde_json::from_str(
        r#"{
        "charon_version": "0.1.333",
        "has_errors": false,
        "translated": {
            "crate_name": "demo",
            "files": [{ "id": 0, "name": { "Local": "src/lib.rs" } }],
            "type_decls": [
                { "item_meta": { "name": [{ "Ident": ["core", 0] }, { "Ident": ["option", 0] }, { "Ident": ["Option", 0] }] } }
            ],
            "fun_decls": [
                null, null, null, null, null, null, null, null, null, null,
                null, null, null, null, null, null, null, null, null, null,
                {
                    "item_meta": { "is_local": true, "name": [{ "Ident": ["demo", 0] }, { "Ident": ["within", 0] }] },
                    "body": { "Structured": {
                        "locals": { "arg_count": 3, "locals": [
                            { "index": 0, "name": null },
                            { "index": 1, "name": "end" },
                            { "index": 2, "name": "available" },
                            { "index": 3, "name": "cutoff" }
                        ]},
                        "body": { "statements": [{ "kind": "Return" }] }
                    }}
                },
                {
                    "item_meta": { "is_local": true, "name": [{ "Ident": ["demo", 0] }, { "Ident": ["guarded", 0] }] },
                    "body": { "Structured": {
                        "locals": { "arg_count": 3, "locals": [
                            { "index": 0, "name": null },
                            { "index": 1, "name": "end" },
                            { "index": 2, "name": "available" },
                            { "index": 3, "name": "cutoff" },
                            { "index": 4, "name": "tmp_end" },
                            { "index": 5, "name": "tmp_avail" },
                            { "index": 6, "name": "tmp_cut" }
                        ]},
                        "body": { "statements": [
                            { "id": 10, "kind": { "Switch": {
                                "data": {
                                    "branches": [[{ "Value": [17, [{ "Bool": false }]] }, 1]],
                                    "fallback": 0
                                },
                                "branches": [
                                    { "statements": [{ "kind": "Return" }] },
                                    { "statements": [
                                        { "id": 11, "kind": { "Assign": [
                                            { "kind": { "Local": 4 } },
                                            { "Use": [{ "Copy": [{ "kind": { "Local": 1 } }] }] }
                                        ]}},
                                        { "id": 12, "kind": { "Assign": [
                                            { "kind": { "Local": 5 } },
                                            { "Use": [{ "Copy": [{ "kind": { "Local": 2 } }] }] }
                                        ]}},
                                        { "id": 13, "kind": { "Assign": [
                                            { "kind": { "Local": 6 } },
                                            { "Use": [{ "Copy": [{ "kind": { "Local": 3 } }] }] }
                                        ]}},
                                        { "id": 14, "span": { "data": { "file_id": 0, "beg": { "line": 9, "col": 7 }, "end": { "line": 9, "col": 35 } } },
                                          "kind": { "Call": {
                                            "call": {
                                                "func": { "Regular": { "kind": { "Fun": 20 } } },
                                                "args": [
                                                    { "Move": { "kind": { "Local": 4 } } },
                                                    { "Move": { "kind": { "Local": 5 } } },
                                                    { "Move": { "kind": { "Local": 6 } } }
                                                ]
                                            },
                                            "dest": { "kind": { "Local": 0 } }
                                        }}},
                                        { "kind": "Return" }
                                    ]}
                                ]
                            }}}
                        ]}
                    }}
                },
                {
                    "item_meta": { "is_local": true, "name": [{ "Ident": ["demo", 0] }, { "Ident": ["entry", 0] }] },
                    "body": { "Structured": {
                        "locals": { "arg_count": 4, "locals": [
                            { "index": 0, "name": null },
                            { "index": 1, "name": "flag" },
                            { "index": 2, "name": "end" },
                            { "index": 3, "name": "available" },
                            { "index": 4, "name": "cutoff" },
                            { "index": 5, "name": "a" },
                            { "index": 6, "name": "v" }
                        ]},
                        "body": { "statements": [
                            { "id": 20, "kind": { "Switch": {
                                "data": {
                                    "branches": [[{ "Deduplicated": 17 }, 1]],
                                    "fallback": 0
                                },
                                "branches": [
                                    { "statements": [] },
                                    { "statements": [
                                        { "id": 21, "kind": { "Call": {
                                            "call": {
                                                "func": { "Regular": { "kind": { "Fun": 21 } } },
                                                "args": [
                                                    { "Move": { "kind": { "Local": 2 } } },
                                                    { "Move": { "kind": { "Local": 3 } } },
                                                    { "Move": { "kind": { "Local": 4 } } }
                                                ]
                                            },
                                            "dest": { "kind": { "Local": 5 } }
                                        }}},
                                        { "id": 22, "kind": { "Switch": {
                                            "data": {
                                                "branches": [
                                                    [{ "Value": [19, [{ "Discriminant": [{ "id": 0 }, 0] }]] }, 0],
                                                    [{ "Value": [20, [{ "Discriminant": [{ "id": 0 }, 1] }]] }, 1]
                                                ],
                                                "fallback": null
                                            },
                                            "branches": [
                                                { "statements": [{ "kind": "Return" }] },
                                                { "statements": [
                                                    { "id": 23, "kind": { "Assign": [
                                                        { "kind": { "Local": 6 } },
                                                        { "Use": [{ "Copy": [{ "kind": { "Projection": [{ "kind": { "Local": 5 } }, { "Field": [1, 0] }] } }] }] }
                                                    ]}},
                                                    { "id": 24, "kind": { "Call": {
                                                        "call": {
                                                            "func": { "Regular": { "kind": { "Fun": 21 } } },
                                                            "args": [
                                                                { "Move": { "kind": { "Local": 6 } } },
                                                                { "Move": { "kind": { "Local": 3 } } },
                                                                { "Move": { "kind": { "Local": 4 } } }
                                                            ]
                                                        },
                                                        "dest": { "kind": { "Local": 0 } }
                                                    }}},
                                                    { "kind": "Return" }
                                                ]}
                                            ]
                                        }}},
                                        { "kind": "Return" }
                                    ]}
                                ]
                            }}},
                            { "id": 25, "kind": { "Call": {
                                "call": {
                                    "func": { "Regular": { "kind": { "Fun": 21 } } },
                                    "args": [
                                        { "Move": { "kind": { "Local": 2 } } },
                                        { "Move": { "kind": { "Local": 3 } } },
                                        { "Move": { "kind": { "Local": 4 } } }
                                    ]
                                },
                                "dest": { "kind": { "Local": 0 } }
                            }}},
                            "Return"
                        ]}
                    }}
                }
            ]
        }
    }"#,
    )
    .unwrap()
}

fn sample_decls() -> Vec<ExtractedLeanDecl> {
    ["demo.within", "demo.guarded", "demo.entry"]
        .into_iter()
        .map(|fqn| ExtractedLeanDecl {
            lean_fqn: fqn.to_string(),
            module_name: "Demo.Extraction.Funs".to_string(),
            rust_doc_path: None,
            source_file: Some("src/lib.rs".to_string()),
            source_line: Some(1),
            source_col: Some(0),
        })
        .collect()
}

fn sample_specs() -> Vec<CallsiteObligationSpec> {
    vec![
        CallsiteObligationSpec {
            obligation_id: "guarded_within_0".to_string(),
            entry: "demo::entry".to_string(),
            caller: "demo::guarded".to_string(),
            callee: "demo::within".to_string(),
            branch_path_signature: "bool:false".to_string(),
            ordinal_in_branch: 0,
            theorem: "guarded_spec".to_string(),
            callee_theorem: Some("within_spec".to_string()),
            pre_predicate: Some("True".to_string()),
            post_predicate: Some("within_post".to_string()),
            result_spec: Some("expectedGuarded".to_string()),
            forbid_panic_as_reject: true,
            arg_roles: vec![
                ArgRoleSpec {
                    position: 0,
                    role: "end_ts".to_string(),
                    expected_origin: ExpectedArgOrigin::CallerParam { index: 0 },
                },
                ArgRoleSpec {
                    position: 1,
                    role: "available_ts".to_string(),
                    expected_origin: ExpectedArgOrigin::CallerParam { index: 1 },
                },
                ArgRoleSpec {
                    position: 2,
                    role: "cutoff_ts".to_string(),
                    expected_origin: ExpectedArgOrigin::CallerParam { index: 2 },
                },
            ],
        },
        CallsiteObligationSpec {
            obligation_id: "entry_true_guarded_0".to_string(),
            entry: "demo::entry".to_string(),
            caller: "demo::entry".to_string(),
            callee: "demo::guarded".to_string(),
            branch_path_signature: "bool:true".to_string(),
            ordinal_in_branch: 0,
            theorem: "entry_spec".to_string(),
            callee_theorem: Some("guarded_spec".to_string()),
            pre_predicate: None,
            post_predicate: None,
            result_spec: Some("expectedEntry".to_string()),
            forbid_panic_as_reject: true,
            arg_roles: vec![
                ArgRoleSpec {
                    position: 0,
                    role: "end_ts".to_string(),
                    expected_origin: ExpectedArgOrigin::CallerParam { index: 1 },
                },
                ArgRoleSpec {
                    position: 1,
                    role: "available_ts".to_string(),
                    expected_origin: ExpectedArgOrigin::CallerParam { index: 2 },
                },
                ArgRoleSpec {
                    position: 2,
                    role: "cutoff_ts".to_string(),
                    expected_origin: ExpectedArgOrigin::CallerParam { index: 3 },
                },
            ],
        },
        CallsiteObligationSpec {
            obligation_id: "entry_false_guarded_0".to_string(),
            entry: "demo::entry".to_string(),
            caller: "demo::entry".to_string(),
            callee: "demo::guarded".to_string(),
            branch_path_signature: "bool:false".to_string(),
            ordinal_in_branch: 0,
            theorem: "entry_spec".to_string(),
            callee_theorem: Some("guarded_spec".to_string()),
            pre_predicate: None,
            post_predicate: None,
            result_spec: Some("expectedEntry".to_string()),
            forbid_panic_as_reject: true,
            arg_roles: vec![],
        },
        CallsiteObligationSpec {
            obligation_id: "entry_false_some_guarded_0".to_string(),
            entry: "demo::entry".to_string(),
            caller: "demo::entry".to_string(),
            callee: "demo::guarded".to_string(),
            branch_path_signature: "bool:false/variant:core::option::Option#1".to_string(),
            ordinal_in_branch: 0,
            theorem: "entry_spec".to_string(),
            callee_theorem: Some("guarded_spec".to_string()),
            pre_predicate: None,
            post_predicate: None,
            result_spec: Some("expectedEntry".to_string()),
            forbid_panic_as_reject: true,
            arg_roles: vec![
                ArgRoleSpec {
                    position: 0,
                    role: "chained_end".to_string(),
                    expected_origin: ExpectedArgOrigin::CallResultField {
                        obligation_id: "entry_false_guarded_0".to_string(),
                        variant: Some(1),
                        field: 0,
                    },
                },
                ArgRoleSpec {
                    position: 1,
                    role: "available_ts".to_string(),
                    expected_origin: ExpectedArgOrigin::CallerParam { index: 2 },
                },
                ArgRoleSpec {
                    position: 2,
                    role: "cutoff_ts".to_string(),
                    expected_origin: ExpectedArgOrigin::CallerParam { index: 3 },
                },
            ],
        },
    ]
}

#[test]
fn translation_json_parser_validates_schema_versions_and_rejects_malformed() {
    let parsed = parse_translation_json(&sample_translation_json_bytes(), "demo", "").unwrap();
    assert_eq!(parsed.schema_version, TRANSLATION_JSON_SCHEMA_VERSION);
    assert_eq!(parsed.functions.len(), 3);
    assert_eq!(parsed.local_functions_by_def_id().len(), 3);
    assert_eq!(parsed.local_functions_by_lean_name().len(), 3);
    validate_aeneas_version_lock(&parsed.aeneas_version, Some("build-cfd79c8")).unwrap();

    // Crate mismatch rejected.
    assert!(parse_translation_json(&sample_translation_json_bytes(), "other", "").is_err());

    // Incompatible version lock rejected.
    assert!(validate_aeneas_version_lock("build-unknown", Some("build-cfd79c8")).is_err());
    assert!(validate_aeneas_version_lock("build-unknown", None).is_err());
    assert!(validate_aeneas_version_lock("", None).is_err());

    // Missing required top-level key rejected.
    let missing_key = serde_json::to_vec(&json!({
        "aeneas_version": "build-cfd79c8",
        "charon_version": "0.1.333",
        "crate": "demo"
    }))
    .unwrap();
    assert!(parse_translation_json(&missing_key, "demo", "").is_err());

    // Incompatible explicit schema_version rejected.
    let bad_ver = serde_json::to_vec(&json!({
        "schema_version": "aeneas-translation-json/v99",
        "aeneas_version": "build-cfd79c8",
        "charon_version": "0.1.333",
        "crate": "demo",
        "functions": [], "types": [], "globals": [], "trait_decls": [], "trait_impls": []
    }))
    .unwrap();
    assert!(parse_translation_json(&bad_ver, "demo", "").is_err());

    // Duplicate def_id and bad line range rejected.
    let dup_def = serde_json::to_vec(&json!({
        "aeneas_version": "build-cfd79c8",
        "charon_version": "0.1.333",
        "crate": "demo",
        "functions": [
            { "def_id": 1, "lean_name": "a", "extract_name": "a", "lean_file": "F.lean", "rust_name": "demo::a", "is_local": true, "is_opaque": false, "can_fail": false, "can_diverge": false, "is_rec": false },
            { "def_id": 1, "lean_name": "b", "extract_name": "b", "lean_file": "F.lean", "rust_name": "demo::b", "is_local": true, "is_opaque": false, "can_fail": false, "can_diverge": false, "is_rec": false }
        ],
        "types": [], "globals": [], "trait_decls": [], "trait_impls": []
    }))
    .unwrap();
    assert!(parse_translation_json(&dup_def, "demo", "").is_err());

    let bad_span = serde_json::to_vec(&json!({
        "aeneas_version": "build-cfd79c8",
        "charon_version": "0.1.333",
        "crate": "demo",
        "functions": [
            { "def_id": 1, "lean_name": "a", "extract_name": "a", "lean_file": "F.lean", "rust_name": "demo::a", "is_local": true, "source": { "file": "crates/demo/src/lib.rs", "begin_line": 10, "end_line": 5 }, "is_opaque": false, "can_fail": false, "can_diverge": false, "is_rec": false }
        ],
        "types": [], "globals": [], "trait_decls": [], "trait_impls": []
    }))
    .unwrap();
    assert!(parse_translation_json(&bad_span, "demo", "crates/demo").is_err());

    // Disk discovery and ambiguity check.
    let dir = tempdir().unwrap();
    assert_eq!(find_translation_json(dir.path()).unwrap(), None);
    let tj_path = dir.path().join("translation.json");
    fs::write(&tj_path, sample_translation_json_bytes()).unwrap();
    assert_eq!(
        find_translation_json(dir.path()).unwrap(),
        Some(tj_path.clone())
    );
    let loaded =
        load_and_validate_translation_json(&tj_path, "demo", "", Some("build-cfd79c8")).unwrap();
    assert_eq!(loaded.crate_name, "demo");

    fs::create_dir_all(dir.path().join("sub")).unwrap();
    fs::write(
        dir.path().join("sub/translation.json"),
        sample_translation_json_bytes(),
    )
    .unwrap();
    assert!(find_translation_json(dir.path()).is_err());
}

#[test]
fn three_layer_callsite_inventory_and_arg_roles_catch_swaps_and_unregistered_calls() {
    let tj = parse_translation_json(&sample_translation_json_bytes(), "demo", "").unwrap();
    let walk = llbc_walk::walk_llbc_value(&sample_llbc_three_layer(), "demo", "", &[]).unwrap();
    let mut fn_thms = BTreeMap::new();
    fn_thms.insert("demo::within".to_string(), vec!["within_spec".to_string()]);
    fn_thms.insert(
        "demo::guarded".to_string(),
        vec!["guarded_spec".to_string()],
    );
    fn_thms.insert("demo::entry".to_string(), vec!["entry_spec".to_string()]);

    let inv = build_callsite_inventory(&CallsiteInventoryInput {
        llbc_walk: &walk,
        translation: &tj,
        extracted_decls: &sample_decls(),
        entries: &["demo::entry".to_string()],
        function_theorems: &fn_thms,
        helper_modules: &["proofs/Helpers.lean".to_string()],
        model_deps: &["Model".to_string()],
    });
    assert!(inv.mapping_errors.is_empty());
    assert!(inv.unsupported_calls.is_empty());
    assert_eq!(inv.callsites.len(), 4);

    let specs = sample_specs();
    let proved: BTreeSet<String> = ["within_spec", "guarded_spec", "entry_spec"]
        .into_iter()
        .map(str::to_string)
        .collect();
    let eval = evaluate_callsite_obligations(&CallsiteEvalInput {
        inventory: &inv,
        specs: &specs,
        proved_theorems: &proved,
        runtime_profile: RuntimeProfile::AeneasCore,
    });
    assert!(eval.passed, "violations: {:?}", eval.violations);
    assert_eq!(eval.summary.total_project_callsites, 4);
    assert_eq!(eval.summary.passed_obligations, 4);
    assert_eq!(eval.skeletons.len(), 4);
    assert!(eval.skeletons[0].lean_goal_skeleton.contains("WP.spec"));

    // Swap symmetric args available <-> cutoff in guarded -> within even when all theorems pass!
    let mut swapped_inv = inv.clone();
    for cs in &mut swapped_inv.callsites {
        if cs.anchor.caller_def_path == "demo::guarded" {
            cs.arg_origins.swap(1, 2);
        }
    }
    let swapped_eval = evaluate_callsite_obligations(&CallsiteEvalInput {
        inventory: &swapped_inv,
        specs: &specs,
        proved_theorems: &proved,
        runtime_profile: RuntimeProfile::AeneasCore,
    });
    assert!(!swapped_eval.passed);
    assert_eq!(swapped_eval.summary.arg_role_violations, 2);
    assert!(swapped_eval
        .violations
        .iter()
        .any(|v| v.kind == CallsiteViolationKind::ArgRoleViolation));

    // Add unregistered extra call guarded() in entry true branch (total 4 -> 5) -> BLOCKED!
    let mut extra_inv = inv.clone();
    extra_inv.callsites.push(CallsiteRecord {
        obligation_id: None,
        anchor: CallsiteAnchor {
            caller_def_path: "demo::entry".to_string(),
            callee_def_path: "demo::guarded".to_string(),
            branch_path_signature: "bool:true".to_string(),
            ordinal_in_branch: 1,
        },
        caller_lean_name: "demo.entry".to_string(),
        callee_lean_name: Some("demo.guarded".to_string()),
        call_kind: CallKind::ProjectLocal,
        arg_origins: Vec::new(),
        result_binding: None,
        span: None,
        llbc_stmt_id: Some(99),
        can_panic: false,
    });
    let extra_eval = evaluate_callsite_obligations(&CallsiteEvalInput {
        inventory: &extra_inv,
        specs: &specs,
        proved_theorems: &proved,
        runtime_profile: RuntimeProfile::AeneasCore,
    });
    assert!(!extra_eval.passed);
    assert_eq!(extra_eval.summary.unregistered_callsites, 1);

    // Deleted edge / inline bypass -> BLOCKED!
    let mut deleted_inv = inv.clone();
    deleted_inv
        .callsites
        .retain(|c| c.anchor.callee_def_path != "demo::within");
    let deleted_eval = evaluate_callsite_obligations(&CallsiteEvalInput {
        inventory: &deleted_inv,
        specs: &specs,
        proved_theorems: &proved,
        runtime_profile: RuntimeProfile::MinimalPrelude,
    });
    assert!(!deleted_eval.passed);
    assert_eq!(deleted_eval.summary.missing_callsites, 1);
    assert!(deleted_eval.skeletons[0]
        .lean_goal_skeleton
        .contains("minimal_prelude #904"));
}

#[test]
fn detects_unsupported_calls_recursion_indirect_dynamic_closure_and_external() {
    let llbc = json!({
        "charon_version": "0.1.333",
        "has_errors": false,
        "translated": {
            "crate_name": "bad",
            "files": [{ "id": 0, "name": { "Local": "src/lib.rs" } }],
            "type_decls": [],
            "fun_decls": [
                {
                    "item_meta": { "is_local": true, "name": [{ "Ident": ["bad", 0] }, { "Ident": ["rec_a", 0] }] },
                    "body": { "Structured": { "locals": { "arg_count": 1, "locals": [] }, "body": { "statements": [
                        { "id": 1, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 0 } } }, "args": [] } } } },
                        { "id": 2, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 1 } } }, "args": [] } } } },
                        { "id": 3, "kind": { "Call": { "call": { "func": { "Dynamic": [] }, "args": [] } } } },
                        { "id": 4, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "TraitMethod": [{ "kind": "Dyn" }, "run", null] } } }, "args": [] } } } },
                        { "id": 5, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 2 } } }, "args": [] } } } },
                        { "id": 6, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 3 } } }, "args": [] } } } },
                        { "id": 7, "kind": { "Assign": [{ "kind": { "Local": 1 } }, { "Aggregate": [{ "Closure": 0 }, []] }] } },
                        "Return"
                    ]}}}
                },
                {
                    "item_meta": { "is_local": true, "name": [{ "Ident": ["bad", 0] }, { "Ident": ["rec_b", 0] }] },
                    "body": { "Structured": { "locals": { "arg_count": 1, "locals": [] }, "body": { "statements": [
                        { "id": 8, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 0 } } }, "args": [] } } } },
                        "Return"
                    ]}}}
                },
                { "item_meta": { "is_local": false, "name": [{ "Ident": ["std", 0] }, { "Ident": ["fs", 0] }, { "Ident": ["read", 0] }] } },
                { "item_meta": { "is_local": false, "name": [{ "Ident": ["core", 0] }, { "Ident": ["cmp", 0] }, { "Ident": ["Ord", 0] }, { "Ident": ["min", 0] }] } }
            ]
        }
    });
    let walk = llbc_walk::walk_llbc_value(&llbc, "bad", "", &[]).unwrap();
    let reasons: Vec<UnsupportedCallReason> =
        walk.unsupported_calls.iter().map(|u| u.reason).collect();
    assert!(reasons.contains(&UnsupportedCallReason::SelfRecursion));
    assert!(reasons.contains(&UnsupportedCallReason::MutualRecursion));
    assert!(reasons.contains(&UnsupportedCallReason::IndirectOrDynamicCall));
    assert!(reasons.contains(&UnsupportedCallReason::DynamicDispatch));
    assert!(reasons.contains(&UnsupportedCallReason::EscapingClosure));
    assert!(reasons.contains(&UnsupportedCallReason::UnmodeledExternalCall));
    // Allowlisted primitive core::cmp::Ord::min is classified cleanly as AllowlistedPrimitive!
    let rec_a = &walk.functions["bad::rec_a"];
    assert!(rec_a
        .callsites
        .iter()
        .any(|c| c.call_kind == CallKind::AllowlistedPrimitive));
}

#[test]
fn branch_path_signature_normalizes_stable_refactors_and_flags_structural_moves() {
    let root = BranchPath::root();
    assert_eq!(root.signature(), "root");
    let p_true = root.push(BranchDecision::Bool { value: true });
    let p_false_some =
        root.push(BranchDecision::Bool { value: false })
            .push(BranchDecision::Variant {
                adt: "core::option::Option".to_string(),
                variant_idx: 1,
            });
    assert_eq!(p_true.signature(), "bool:true");
    assert_eq!(
        p_false_some.signature(),
        "bool:false/variant:core::option::Option#1"
    );

    // Int and Otherwise formatting.
    let p_int = normalize_branch_path(&[
        BranchDecision::Int {
            value: "U32:42".to_string(),
        },
        BranchDecision::Otherwise,
    ]);
    assert_eq!(p_int.signature(), "int:U32:42/otherwise");

    // Complementary bool fallback normalization: if-else vs match bool produce identical signatures.
    let if_sw = json!({
        "branches": [[{ "Value": [1, [{ "Bool": false }]] }, 1]],
        "fallback": 0
    });
    let match_sw = json!({
        "branches": [
            [{ "Value": [2, [{ "Bool": true }]] }, 0],
            [{ "Value": [3, [{ "Bool": false }]] }, 1]
        ],
        "fallback": null
    });
    let empty_const = BTreeMap::new();
    let empty_types = BTreeMap::new();
    let d1 = branch_sig::resolve_switch_branch_decisions(&if_sw, 2, &empty_const, &empty_types);
    let d2 = branch_sig::resolve_switch_branch_decisions(&match_sw, 2, &empty_const, &empty_types);
    assert_eq!(d1, d2);
}

#[test]
fn submodule_layout_plans_topological_olean_layers_and_rejects_cycles() {
    let mods = vec![
        SpecModuleDecl {
            name: "Entry".to_string(),
            file: "proofs/Entry.lean".into(),
            imports: vec!["Guarded".to_string()],
            functions: vec!["demo::entry".to_string()],
            theorems: vec!["entry_spec".to_string()],
        },
        SpecModuleDecl {
            name: "LeafWithin".to_string(),
            file: "proofs/LeafWithin.lean".into(),
            imports: vec![],
            functions: vec!["demo::within".to_string()],
            theorems: vec!["within_spec".to_string()],
        },
        SpecModuleDecl {
            name: "Guarded".to_string(),
            file: "proofs/Guarded.lean".into(),
            imports: vec!["LeafWithin".to_string()],
            functions: vec!["demo::guarded".to_string()],
            theorems: vec!["guarded_spec".to_string()],
        },
    ];
    let known: BTreeSet<&str> = ["within_spec", "guarded_spec", "entry_spec"]
        .into_iter()
        .collect();
    modules::validate_spec_modules(&mods, &known).unwrap();
    let layout = plan_lean_submodule_layout(&mods, &[], &sample_specs(), None).unwrap();
    assert_eq!(layout.layout_version, SUBMODULE_LAYOUT_VERSION);
    let ordered_names: Vec<&str> = layout
        .modules
        .iter()
        .map(|u| u.module_name.as_str())
        .collect();
    assert_eq!(
        ordered_names,
        vec!["Solution.LeafWithin", "Solution.Guarded", "Solution.Entry"]
    );
    assert_eq!(layout.modules[0].layer_depth, 0);
    assert_eq!(layout.modules[1].layer_depth, 1);
    assert_eq!(layout.modules[2].layer_depth, 2);
    assert_eq!(
        layout.modules[0].olean_rel_path,
        "out/Solution/LeafWithin.olean"
    );

    let rendered = render_submodule_files(
        layout,
        &[
            "theorem within_spec : True := trivial".to_string(),
            "theorem guarded_spec : True := trivial".to_string(),
            "theorem entry_spec : True := trivial".to_string(),
        ],
        RuntimeProfile::AeneasCore,
    )
    .unwrap();
    assert!(rendered
        .root_solution_lean
        .contains("import Solution.LeafWithin"));
    assert!(rendered
        .root_solution_lean
        .contains("import Solution.Entry"));
    assert!(rendered.submodule_files[1]
        .1
        .contains("import Solution.LeafWithin"));

    // Cycle rejected fail-closed.
    let cyclic = vec![
        SpecModuleDecl {
            name: "A".to_string(),
            file: "a.lean".into(),
            imports: vec!["B".to_string()],
            functions: vec![],
            theorems: vec![],
        },
        SpecModuleDecl {
            name: "B".to_string(),
            file: "b.lean".into(),
            imports: vec!["A".to_string()],
            functions: vec![],
            theorems: vec![],
        },
    ];
    assert!(modules::validate_spec_modules(&cyclic, &known).is_err());

    // Importing Challenge is forbidden.
    let bad_imp = vec![SpecModuleDecl {
        name: "A".to_string(),
        file: "a.lean".into(),
        imports: vec!["Challenge".to_string()],
        functions: vec![],
        theorems: vec![],
    }];
    assert!(modules::validate_spec_modules(&bad_imp, &known).is_err());
}

#[test]
fn diagnostics_isolate_primary_failure_blocked_by_dep_sorry_recovery_and_unknown() {
    let mut thm_deps = BTreeMap::new();
    thm_deps.insert("within_spec".to_string(), BTreeSet::new());
    thm_deps.insert(
        "guarded_spec".to_string(),
        BTreeSet::from(["within_spec".to_string()]),
    );
    thm_deps.insert(
        "entry_spec".to_string(),
        BTreeSet::from(["guarded_spec".to_string()]),
    );
    thm_deps.insert("unrelated_spec".to_string(), BTreeSet::new());

    let graph = CallsiteDependencyGraph {
        entries: vec!["demo::entry".to_string()],
        theorem_deps: thm_deps,
        ..CallsiteDependencyGraph::default()
    };
    let cmp_failed = ComparatorReport {
        enabled: true,
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::AeneasCore,
        sandbox: "bwrap".to_string(),
        external_kernels: vec!["nanoda_bin".to_string()],
        exit_code: Some(1),
        lean_build_passed: false,
        lean_kernel_ran: false,
        lean_kernel_accepted: false,
        nanoda_kernel_ran: false,
        nanoda_kernel_accepted: Some(false),
        solution_okay: false,
        model_lean_sha256: "abc".to_string(),
        errors: vec!["Lean compilation failed".to_string()],
    };
    let sources = vec![(
        "Solution.lean".to_string(),
        "import Model\ntheorem within_spec : True := by\n  omega\ntheorem guarded_spec : True := by\n  step\ntheorem entry_spec : True := by\n  step\ntheorem unrelated_spec : True := trivial\n"
            .to_string(),
    )];
    let compile_out = "Solution.lean:3:2: error: omega could not prove goal\n\
                       Solution.lean:4:8: warning: declaration uses 'sorry' for 'guarded_spec'\n";

    let diag = build_group_diagnostics(&GroupDiagnosticsInput {
        mode: VerificationMode::Critical,
        required_theorems: &[
            "within_spec".to_string(),
            "guarded_spec".to_string(),
            "entry_spec".to_string(),
            "unrelated_spec".to_string(),
        ],
        proved_theorems: &BTreeSet::new(),
        comparator: Some(&cmp_failed),
        solution_compile_output: compile_out,
        solution_sources: &sources,
        dep_graph: Some(&graph),
        callsite_specs: &sample_specs(),
        callsite_eval: None,
        whole_group_passed: false,
    });
    assert!(!diag.whole_group_passed);
    assert_eq!(diag.lean_kernel_state, KernelRunState::NotRun);
    assert_eq!(diag.nanoda_kernel_state, KernelRunState::NotRun);
    assert_eq!(diag.primary_failure_count, 1);
    assert_eq!(diag.blocked_by_dependency_count, 2);
    assert_eq!(diag.not_run_count, 1);

    let by_name: BTreeMap<&str, &TheoremDiagnostic> = diag
        .theorem_diagnostics
        .iter()
        .map(|d| (d.theorem.as_str(), d))
        .collect();
    assert_eq!(
        by_name["within_spec"].attribution,
        DiagnosticAttribution::PrimaryFailure
    );
    assert_eq!(
        by_name["guarded_spec"].attribution,
        DiagnosticAttribution::BlockedByDependency
    );
    assert_eq!(
        by_name["entry_spec"].attribution,
        DiagnosticAttribution::BlockedByDependency
    );
    assert_eq!(
        by_name["unrelated_spec"].attribution,
        DiagnosticAttribution::NotRun
    );

    // Lean 4.36 real synthetic sorry format (`Solution/Guarded.lean:4:8: warning: declaration uses 'sorry'`,
    // without any quoted theorem name) must be mapped via `solution_sources` spans.
    let lean436_sources = vec![(
        "Solution/Guarded.lean".to_string(),
        "import Model\nimport Solution.Within\ntheorem within_spec : True := by\n  omega\ntheorem guarded_spec : True := by\n  step\n".to_string(),
    )];
    let lean436_out = "Solution/Guarded.lean:4:2: error: omega could not prove goal\n\
                       Solution/Guarded.lean:5:8: warning: declaration uses 'sorry'\n";
    let isolated_436 =
        isolate_synthetic_sorry_lines_with_sources(lean436_out, false, &lean436_sources);
    assert!(isolated_436.contains("guarded_spec"));
    assert!(
        isolate_synthetic_sorry_lines_with_sources(lean436_out, true, &lean436_sources).is_empty()
    );

    let diag_436 = build_group_diagnostics(&GroupDiagnosticsInput {
        mode: VerificationMode::Critical,
        required_theorems: &["within_spec".to_string(), "guarded_spec".to_string()],
        proved_theorems: &BTreeSet::from(["guarded_spec".to_string()]),
        comparator: Some(&cmp_failed),
        solution_compile_output: lean436_out,
        solution_sources: &lean436_sources,
        dep_graph: Some(&graph),
        callsite_specs: &[],
        callsite_eval: None,
        whole_group_passed: false,
    });
    let guarded_436 = diag_436
        .theorem_diagnostics
        .iter()
        .find(|d| d.theorem == "guarded_spec")
        .unwrap();
    assert!(guarded_436.synthetic_sorry_isolated);
    assert_eq!(
        guarded_436.attribution,
        DiagnosticAttribution::BlockedByDependency
    );

    // Unknown attribution when compile output has no mappable span.
    let unknown_diag = build_group_diagnostics(&GroupDiagnosticsInput {
        mode: VerificationMode::Strict,
        required_theorems: &["within_spec".to_string()],
        proved_theorems: &BTreeSet::new(),
        comparator: Some(&cmp_failed),
        solution_compile_output: "internal compiler error without span",
        solution_sources: &sources,
        dep_graph: None,
        callsite_specs: &[],
        callsite_eval: None,
        whole_group_passed: false,
    });
    assert_eq!(unknown_diag.unknown_count, 1);
    assert_eq!(
        unknown_diag.nanoda_kernel_state,
        KernelRunState::NotApplicable
    );
}

#[test]
fn group_reverification_leaf_edit_covers_both_upstream_layers_and_receipt_rejects_stale_and_cross_model(
) {
    let mut callees = BTreeMap::new();
    callees.insert(
        "demo::entry".to_string(),
        BTreeSet::from(["demo::guarded".to_string()]),
    );
    callees.insert(
        "demo::guarded".to_string(),
        BTreeSet::from(["demo::within".to_string()]),
    );
    callees.insert("demo::within".to_string(), BTreeSet::new());
    let callers = build_function_callers_map(&callees);
    let mut thm_fns = BTreeMap::new();
    thm_fns.insert(
        "within_spec".to_string(),
        BTreeSet::from(["demo::within".to_string()]),
    );
    thm_fns.insert(
        "guarded_spec".to_string(),
        BTreeSet::from(["demo::guarded".to_string()]),
    );
    thm_fns.insert(
        "entry_spec".to_string(),
        BTreeSet::from(["demo::entry".to_string()]),
    );

    let graph = CallsiteDependencyGraph {
        entries: vec!["demo::entry".to_string()],
        function_callees: callees,
        function_callers: callers,
        theorem_functions: thm_fns,
        ..CallsiteDependencyGraph::default()
    };

    // Leaf-only edit to `demo::within` MUST re-verify both upstream layers `guarded` and `entry`!
    let leaf_changed = BTreeSet::from(["demo::within".to_string()]);
    let decision = plan_group_reverification(&GroupReverificationInput {
        baseline_graph: &graph,
        candidate_graph: &graph,
        changed_functions: &leaf_changed,
        model_or_spec_or_tool_changed: false,
        scope_unclear: false,
    });
    assert_eq!(decision.scope, ReverificationScope::AffectedContractGroup);
    assert!(decision
        .selected_functions
        .contains(&"demo::within".to_string()));
    assert!(decision
        .selected_functions
        .contains(&"demo::guarded".to_string()));
    assert!(decision
        .selected_functions
        .contains(&"demo::entry".to_string()));
    assert_eq!(decision.selected_theorems.len(), 3);

    // Fallback to full selection when model/tool changed or scope unclear.
    let full_dec = plan_group_reverification(&GroupReverificationInput {
        baseline_graph: &graph,
        candidate_graph: &graph,
        changed_functions: &leaf_changed,
        model_or_spec_or_tool_changed: true,
        scope_unclear: false,
    });
    assert_eq!(full_dec.scope, ReverificationScope::FullSelectionFallback);

    // Receipt binding, stale rejection, and cross-model rejection.
    let mut receipt = VerificationReceipt {
        schema: VERIFICATION_RECEIPT_SCHEMA.to_string(),
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::AeneasCore,
        passed: true,
        candidate_sources_sha256: Some("src_v1".to_string()),
        candidate_contract_sha256: Some("cand_v1".to_string()),
        baseline_contract_sha256: Some("base_v1".to_string()),
        model_lean_sha256: Some("model_v1".to_string()),
        translation_json_sha256: Some("tj_v1".to_string()),
        translation_json_schema_version: Some(TRANSLATION_JSON_SCHEMA_VERSION.to_string()),
        aeneas_version: Some("build-cfd79c8".to_string()),
        branch_path_signature_version: Some(BRANCH_PATH_SIGNATURE_VERSION.to_string()),
        callsite_inventory_sha256: Some("inv_v1".to_string()),
        toolchain_digest_sha256: "tc_v1".to_string(),
        runtime_bundle_sha256: Some("rt_v1".to_string()),
        report_digest_sha256: String::new(),
    };
    receipt.report_digest_sha256 = compute_report_digest(&receipt);

    let ok_exp = ReceiptExpectation {
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::AeneasCore,
        candidate_sources_sha256: Some("src_v1"),
        candidate_contract_sha256: Some("cand_v1"),
        baseline_contract_sha256: Some("base_v1"),
        model_lean_sha256: Some("model_v1"),
        translation_json_sha256: Some("tj_v1"),
        callsite_inventory_sha256: Some("inv_v1"),
        toolchain_digest_sha256: "tc_v1",
        runtime_bundle_sha256: Some("rt_v1"),
    };
    verify_receipt_binding(&receipt, &ok_exp).unwrap();

    // Cross-model reuse rejected!
    let cross_model_exp = ReceiptExpectation {
        runtime_profile: RuntimeProfile::MinimalPrelude,
        ..ok_exp
    };
    let errs = verify_receipt_binding(&receipt, &cross_model_exp).unwrap_err();
    assert!(errs.iter().any(|e| e.contains("cross-model")));

    // Stale candidate sources rejected!
    let stale_exp = ReceiptExpectation {
        candidate_sources_sha256: Some("src_v2"),
        ..ok_exp
    };
    let stale_errs = verify_receipt_binding(&receipt, &stale_exp).unwrap_err();
    assert!(stale_errs.iter().any(|e| e.contains("stale receipt")));

    // Baseline anti-downgrade for callsite policy & specs.
    let base_pol = CallsitePolicyConfig {
        enabled: true,
        submodule_layout: true,
        entries: vec!["demo::entry".to_string()],
        allowlisted_primitives: vec![],
    };
    let weak_pol = CallsitePolicyConfig {
        enabled: false,
        submodule_layout: false,
        entries: vec![],
        allowlisted_primitives: vec!["unsafe::bypass".to_string()],
    };
    let base_specs = sample_specs();
    let mut violations = Vec::new();
    check_callsite_policy_against_baseline(
        &base_pol,
        &weak_pol,
        &base_specs,
        &base_specs[..2],
        &[],
        &[],
        &mut violations,
    );
    assert!(violations.len() >= 5, "violations: {violations:?}");

    // Even when trusted baseline has `callsites = []`, candidate CANNOT self-approve new callsites!
    let mut self_approve_violations = Vec::new();
    check_callsite_policy_against_baseline(
        &base_pol,
        &base_pol,
        &[],
        &base_specs[..1],
        &[],
        &[],
        &mut self_approve_violations,
    );
    assert!(
        self_approve_violations
            .iter()
            .any(|v| v.contains("unapproved callsite obligation")),
        "expected self-approval rejection, got: {self_approve_violations:?}"
    );

    // Diff callsite inventories catches added/removed/changed arg origins.
    let tj = parse_translation_json(&sample_translation_json_bytes(), "demo", "").unwrap();
    let walk = llbc_walk::walk_llbc_value(&sample_llbc_three_layer(), "demo", "", &[]).unwrap();
    let inv_a = build_callsite_inventory(&CallsiteInventoryInput {
        llbc_walk: &walk,
        translation: &tj,
        extracted_decls: &sample_decls(),
        entries: &["demo::entry".to_string()],
        function_theorems: &BTreeMap::new(),
        helper_modules: &[],
        model_deps: &[],
    });
    let mut inv_b = inv_a.clone();
    inv_b.callsites[0].arg_origins.reverse();
    let diff = diff_callsite_inventories(&inv_a, &inv_b);
    assert!(diff.has_changes());
    assert_eq!(diff.changed_arg_origins.len(), 1);
    let _ = SourceSpan {
        file: "src/lib.rs".to_string(),
        line: Some(1),
        col: Some(0),
        end_line: None,
        end_col: None,
    };
}

#[test]
fn covers_edge_cases_for_mapping_loss_panic_policy_submodules_and_receipts() {
    // 1. locate_llbc_file (direct, nested, missing, ambiguous) & walk_llbc_callsites from file.
    let dir = tempdir().unwrap();
    assert!(locate_llbc_file(dir.path(), "demo").is_err());
    let llbc_dir = dir.path().join("proofs/lean/llbc");
    fs::create_dir_all(&llbc_dir).unwrap();
    let direct = llbc_dir.join("demo.llbc");
    fs::write(
        &direct,
        serde_json::to_vec(&sample_llbc_three_layer()).unwrap(),
    )
    .unwrap();
    assert_eq!(locate_llbc_file(dir.path(), "demo").unwrap(), direct);
    let walked = walk_llbc_callsites(&direct, "demo", "", &[]).unwrap();
    assert_eq!(walked.functions.len(), 3);

    // Nested single file fallback when name differs.
    fs::remove_file(&direct).unwrap();
    let nested = dir.path().join("proofs/lean/sub/other.llbc");
    fs::create_dir_all(nested.parent().unwrap()).unwrap();
    fs::write(&nested, b"{}").unwrap();
    assert_eq!(locate_llbc_file(dir.path(), "demo").unwrap(), nested);
    // Ambiguous two files rejected.
    fs::write(llbc_dir.join("second.llbc"), b"{}").unwrap();
    assert!(locate_llbc_file(dir.path(), "demo").is_err());

    // 2. Mapping loss detection: missing in translation, opaque, recursive, missing/ambiguous Lean decl.
    let mut bad_tj = parse_translation_json(&sample_translation_json_bytes(), "demo", "").unwrap();
    bad_tj.functions[0].is_opaque = true;
    bad_tj.functions[1].is_rec = true;
    bad_tj.functions.pop(); // drop demo::entry so LLBC -> translation fails
    let mut dup_decls = sample_decls();
    dup_decls.push(dup_decls[0].clone()); // duplicate demo.within
    dup_decls.retain(|d| d.lean_fqn != "demo.guarded"); // missing demo.guarded
    let loss_inv = build_callsite_inventory(&CallsiteInventoryInput {
        llbc_walk: &walked,
        translation: &bad_tj,
        extracted_decls: &dup_decls,
        entries: &["demo::entry".to_string()],
        function_theorems: &BTreeMap::new(),
        helper_modules: &[],
        model_deps: &[],
    });
    let loss_steps: Vec<MappingLossStep> = loss_inv.mapping_errors.iter().map(|m| m.step).collect();
    assert!(loss_steps.contains(&MappingLossStep::OpaqueLocalFunction));
    assert!(loss_steps.contains(&MappingLossStep::RecursiveFunctionFlag));
    assert!(loss_steps.contains(&MappingLossStep::LlbcToTranslation));
    assert!(loss_steps.contains(&MappingLossStep::TranslationToLean));
    assert!(loss_steps.contains(&MappingLossStep::AmbiguousLeanTarget));

    // 3. Callsite contract spec validation errors & ArgOrigin variants & panic policy.
    let known: BTreeSet<&str> = ["guarded_spec", "within_spec", "entry_spec"]
        .into_iter()
        .collect();
    let valid = sample_specs();
    validate_callsite_contract_specs(&valid, &known).unwrap();

    let mut dup_id = valid.clone();
    dup_id[1].obligation_id = dup_id[0].obligation_id.clone();
    assert!(validate_callsite_contract_specs(&dup_id, &known).is_err());

    let mut bad_thm = valid.clone();
    bad_thm[0].theorem = "unknown_thm".to_string();
    assert!(validate_callsite_contract_specs(&bad_thm, &known).is_err());

    let mut dup_role_pos = valid.clone();
    dup_role_pos[0].arg_roles.push(ArgRoleSpec {
        position: 0,
        role: "dup".to_string(),
        expected_origin: ExpectedArgOrigin::AnyVerified,
    });
    assert!(validate_callsite_contract_specs(&dup_role_pos, &known).is_err());

    // Panic path without pre_predicate blocked when forbid_panic_as_reject = true.
    let mut panic_inv = build_callsite_inventory(&CallsiteInventoryInput {
        llbc_walk: &walked,
        translation: &parse_translation_json(&sample_translation_json_bytes(), "demo", "").unwrap(),
        extracted_decls: &sample_decls(),
        entries: &["demo::entry".to_string()],
        function_theorems: &BTreeMap::new(),
        helper_modules: &[],
        model_deps: &[],
    });
    for cs in &mut panic_inv.callsites {
        cs.can_panic = true;
    }
    let proved: BTreeSet<String> = ["within_spec", "guarded_spec", "entry_spec"]
        .into_iter()
        .map(str::to_string)
        .collect();
    let panic_eval = evaluate_callsite_obligations(&CallsiteEvalInput {
        inventory: &panic_inv,
        specs: &valid,
        proved_theorems: &proved,
        runtime_profile: RuntimeProfile::AeneasCore,
    });
    assert!(!panic_eval.passed);
    assert!(panic_eval
        .violations
        .iter()
        .any(|v| v.kind == CallsiteViolationKind::PanicInsteadOfNormalReject));

    // 4. Layered spec file layout (without explicit spec_modules) & submodule validation errors.
    let layered = plan_lean_submodule_layout(
        &[],
        &["leaf-within".to_string(), "entry".to_string()],
        &valid,
        Some(&panic_inv.dependency_graph),
    )
    .unwrap();
    assert_eq!(layered.modules.len(), 2);
    assert_eq!(layered.modules[0].module_name, "Solution.Mod0_leaf_within");
    assert!(layered.modules[1]
        .imports
        .contains(&"Solution.Mod0_leaf_within".to_string()));
    assert!(render_submodule_files(
        layered,
        &["only_one".to_string()],
        RuntimeProfile::MinimalPrelude
    )
    .is_err());

    assert!(modules::validate_spec_modules(
        &[SpecModuleDecl {
            name: "1bad".to_string(),
            file: "a.lean".into(),
            imports: vec![],
            functions: vec![],
            theorems: vec![],
        }],
        &known
    )
    .is_err());

    // 5. Receipt failure modes (bad schema, passed=false, mode downgrade, tampered digest, stale toolchain).
    let mut bad_receipt = VerificationReceipt {
        schema: "wrong/v0".to_string(),
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::AeneasCore,
        passed: false,
        candidate_sources_sha256: None,
        candidate_contract_sha256: None,
        baseline_contract_sha256: None,
        model_lean_sha256: None,
        translation_json_sha256: None,
        translation_json_schema_version: None,
        aeneas_version: None,
        branch_path_signature_version: None,
        callsite_inventory_sha256: None,
        toolchain_digest_sha256: "old_tc".to_string(),
        runtime_bundle_sha256: None,
        report_digest_sha256: "tampered".to_string(),
    };
    let exp = ReceiptExpectation {
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::AeneasCore,
        candidate_sources_sha256: None,
        candidate_contract_sha256: None,
        baseline_contract_sha256: None,
        model_lean_sha256: None,
        translation_json_sha256: None,
        callsite_inventory_sha256: None,
        toolchain_digest_sha256: "new_tc",
        runtime_bundle_sha256: None,
    };
    let r_errs = verify_receipt_binding(&bad_receipt, &exp).unwrap_err();
    assert!(r_errs.len() >= 5, "receipt errors: {r_errs:?}");
    bad_receipt.report_digest_sha256 = compute_report_digest(&bad_receipt);
    assert_eq!(canonical_def_path_to_lean("a::b::c"), "a.b.c");

    // 6. Diagnostics with comparator=None -> NotRun.
    let no_cmp_diag = build_group_diagnostics(&GroupDiagnosticsInput {
        mode: VerificationMode::Critical,
        required_theorems: &["within_spec".to_string()],
        proved_theorems: &BTreeSet::new(),
        comparator: None,
        solution_compile_output: "",
        solution_sources: &[],
        dep_graph: None,
        callsite_specs: &valid[..1],
        callsite_eval: None,
        whole_group_passed: false,
    });
    assert_eq!(no_cmp_diag.not_run_count, 1);
    assert_eq!(no_cmp_diag.lean_kernel_state, KernelRunState::NotRun);
    assert_eq!(no_cmp_diag.nanoda_kernel_state, KernelRunState::NotRun);

    // 7. Scalar switch decisions, BinaryOp/Assert/Loop/Abort LLBC statements, and ExprFromParam origins.
    let scalar_sw = json!({
        "branches": [
            [{ "Value": [1, [{ "Scalar": { "U32": 42 } }]] }, 0],
            [{ "Value": [2, [{ "Scalar": { "I32": -7 } }]] }, 1],
            [{ "Value": [3, [{ "Scalar": { "U64": "99" } }]] }, 2]
        ],
        "fallback": 3
    });
    let sdecs = branch_sig::resolve_switch_branch_decisions(
        &scalar_sw,
        4,
        &BTreeMap::new(),
        &BTreeMap::new(),
    );
    assert_eq!(sdecs[0].to_segment(), "int:U32:42");
    assert_eq!(sdecs[1].to_segment(), "int:I32:-7");
    assert_eq!(sdecs[2].to_segment(), "int:U64:99");
    assert_eq!(sdecs[3].to_segment(), "otherwise");

    let misc_llbc: serde_json::Value = serde_json::from_str(
        r#"{
        "charon_version": "0.1.333", "has_errors": false,
        "translated": {
            "crate_name": "misc", "files": [], "type_decls": [],
            "fun_decls": [
                { "item_meta": { "is_local": true, "name": [{ "Ident": ["misc", 0] }, { "Ident": ["callee", 0] }] },
                  "body": { "Structured": { "locals": { "arg_count": 1, "locals": [] }, "body": { "statements": [{ "kind": "Return" }] } } } },
                { "item_meta": { "is_local": true, "name": [{ "Ident": ["misc", 0] }, { "Ident": ["caller", 0] }] },
                  "body": { "Structured": { "locals": { "arg_count": 1, "locals": [] }, "body": { "statements": [
                    { "id": 1, "kind": { "Assign": [{ "kind": { "Local": 2 } }, { "BinaryOp": [{ "Add": "Panic" }, { "Move": { "kind": { "Local": 1 } } }, { "Const": { "Value": [1, 1] } }] }] } },
                    { "id": 2, "kind": { "Assign": [{ "kind": { "Local": 3 } }, { "BinaryOp": ["Le", { "Move": { "kind": { "Local": 2 } } }, { "Const": { "Value": [2, 10] } }] }] } },
                    { "id": 3, "kind": { "Assert": { "cond": true } } },
                    { "id": 4, "kind": { "Loop": { "statements": [
                        { "id": 5, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 0 } } }, "args": [{ "Move": { "kind": { "Local": 2 } } }] }, "dest": { "kind": { "Local": 0 } } } } }
                    ]}}},
                    { "id": 6, "kind": { "Abort": "Panic" } }
                  ]}}}
                }
            ]
        }}"#,
    )
    .unwrap();
    let misc_walk = llbc_walk::walk_llbc_value(&misc_llbc, "misc", "", &[]).unwrap();
    let caller_fn = &misc_walk.functions["misc::caller"];
    assert!(caller_fn.has_panic_path && caller_fn.has_loop);
    assert_eq!(caller_fn.callsites.len(), 1);

    let misc_tj = parse_translation_json(
        br#"{"aeneas_version":"build-cfd79c8","charon_version":"0.1.333","crate":"misc","functions":[{"def_id":0,"lean_name":"misc.callee","extract_name":"misc.callee","lean_file":"F.lean","rust_name":"misc::callee","is_local":true,"is_opaque":false,"can_fail":false,"can_diverge":false,"is_rec":false},{"def_id":1,"lean_name":"misc.caller","extract_name":"misc.caller","lean_file":"F.lean","rust_name":"misc::caller","is_local":true,"is_opaque":false,"can_fail":true,"can_diverge":false,"is_rec":false}],"types":[],"globals":[],"trait_decls":[],"trait_impls":[]}"#,
        "misc",
        "",
    )
    .unwrap();
    let misc_decls = vec![
        ExtractedLeanDecl {
            lean_fqn: "misc.callee".to_string(),
            module_name: "Misc.Extraction.Funs".to_string(),
            rust_doc_path: None,
            source_file: Some("src/lib.rs".to_string()),
            source_line: Some(1),
            source_col: Some(0),
        },
        ExtractedLeanDecl {
            lean_fqn: "misc.caller".to_string(),
            module_name: "Misc.Extraction.Funs".to_string(),
            rust_doc_path: None,
            source_file: Some("src/lib.rs".to_string()),
            source_line: Some(2),
            source_col: Some(0),
        },
    ];
    let misc_inv = build_callsite_inventory(&CallsiteInventoryInput {
        llbc_walk: &misc_walk,
        translation: &misc_tj,
        extracted_decls: &misc_decls,
        entries: &["misc::caller".to_string()],
        function_theorems: &BTreeMap::new(),
        helper_modules: &[],
        model_deps: &[],
    });
    assert!(misc_inv.mapping_errors.is_empty());

    // Empty extracted_decls MUST fail closed with TranslationToLean (never silently bypassed).
    let empty_decl_inv = build_callsite_inventory(&CallsiteInventoryInput {
        llbc_walk: &misc_walk,
        translation: &misc_tj,
        extracted_decls: &[],
        entries: &["misc::caller".to_string()],
        function_theorems: &BTreeMap::new(),
        helper_modules: &[],
        model_deps: &[],
    });
    assert!(empty_decl_inv
        .mapping_errors
        .iter()
        .any(|m| m.step == MappingLossStep::TranslationToLean));

    // Per-branch `can_panic` tracking: panic in branch A must NOT leak to sibling branch B,
    // while function-level `has_panic_path` still records true and post-join inherits panic.
    let branch_panic_llbc: serde_json::Value = serde_json::from_str(
        r#"{
        "charon_version": "0.1.333", "has_errors": false,
        "translated": {
            "crate_name": "bp", "files": [], "type_decls": [],
            "fun_decls": [
                { "item_meta": { "is_local": true, "name": [{ "Ident": ["bp", 0] }, { "Ident": ["leaf", 0] }] },
                  "body": { "Structured": { "locals": { "arg_count": 0, "locals": [] }, "body": { "statements": [{ "kind": "Return" }] } } } },
                { "item_meta": { "is_local": true, "name": [{ "Ident": ["bp", 0] }, { "Ident": ["branchy", 0] }] },
                  "body": { "Structured": { "locals": { "arg_count": 1, "locals": [] }, "body": { "statements": [
                    { "id": 1, "kind": { "Switch": {
                        "data": { "branches": [[{ "Value": [1, [{ "Bool": true }]] }, 0], [{ "Value": [2, [{ "Bool": false }]] }, 1]], "fallback": null },
                        "branches": [
                            { "statements": [
                                { "id": 2, "kind": { "Assert": { "cond": true } } },
                                { "id": 3, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 0 } } }, "args": [] }, "dest": { "kind": { "Local": 0 } } } } }
                            ]},
                            { "statements": [
                                { "id": 4, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 0 } } }, "args": [] }, "dest": { "kind": { "Local": 0 } } } } }
                            ]}
                        ]
                    }}},
                    { "id": 5, "kind": { "Call": { "call": { "func": { "Regular": { "kind": { "Fun": 0 } } }, "args": [] }, "dest": { "kind": { "Local": 0 } } } } },
                    { "kind": "Return" }
                  ]}}}
                }
            ]
        }}"#,
    )
    .unwrap();
    let bp_walk = llbc_walk::walk_llbc_value(&branch_panic_llbc, "bp", "", &[]).unwrap();
    let bp_fn = &bp_walk.functions["bp::branchy"];
    assert!(bp_fn.has_panic_path);
    assert_eq!(bp_fn.callsites.len(), 3);
    let true_call = bp_fn
        .callsites
        .iter()
        .find(|c| c.branch_path_signature == "bool:true")
        .unwrap();
    let false_call = bp_fn
        .callsites
        .iter()
        .find(|c| c.branch_path_signature == "bool:false")
        .unwrap();
    let join_call = bp_fn
        .callsites
        .iter()
        .find(|c| c.branch_path_signature == "root")
        .unwrap();
    assert!(true_call.can_panic);
    assert!(!false_call.can_panic);
    assert!(join_call.can_panic);
    let expr_spec = vec![CallsiteObligationSpec {
        obligation_id: "caller_callee_0".to_string(),
        entry: "misc::caller".to_string(),
        caller: "misc::caller".to_string(),
        callee: "misc::callee".to_string(),
        branch_path_signature: "root".to_string(),
        ordinal_in_branch: 0,
        theorem: "t".to_string(),
        callee_theorem: None,
        pre_predicate: Some("checked".to_string()),
        post_predicate: None,
        result_spec: None,
        forbid_panic_as_reject: true,
        arg_roles: vec![ArgRoleSpec {
            position: 0,
            role: "expr_from_p0".to_string(),
            expected_origin: ExpectedArgOrigin::ExprFromParam { index: 0 },
        }],
    }];
    let misc_eval = evaluate_callsite_obligations(&CallsiteEvalInput {
        inventory: &misc_inv,
        specs: &expr_spec,
        proved_theorems: &BTreeSet::from(["t".to_string()]),
        runtime_profile: RuntimeProfile::AeneasCore,
    });
    assert!(misc_eval.passed, "violations: {:?}", misc_eval.violations);
}
