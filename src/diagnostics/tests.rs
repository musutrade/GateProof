#![cfg(test)]

use super::*;
use tempfile::tempdir;

#[test]
fn ansi_colored_aeneas_float_error_preserves_span_and_category() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::write(
            dir.path().join("src/lib.rs"),
            "pub fn valid_quote(bid: f64, ask: f64) -> bool {\n    bid > 0. && ask > 0. && bid <= ask\n}\n",
        )
        .unwrap();
    let out = CommandOutput {
        exit_code: 1,
        stdout: String::new(),
        stderr: concat!(
            "aeneas > [\x1b[91mError\x1b[39m] Improperly typed constant value\n",
            "aeneas > Source: 'src/lib.rs', lines 2:4-2:12\n",
            "aeneas > Name pattern: 'corpus_float_control::valid_quote'\n",
        )
        .to_string(),
        timed_out: false,
    };
    let diags = classify_extract_diagnostics(&out, Some(dir.path()));
    assert_eq!(diags.len(), 1);
    assert_eq!(diags[0].stage, DiagnosticStage::Extract);
    assert_eq!(diags[0].category, RootCauseCategory::UnsupportedFloatExpr);
    let span = diags[0].span.as_ref().unwrap();
    assert_eq!(span.file, "src/lib.rs");
    assert_eq!(span.line, Some(2));
    assert_eq!(span.col, Some(4));
    assert_eq!(span.end_line, Some(2));
    assert_eq!(span.end_col, Some(12));
    assert_eq!(
        diags[0].symbol.as_deref(),
        Some("corpus_float_control::valid_quote")
    );
}

#[test]
fn mixed_float_and_int_file_classifies_only_float_span() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::write(
            dir.path().join("src/lib.rs"),
            "pub fn valid_quote(bid: f64) -> bool {\n    bid > 0.\n}\n\npub fn int_step(x: u32) -> u32 {\n    x + 1\n}\n",
        )
        .unwrap();

    let float_out = CommandOutput {
            exit_code: 1,
            stdout: String::new(),
            stderr: "aeneas > [Error] Improperly typed constant value\naeneas > Source: 'src/lib.rs', lines 2:4-2:12\n".into(),
            timed_out: false,
        };
    let float_diags = classify_extract_diagnostics(&float_out, Some(dir.path()));
    assert_eq!(
        float_diags[0].category,
        RootCauseCategory::UnsupportedFloatExpr
    );

    let int_out = CommandOutput {
            exit_code: 1,
            stdout: String::new(),
            stderr: "aeneas > [Error] Improperly typed constant value\naeneas > Source: 'src/lib.rs', lines 6:4-6:9\n".into(),
            timed_out: false,
        };
    let int_diags = classify_extract_diagnostics(&int_out, Some(dir.path()));
    assert_eq!(int_diags[0].category, RootCauseCategory::AeneasExtractError);
}

#[test]
fn lean_diagnostics_keep_pre_kernel_mismatch_and_print_axioms_sorry_in_lean_stage() {
    let output = concat!(
        "Solution.lean:5:2: error: tactic 'rfl' failed\n",
        "info: Solution.lean:8:0: 't_ok' depends on axioms: [sorryAx]\n",
        "error: statement do not match for `t_ok`\n",
        "error: Axiom 'badAx' is not permitted; it is used by 't_ok'\n",
    );
    let diags = classify_lean_diagnostics(output, Some(1), DiagnosticStage::Lean);
    assert!(diags.iter().all(|d| d.stage == DiagnosticStage::Lean));
    assert!(diags
        .iter()
        .any(|d| d.category == RootCauseCategory::LeanElaborationError
            && d.symbol.as_deref() == Some("sorryAx")));
    assert!(!diags
        .iter()
        .any(|d| d.category == RootCauseCategory::ForbiddenAxiom
            && d.symbol.as_deref() == Some("sorryAx")));
    assert!(diags
        .iter()
        .any(|d| d.category == RootCauseCategory::StatementMismatch));
    assert!(diags
        .iter()
        .any(|d| d.category == RootCauseCategory::ForbiddenAxiom && d.message.contains("badAx")));
}

#[test]
fn static_guard_rejects_sorry_and_admit_in_model_and_solution() {
    let sorry_src = "theorem t : True := by sorry\n";
    let admit_src = "theorem t : True := by admit\n";
    let d_sorry =
        detect_forbidden_lean_constructs("Solution.lean", sorry_src, DiagnosticStage::Lean);
    let d_admit =
        detect_forbidden_lean_constructs("Model.lean", admit_src, DiagnosticStage::Assemble);
    assert_eq!(d_sorry.len(), 1);
    assert_eq!(d_sorry[0].symbol.as_deref(), Some("sorry"));
    assert_eq!(d_admit.len(), 1);
    assert_eq!(d_admit[0].symbol.as_deref(), Some("admit"));

    // Multi-line & attribute-prefixed axiom/opaque detected
    let multiline_ax = "@[extern \"c_fn\"]\nprivate axiom\n  ext_val : Nat\n";
    let d_ax =
        detect_forbidden_lean_constructs("Model.lean", multiline_ax, DiagnosticStage::Assemble);
    assert!(d_ax.iter().any(|d| d.symbol.as_deref() == Some("axiom")));

    let inline_op = "@[reducible] opaque hidden_op : Nat\n";
    let d_op = detect_forbidden_lean_constructs("Solution.lean", inline_op, DiagnosticStage::Lean);
    assert!(d_op.iter().any(|d| d.symbol.as_deref() == Some("opaque")));
}

#[test]
fn external_template_audit_scans_recursively_handles_multiline_and_propagates_read_errors() {
    let dir = tempdir().unwrap();
    let ext = dir.path().join("Pkg/Extraction");
    let nested = ext.join("nested");
    let assump = dir.path().join("Pkg/Assumptions");
    fs::create_dir_all(&nested).unwrap();
    fs::create_dir_all(&assump).unwrap();

    fs::write(
        ext.join("FunsExternal_Template.lean"),
        "@[extern \"ext\"]\naxiom\n  wrapped_ext : Nat\n",
    )
    .unwrap();
    fs::write(
        nested.join("Sub_Template.lean"),
        "private opaque\n  nested_op : Nat\n",
    )
    .unwrap();
    fs::write(
        assump.join("CustomOther.lean"),
        "def stub : Nat := by sorry\n",
    )
    .unwrap();

    let diags = detect_external_template_axioms(&ext).unwrap();
    let syms: Vec<Option<&str>> = diags.iter().map(|d| d.symbol.as_deref()).collect();
    assert!(syms.contains(&Some("wrapped_ext")), "got {syms:?}");
    assert!(syms.contains(&Some("nested_op")), "got {syms:?}");
    assert!(syms.contains(&Some("sorry")), "got {syms:?}");

    // Non-existent directory must fail closed (Err), never silently return empty Vec
    assert!(detect_external_template_axioms(&dir.path().join("Missing")).is_err());

    // Block comment inside `axiom/-注释-/ext : Nat` must NOT glue into `axiomext`
    let dir_cmt = tempdir().unwrap();
    let ext_cmt = dir_cmt.path().join("Pkg/Extraction");
    fs::create_dir_all(&ext_cmt).unwrap();
    fs::write(
        ext_cmt.join("FunsExternal_Template.lean"),
        "axiom/-注释-/ext : Nat\n",
    )
    .unwrap();
    let cmt_diags = detect_external_template_axioms(&ext_cmt).unwrap();
    assert_eq!(cmt_diags.len(), 1);
    assert_eq!(cmt_diags[0].symbol.as_deref(), Some("ext"));

    // Metadata EACCES specifically on sibling `Assumptions` path (while `Extraction` succeeds)
    // must propagate as Err with the exact `Assumptions` metadata error (never swallowed by `exists()`)
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let dir_perm = tempdir().unwrap();
        let pkg_dir = dir_perm.path().join("Pkg");
        let ext_p = pkg_dir.join("Extraction");
        let locked_dir = dir_perm.path().join("Locked");
        fs::create_dir_all(&ext_p).unwrap();
        fs::create_dir_all(locked_dir.join("target")).unwrap();
        fs::write(ext_p.join("Funs.lean"), "def ok_fn := 1\n").unwrap();
        std::os::unix::fs::symlink(locked_dir.join("target"), pkg_dir.join("Assumptions")).unwrap();
        fs::set_permissions(&locked_dir, fs::Permissions::from_mode(0o000)).unwrap();
        let res = detect_external_template_axioms(&ext_p);
        let _ = fs::set_permissions(&locked_dir, fs::Permissions::from_mode(0o755));
        let err_msg = res
            .expect_err(
                "permission error accessing Assumptions metadata must propagate Fail-Closed",
            )
            .to_string();
        assert!(
            err_msg.contains("failed to access metadata for") && err_msg.contains("Assumptions"),
            "expected Assumptions metadata error, got: {err_msg}"
        );
    }
}

#[test]
fn user_compat_alias_injection_guard_blocks_all_forged_aliases_but_allows_proof_refs() {
    let legitimate_proof = r#"
open clamp_method_i64
theorem i64_exact (x lo hi : Std.I64) : clamp_method_i64.clamp_fn x lo hi = ok x := by
  simp [clamp_method_i64.clamp_fn, core.cmp.Ord.clamp, core.cmp.clamp]
"#;
    assert!(
        detect_user_compat_alias_injection(
            "Solution.lean",
            legitimate_proof,
            DiagnosticStage::Lean
        )
        .is_empty(),
        "legitimate proof referencing core.cmp.Ord.clamp in simp must be allowed"
    );

    let attacks = [
            "abbrev CoreModels.core.cmp.Ord.clamp := CoreModels.core.cmp.clamp\n",
            "def core.cmp.Ord.clamp := CoreModels.core.cmp.clamp\n",
            "namespace CoreModels.core.cmp\nsection S\nend S\nabbrev Ord.clamp := CoreModels.core.cmp.clamp\nend CoreModels.core.cmp\n",
            "inductive GateProbesCompat.NativeClamp.ClampScope : Prop where\n",
            "instance : GateProbesCompat.NativeClamp.ClampScope CoreModels.core.I32.Insts.CoreCmpOrd := sorry\n",
            "attribute [instance] GateProbesCompat.NativeClamp.ClampScope.i64\n",
            "abbrev\n  CoreModels.core.cmp.Ord.clamp := CoreModels.core.cmp.clamp\n",
            "open CoreModels in abbrev core.cmp.Ord.clamp := CoreModels.core.cmp.clamp\n",
            "namespace CoreModels.core.cmp.Ord; def clamp := CoreModels.core.cmp.clamp\n",
            "abbrev CoreModels.core.cmp.Ord.«clamp» := CoreModels.core.cmp.clamp\n",
            "inductive «GateProbesCompat».NativeClamp.«ClampScope» : Prop where\n",
            "instance myInst\n  : GateProbesCompat.NativeClamp.ClampScope CoreModels.core.I32.Insts.CoreCmpOrd := sorry\n",
            "attribute [instance]\n  GateProbesCompat.NativeClamp.ClampScope.i64\n",
            "attribute [reducible]\n  CoreModels.core.cmp.Ord.clamp\n",
            "macro \"m\" : term =>\n  `(CoreModels.core.cmp.Ord.«clamp»)\n",
            "notation \"c\" =>\n  core.cmp.Ord.clamp\n",
            "elab \"e\" : command => do\n  open Lean in\n  let _ := `CoreModels.core.cmp.Ord.clamp\n",
            // Multi-line `namespace` (Lean 4 `checkColGt`) + cross-file short-name decl
            "namespace\n  CoreModels.core.cmp.Ord\n\nabbrev clamp := CoreModels.core.cmp.clamp\nend CoreModels.core.cmp.Ord\n",
            // `with_weak_namespace` single-line, two-line, three-line, and nested forms
            "with_weak_namespace CoreModels.core.cmp.Ord abbrev clamp := CoreModels.core.cmp.clamp\n",
            "with_weak_namespace CoreModels.core.cmp.Ord\n  abbrev clamp := CoreModels.core.cmp.clamp\n",
            "with_weak_namespace\n  CoreModels.core.cmp.Ord\n  abbrev clamp := CoreModels.core.cmp.clamp\n",
            "with_weak_namespace CoreModels.core.cmp\n  with_weak_namespace Ord\n    abbrev clamp := CoreModels.core.cmp.clamp\n",
            // Precedence-suffixed notation / infixl / prefix / postfix multi-line commands
            "notation:max \"c\" =>\n  core.cmp.Ord.clamp\n",
            "infixl:65 \" ∘ \" =>\n  core.cmp.Ord.clamp\n",
            "local prefix:100 \"~\" =>\n  CoreModels.core.cmp.Ord.clamp\n",
            // Attribute argument referencing `GateProbesCompat` (including guillemet escape)
            "@[inherit_doc GateProbesCompat.NativeClamp.ClampScope]\ndef benign_doc_holder : Nat := 0\n",
            "@[inherit_doc «GateProbesCompat».NativeClamp.ClampScope]\ndef benign_doc_holder2 : Nat := 0\n",
            // `with_weak_namespace` + standalone/multi-line `declModifiers` + `@[...]`
            "with_weak_namespace CoreModels.core.cmp.Ord\n  noncomputable\n  abbrev clamp := CoreModels.core.cmp.clamp\n",
            "with_weak_namespace CoreModels.core.cmp.Ord\n  @[inline]\n  private\n  noncomputable\n  nonrec\n  abbrev\n    clamp := CoreModels.core.cmp.clamp\n",
            "with_weak_namespace CoreModels.core.cmp.Ord\n  mutual\n    def clamp := CoreModels.core.cmp.clamp\n  end\n",
            // Lean `declId` universe parameter suffixes `.{u}` / `.{u, v}`
            "abbrev CoreModels.core.cmp.Ord.clamp.{u} := CoreModels.core.cmp.clamp\n",
            "abbrev CoreModels.core.cmp.Ord.clamp.{u, v} := CoreModels.core.cmp.clamp\n",
            "namespace CoreModels.core.cmp.Ord\nabbrev clamp.{u} := CoreModels.core.cmp.clamp\nend CoreModels.core.cmp.Ord\n",
            "with_weak_namespace CoreModels.core.cmp.Ord\n  noncomputable\n  abbrev clamp.{u} := CoreModels.core.cmp.clamp\n",
        ];
    for attack in attacks {
        let diags =
            detect_user_compat_alias_injection("Solution.lean", attack, DiagnosticStage::Lean);
        assert!(
            !diags.is_empty(),
            "expected user compat alias injection to be rejected for:\n{attack}"
        );
        assert_eq!(diags[0].category, RootCauseCategory::ForbiddenConstruct);
    }

    // `with_weak_namespace` (including multi-line modifiers) only applies to its single
    // command; a subsequent top-level benign `clamp` outside `Ord` namespace + proof
    // referencing `core.cmp.Ord.clamp` remain allowed.
    let scoped_benign = r#"
with_weak_namespace CoreModels.core.cmp.Ord
  private
  noncomputable
  theorem benign_ord_helper.{u} : True := trivial

def clamp (x : Nat) : Nat := x

theorem ok_proof (x lo hi : Std.I64) : x = x := by
  simp [core.cmp.Ord.clamp]
"#;
    assert!(
        detect_user_compat_alias_injection("Solution.lean", scoped_benign, DiagnosticStage::Lean)
            .is_empty(),
        "single-command with_weak_namespace must not leak into subsequent unrelated commands"
    );
}

#[test]
fn classify_extract_diagnostics_covers_fallback_timeout_and_multiline_float_suffix() {
    let ok = CommandOutput {
        exit_code: 0,
        stdout: String::new(),
        stderr: String::new(),
        timed_out: false,
    };
    assert!(classify_extract_diagnostics(&ok, None).is_empty());

    let timed_out = CommandOutput {
        exit_code: -1,
        stdout: String::new(),
        stderr: String::new(),
        timed_out: true,
    };
    let td = classify_extract_diagnostics(&timed_out, None);
    assert_eq!(td[0].category, RootCauseCategory::ExtractTimeout);

    let aeneas_fb = CommandOutput {
        exit_code: 1,
        stdout: "aeneas exited with status 1\nerror: failed translation\n".into(),
        stderr: String::new(),
        timed_out: false,
    };
    let af = classify_extract_diagnostics(&aeneas_fb, None);
    assert_eq!(af[0].category, RootCauseCategory::AeneasExtractError);
    assert_eq!(af[0].message, "error: failed translation");

    let charon_fb = CommandOutput {
        exit_code: 1,
        stdout: String::new(),
        stderr: "error[E0308]: mismatched types\n".into(),
        timed_out: false,
    };
    let cf = classify_extract_diagnostics(&charon_fb, None);
    assert_eq!(cf[0].category, RootCauseCategory::CharonExtractError);

    let generic_fb = CommandOutput {
        exit_code: 2,
        stdout: "something failed".into(),
        stderr: String::new(),
        timed_out: false,
    };
    let gf = classify_extract_diagnostics(&generic_fb, None);
    assert_eq!(gf[0].category, RootCauseCategory::AeneasExtractError);
    assert_eq!(gf[0].message, "cargo-hax extraction failed");

    // Multiline span with f32/f64 float suffix literal triggers UnsupportedFloatExpr.
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        "pub fn f() -> f64 {\n    let x = 1_f64;\n    x + 0f32 as f64\n}\n",
    )
    .unwrap();
    let out = CommandOutput {
        exit_code: 1,
        stdout: "[Error] Improperly typed constant value\nSource: 'src/lib.rs', lines 1:18-3:19\n"
            .into(),
        stderr: String::new(),
        timed_out: false,
    };
    let fd = classify_extract_diagnostics(&out, Some(dir.path()));
    assert_eq!(fd.len(), 1);
    assert_eq!(fd[0].category, RootCauseCategory::UnsupportedFloatExpr);
}

#[test]
fn extract_quoted_after_and_lean_keyword_and_multiline_external_axiom() {
    assert_eq!(
        extract_quoted_after("unknown identifier 'foo'", "unknown identifier "),
        Some("foo".to_string())
    );
    assert_eq!(
        extract_quoted_after("unknown identifier `bar`", "unknown identifier "),
        Some("bar".to_string())
    );
    assert_eq!(
        extract_quoted_after("unknown identifier \"baz\"", "unknown identifier "),
        Some("baz".to_string())
    );
    assert_eq!(
        extract_quoted_after("unknown identifier bare", "unknown identifier "),
        None
    );
    assert_eq!(
        extract_quoted_after("unknown identifier 'unclosed", "unknown identifier "),
        None
    );
    assert_eq!(
        extract_quoted_after("unknown identifier ''", "unknown identifier "),
        None
    );

    let lean_out = "\
Challenge.lean:1:0: error: statement do not match\n\
Challenge.lean:2:0: error: Axiom 'bad' is not permitted\n\
info: 't' depends on axioms: [sorryAx]\n\
Challenge.lean:3:0: error: uses sorryAx\n\
error: top-level failure\n";
    let diags = classify_lean_diagnostics(lean_out, Some(1), DiagnosticStage::Lean);
    assert_eq!(diags.len(), 5);
    assert_eq!(diags[0].category, RootCauseCategory::StatementMismatch);
    assert_eq!(diags[1].category, RootCauseCategory::ForbiddenAxiom);
    assert_eq!(diags[2].category, RootCauseCategory::LeanElaborationError);
    assert_eq!(diags[3].category, RootCauseCategory::ForbiddenAxiom);
    assert_eq!(diags[4].category, RootCauseCategory::LeanElaborationError);

    // Multi-line external axiom + dangling axiom at EOF
    let mut ext_diags = Vec::new();
    collect_external_decl_diags(
        "Ext.lean",
        "axiom\n  ext_sym : Nat\n\nopaque\n",
        &mut ext_diags,
    );
    assert_eq!(ext_diags.len(), 2);
    assert_eq!(ext_diags[0].symbol.as_deref(), Some("ext_sym"));
    assert_eq!(ext_diags[1].symbol.as_deref(), Some("opaque"));
}
