#![cfg(test)]

use super::*;
use tempfile::tempdir;

fn write_sample_contract(root: &Path, mode: &str, extra_toml: &str) -> PathBuf {
    fs::create_dir_all(root.join("proofs")).unwrap();
    fs::write(root.join("proofs/Prelude.lean"), "import Std\n").unwrap();
    fs::write(
        root.join("proofs/Helpers.lean"),
        "def myHelper (x : Nat) : Nat := x\n",
    )
    .unwrap();
    fs::write(
        root.join("proofs/Spec.lean"),
        "theorem t_ok (x : Nat) : myHelper x = x := rfl\n",
    )
    .unwrap();
    let path = root.join("proofs/formal-contract.toml");
    let content = format!(
        r#"version = 1
mode = "{mode}"

[crate]
manifest = "Cargo.toml"

[lean]
prelude = "proofs/Prelude.lean"
helpers = ["proofs/Helpers.lean"]
specs = ["proofs/Spec.lean"]

[axioms]
allowed = ["propext", "Quot.sound"]

[[theorems]]
name = "t_ok"
statement = "theorem t_ok (x : Nat) : myHelper x = x"

[[obligations]]
function = "demo::id"
theorems = ["t_ok"]
{extra_toml}
"#
    );
    fs::write(&path, content).unwrap();
    path
}

#[test]
fn rejects_starter_identity_and_sorry_in_contract_statement() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("proofs")).unwrap();
    fs::write(dir.path().join("proofs/Spec.lean"), "").unwrap();
    let p = dir.path().join("proofs/formal-contract.toml");
    fs::write(
        &p,
        r#"version = 1
mode = "strict"
[lean]
specs = ["proofs/Spec.lean"]
[[theorems]]
name = "starter_identity"
statement = "theorem starter_identity (x : UInt32) : x = x"
"#,
    )
    .unwrap();
    assert!(load_formal_contract(&p)
        .unwrap_err()
        .to_string()
        .contains("starter_identity"));

    assert!(validate_sorry_free_statement("t", "theorem t : True := by sorry").is_err());
}

#[test]
fn baseline_blocks_mode_downgrade_helper_edit_and_new_waiver() {
    let base_dir = tempdir().unwrap();
    let cand_dir = tempdir().unwrap();
    let base_path = write_sample_contract(base_dir.path(), "critical", "");
    let cand_path = write_sample_contract(
        cand_dir.path(),
        "strict",
        r#"
[[waivers]]
function = "demo::extra"
owner = "alice"
approved_by = "bob"
reason = "self added in PR"
expires_at = "2099-01-01T00:00:00Z"
"#,
    );
    fs::write(
        cand_dir.path().join("proofs/Helpers.lean"),
        "def myHelper (_x : Nat) : Nat := 0\n",
    )
    .unwrap();

    let base = load_formal_contract(&base_path).unwrap();
    let cand = load_formal_contract(&cand_path).unwrap();
    let audit = verify_against_baseline(&base, cand.mode, Some(&cand));
    assert!(!audit.passed);
    let joined = audit.violations.join("\n");
    assert!(joined.contains("mode downgraded"));
    assert!(joined.contains("helper"));
    assert!(joined.contains("new waiver"));
}

#[test]
fn rfc3339_parser_handles_utc_and_offsets() {
    let z = parse_rfc3339_unix_secs("2026-12-27T10:00:00Z").unwrap();
    let plus = parse_rfc3339_unix_secs("2026-12-27T18:00:00+08:00").unwrap();
    assert_eq!(z, plus);
    assert!(parse_rfc3339_unix_secs("not-a-date").is_err());
}

#[test]
fn rejects_opaque_in_statement_and_blocks_runtime_downgrade_or_pin_tampering() {
    assert!(validate_sorry_free_statement("t", "opaque foo : Nat").is_err());

    let base_dir = tempdir().unwrap();
    let cand_dir = tempdir().unwrap();
    let base_path = write_sample_contract(
        base_dir.path(),
        "critical",
        r#"
[runtime]
profile = "aeneas_core"
manifest_sha256 = "aaaa"
bundle_sha256 = "bbbb"
lean_version = "4.36.0"
aeneas_version = "build-cfd79c8"
hax_lean_version = "v0.3.46"
required_modules = ["Aeneas", "CoreModels"]
required_symbols = ["core.option.Option"]
"#,
    );
    let cand_path = write_sample_contract(
        cand_dir.path(),
        "critical",
        r#"
[runtime]
profile = "minimal_prelude"
manifest_sha256 = "tampered"
bundle_sha256 = "tampered"
lean_version = "4.0.0"
required_modules = ["Std"]
required_symbols = []
"#,
    );

    let base = load_formal_contract(&base_path).unwrap();
    let cand = load_formal_contract(&cand_path).unwrap();
    let audit =
        verify_against_baseline_with_profile(&base, cand.mode, cand.runtime.profile, Some(&cand));
    assert!(!audit.passed);
    let joined = audit.violations.join("\n");
    assert!(joined.contains("runtime profile downgraded"));
    assert!(joined.contains("manifest_sha256"));
    assert!(joined.contains("bundle_sha256"));
    assert!(joined.contains("lean_version"));
    assert!(joined.contains("aeneas_version"));
    assert!(joined.contains("hax_lean_version"));
    assert!(joined.contains("required_modules"));
    assert!(joined.contains("required_symbols"));
}

#[test]
fn rejects_conflicting_lean_and_runtime_profiles_and_unreviewed_opaque_helper() {
    let dir = tempdir().unwrap();
    let path = write_sample_contract(
        dir.path(),
        "strict",
        r#"
[runtime]
profile = "aeneas_core"
"#,
    );
    let raw = fs::read_to_string(&path).unwrap().replace(
        "[lean]\n",
        "[lean]\nruntime_profile = \"minimal_prelude\"\n",
    );
    fs::write(&path, raw).unwrap();
    assert!(load_formal_contract(&path)
        .unwrap_err()
        .to_string()
        .contains("conflicting runtime profiles"));

    let base_dir = tempdir().unwrap();
    let cand_dir = tempdir().unwrap();
    let base_p = write_sample_contract(base_dir.path(), "strict", "");
    let cand_p = write_sample_contract(cand_dir.path(), "strict", "");
    fs::write(
        cand_dir.path().join("proofs/Extra.lean"),
        "opaque backdoor : Nat\n",
    )
    .unwrap();
    let cand_raw = fs::read_to_string(&cand_p).unwrap().replace(
        "helpers = [\"proofs/Helpers.lean\"]",
        "helpers = [\"proofs/Helpers.lean\", \"proofs/Extra.lean\"]",
    );
    fs::write(&cand_p, cand_raw).unwrap();
    let base = load_formal_contract(&base_p).unwrap();
    let cand = load_formal_contract(&cand_p).unwrap();
    let audit = verify_against_baseline(&base, cand.mode, Some(&cand));
    assert!(!audit.passed);
    assert!(audit.violations.iter().any(|v| v.contains("opaque")));
}

#[test]
fn baseline_blocks_coverage_scope_narrowing() {
    let base_dir = tempdir().unwrap();
    let base_p = write_sample_contract(
        base_dir.path(),
        "critical",
        "[coverage]\nenabled = true\nvisibility = \"all\"\n",
    );
    let base = load_formal_contract(&base_p).unwrap();

    let cases = [
        (
            "[coverage]\nenabled = false\nvisibility = \"all\"\n",
            "coverage disabled",
        ),
        (
            "[coverage]\nenabled = true\nvisibility = \"public\"\n",
            "visibility narrowed",
        ),
        (
            "[coverage]\nenabled = true\nvisibility = \"all\"\nexclude_paths = [\"src/skip.rs\"]\n",
            "exclude_paths",
        ),
        (
            "[coverage]\nenabled = true\nvisibility = \"all\"\ninclude_paths = [\"src/only.rs\"]\n",
            "include_paths",
        ),
    ];
    for (cov_toml, expected_substr) in cases {
        let cand_dir = tempdir().unwrap();
        let cand_p = write_sample_contract(cand_dir.path(), "critical", cov_toml);
        let cand = load_formal_contract(&cand_p).unwrap();
        let audit = verify_against_baseline(&base, cand.mode, Some(&cand));
        assert!(
            !audit.passed,
            "expected narrowing `{cov_toml}` to be rejected"
        );
        assert!(
            audit.violations.iter().any(|v| v.contains(expected_substr)),
            "violations for `{cov_toml}` were {:?}",
            audit.violations
        );
    }
}

#[test]
fn baseline_blocks_native_clamp_adapter_toggle_and_sha_tampering() {
    let adapter_sha = crate::runtime::NATIVE_CLAMP_ADAPTER_SHA256;
    let manifest_sha = crate::runtime::TRUSTED_NATIVE_CLAMP_RUNTIME_MANIFEST_SHA256;
    let bundle_sha = crate::runtime::TRUSTED_NATIVE_CLAMP_RUNTIME_BUNDLE_SHA256;

    let base_on_dir = tempdir().unwrap();
    let base_on_p = write_sample_contract(
        base_on_dir.path(),
        "critical",
        &format!(
            r#"
[runtime]
profile = "aeneas_core"
manifest_sha256 = "{manifest_sha}"
bundle_sha256 = "{bundle_sha}"
native_clamp_adapter = true
native_clamp_adapter_sha256 = "{adapter_sha}"
"#
        ),
    );
    let base_on = load_formal_contract(&base_on_p).unwrap();

    // Candidate silently disables adapter -> rejected
    let cand_off_dir = tempdir().unwrap();
    let cand_off_p = write_sample_contract(
        cand_off_dir.path(),
        "critical",
        &format!(
            r#"
[runtime]
profile = "aeneas_core"
manifest_sha256 = "{manifest_sha}"
bundle_sha256 = "{bundle_sha}"
"#
        ),
    );
    let cand_off = load_formal_contract(&cand_off_p).unwrap();
    let audit_off = verify_against_baseline(&base_on, cand_off.mode, Some(&cand_off));
    assert!(!audit_off.passed);
    assert!(audit_off
        .violations
        .iter()
        .any(|v| v.contains("native_clamp_adapter") && v.contains("disabled")));

    // Candidate tampers adapter SHA -> rejected
    let cand_bad_sha_dir = tempdir().unwrap();
    let cand_bad_sha_p = write_sample_contract(
        cand_bad_sha_dir.path(),
        "critical",
        &format!(
            r#"
[runtime]
profile = "aeneas_core"
manifest_sha256 = "{manifest_sha}"
bundle_sha256 = "{bundle_sha}"
native_clamp_adapter = true
native_clamp_adapter_sha256 = "{}"
"#,
            "f".repeat(64)
        ),
    );
    let cand_bad_sha = load_formal_contract(&cand_bad_sha_p).unwrap();
    let audit_bad = verify_against_baseline(&base_on, cand_bad_sha.mode, Some(&cand_bad_sha));
    assert!(!audit_bad.passed);
    assert!(audit_bad
        .violations
        .iter()
        .any(|v| v.contains("native_clamp_adapter_sha256")));

    // Baseline has adapter OFF, candidate turns adapter ON without baseline approval -> rejected
    let audit_unapproved = verify_against_baseline(&cand_off, base_on.mode, Some(&base_on));
    assert!(!audit_unapproved.passed);
    assert!(audit_unapproved
        .violations
        .iter()
        .any(|v| v.contains("native_clamp_adapter") && v.contains("without approval")));
}

#[test]
fn baseline_blocks_features_no_default_features_cfg_and_require_lockfile_tampering() {
    let base_dir = tempdir().unwrap();
    let base_p = write_sample_contract(base_dir.path(), "critical", "");
    let base_raw = fs::read_to_string(&base_p).unwrap().replace(
            "manifest = \"Cargo.toml\"",
            "manifest = \"Cargo.toml\"\nfeatures = [\"enable_bonus\"]\nno_default_features = true\ncfg = [\"my_mode\"]\nrequire_lockfile = true",
        );
    fs::write(&base_p, base_raw).unwrap();
    let base = load_formal_contract(&base_p).unwrap();

    // Identical candidate + effective flags passes
    let eff_ok = EffectiveBuildFlags {
        features: &base.features,
        no_default_features: base.no_default_features,
        cfg: &base.cfg,
        require_lockfile: base.require_lockfile,
    };
    let ok_audit = verify_against_baseline_with_build(
        &base,
        base.mode,
        base.runtime.profile,
        &eff_ok,
        Some(&base),
    );
    assert!(
        ok_audit.passed,
        "expected pass, got {:?}",
        ok_audit.violations
    );

    // Tamper features via contract
    let cand_dir = tempdir().unwrap();
    let cand_p = write_sample_contract(cand_dir.path(), "critical", "");
    let cand_raw = fs::read_to_string(&cand_p).unwrap().replace(
            "manifest = \"Cargo.toml\"",
            "manifest = \"Cargo.toml\"\nfeatures = []\nno_default_features = false\ncfg = []\nrequire_lockfile = false",
        );
    fs::write(&cand_p, cand_raw).unwrap();
    let cand = load_formal_contract(&cand_p).unwrap();
    let audit = verify_against_baseline(&base, cand.mode, Some(&cand));
    assert!(!audit.passed);
    let joined = audit.violations.join("\n");
    assert!(joined.contains("`features`"), "violations: {joined}");
    assert!(
        joined.contains("`no_default_features`"),
        "violations: {joined}"
    );
    assert!(joined.contains("`cfg`"), "violations: {joined}");
    assert!(
        joined.contains("`require_lockfile`"),
        "violations: {joined}"
    );

    // Tamper via CLI override even when candidate contract matches baseline
    let eff_cli_tamper = EffectiveBuildFlags {
        features: &["other_feat".to_string()],
        no_default_features: false,
        cfg: &["wrong_cfg".to_string()],
        require_lockfile: false,
    };
    let cli_audit = verify_against_baseline_with_build(
        &base,
        base.mode,
        base.runtime.profile,
        &eff_cli_tamper,
        Some(&base),
    );
    assert!(!cli_audit.passed);
    assert!(cli_audit
        .violations
        .iter()
        .any(|v| v.contains("`features`")));
    assert!(cli_audit
        .violations
        .iter()
        .any(|v| v.contains("`no_default_features`")));
    assert!(cli_audit.violations.iter().any(|v| v.contains("`cfg`")));
}

#[test]
fn validate_waiver_runtime_and_rfc3339_edge_cases() {
    let valid_waiver = FunctionWaiver {
        function: "demo::f".into(),
        owner: "alice".into(),
        approved_by: "bob".into(),
        reason: "planned proof".into(),
        expires_at: "2030-06-15T12:00:00+02:00".into(),
    };
    assert!(validate_waiver_runtime(&valid_waiver, 1_700_000_000).is_none());

    let missing_fields = FunctionWaiver {
        owner: "  ".into(),
        ..valid_waiver.clone()
    };
    assert!(validate_waiver_runtime(&missing_fields, 0)
        .unwrap()
        .contains("missing required"));

    let self_approved = FunctionWaiver {
        approved_by: "alice".into(),
        ..valid_waiver.clone()
    };
    assert!(validate_waiver_runtime(&self_approved, 0)
        .unwrap()
        .contains("self-approved"));

    let bad_ts = FunctionWaiver {
        expires_at: "not-a-timestamp".into(),
        ..valid_waiver.clone()
    };
    assert!(validate_waiver_runtime(&bad_ts, 0)
        .unwrap()
        .contains("invalid RFC3339"));

    let expired = FunctionWaiver {
        expires_at: "2020-02-29T00:00:00Z".into(),
        ..valid_waiver
    };
    assert!(validate_waiver_runtime(&expired, 1_700_000_000)
        .unwrap()
        .contains("expired"));

    // Leap year, non-leap year, 30-day month, fractional seconds, timezone offsets & errors.
    assert!(parse_rfc3339_unix_secs("2024-02-29T23:59:59.500z").is_ok());
    assert!(parse_rfc3339_unix_secs("2000-02-29T00:00:00-05:30").is_ok());
    assert!(parse_rfc3339_unix_secs("2023-02-29T00:00:00Z").is_err());
    assert!(parse_rfc3339_unix_secs("1900-02-29T00:00:00Z").is_err());
    assert!(parse_rfc3339_unix_secs("2024-04-30T10:00:00+08:00").is_ok());
    assert!(parse_rfc3339_unix_secs("2024-04-31T10:00:00Z").is_err());
    assert!(parse_rfc3339_unix_secs("2024-01-01 00:00:00Z").is_err());
    assert!(parse_rfc3339_unix_secs("2024-01-01T00:00:00.Z").is_err());
    assert!(parse_rfc3339_unix_secs("2024-01-01T00:00:00*01:00").is_err());
    assert!(parse_rfc3339_unix_secs("2024-01-01T00:00:00+24:00").is_err());
    assert!(parse_rfc3339_unix_secs("2024-01-01T00:00:00+0100").is_err());
    assert_eq!(days_in_month(2024, 13), 0);
}

#[test]
fn load_contract_rejects_bad_version_and_lightweight_mode() {
    let dir = tempdir().unwrap();
    let p = write_sample_contract(dir.path(), "strict", "");
    let raw = fs::read_to_string(&p).unwrap();

    let v2 = dir.path().join("proofs/v2.toml");
    fs::write(&v2, raw.replace("version = 1", "version = 2")).unwrap();
    assert!(load_formal_contract(&v2)
        .unwrap_err()
        .to_string()
        .contains("unsupported formal contract version"));

    let lw = dir.path().join("proofs/lw.toml");
    fs::write(
        &lw,
        raw.replace("mode = \"strict\"", "mode = \"lightweight\""),
    )
    .unwrap();
    assert!(load_formal_contract(&lw)
        .unwrap_err()
        .to_string()
        .contains("must declare mode"));
}

#[test]
fn baseline_detects_deleted_theorem_obligation_scope_and_helper_changes() {
    let base_dir = tempdir().unwrap();
    let base_p = write_sample_contract(
        base_dir.path(),
        "strict",
        "\n[[theorems]]\nname = \"thm_b\"\nstatement = \"theorem thm_b : True\"\n",
    );
    let base = load_formal_contract(&base_p).unwrap();

    // Candidate modifies theorem statement, drops thm_b, drops obligation, modifies helper and extraction scope.
    let mut cand = base.clone();
    cand.theorems.retain(|t| t.name != "thm_b");
    cand.theorems[0].statement = "theorem ready_ok : False".into();
    cand.obligations.clear();
    cand.extract_defs.push("only_one".into());
    cand.helpers[0].content = "-- tampered helper\n".into();

    let audit = verify_against_baseline(&base, cand.mode, Some(&cand));
    assert!(!audit.passed);
    let joined = audit.violations.join("\n");
    assert!(joined.contains("deleted from candidate"), "{joined}");
    assert!(
        joined.contains("statement or open_namespaces modified"),
        "{joined}"
    );
    assert!(joined.contains("obligation for function"), "{joined}");
    assert!(joined.contains("extraction scope"), "{joined}");
    assert!(
        joined.contains("helper `proofs/Helpers.lean` modified"),
        "{joined}"
    );

    // Candidate removes a single theorem mapping from an obligation that remains present.
    let mut base2 = base.clone();
    base2
        .obligations
        .insert("demo::f".into(), vec!["ready_ok".into(), "thm_b".into()]);
    let mut cand2 = base2.clone();
    cand2
        .obligations
        .insert("demo::f".into(), vec!["ready_ok".into()]);
    cand2.helpers.clear();
    let audit2 = verify_against_baseline(&base2, cand2.mode, Some(&cand2));
    let joined2 = audit2.violations.join("\n");
    assert!(
        joined2.contains("theorem mapping `demo::f` -> `thm_b` removed"),
        "{joined2}"
    );
    assert!(joined2.contains("`helpers` removed"), "{joined2}");
}

#[test]
fn load_contract_rejects_mixing_lean_specs_and_spec_modules() {
    let dir = tempdir().unwrap();
    let p = write_sample_contract(
        dir.path(),
        "strict",
        r#"
[[spec_modules]]
name = "Leaf"
file = "proofs/Spec.lean"
functions = ["demo::id"]
theorems = ["t_ok"]
"#,
    );
    let err = load_formal_contract(&p).unwrap_err();
    assert!(
        err.to_string()
            .contains("cannot specify both `[lean].spec`/`[lean].specs` and `[[spec_modules]]`"),
        "unexpected err: {err}"
    );
}
