#![cfg(test)]

use super::*;
use crate::contract::{CoverageConfig, TheoremChallenge};
use std::path::PathBuf;

#[test]
fn renders_ephemeral_challenge_with_sorry_outside_repo() {
    let contract = ResolvedContract {
        contract_path: PathBuf::from("formal-contract.toml"),
        base_dir: PathBuf::from("."),
        contract_sha256: "abc".into(),
        mode: VerificationMode::Strict,
        manifest: PathBuf::from("Cargo.toml"),
        manifest_rel: "Cargo.toml".into(),
        package: None,
        features: Vec::new(),
        no_default_features: false,
        cfg: Vec::new(),
        require_lockfile: false,
        include_namespaces: None,
        charon_args: None,
        aeneas_args: None,
        prelude: None,
        helpers: Vec::new(),
        specs: Vec::new(),
        keep_trait_impls: false,
        extract_defs: Vec::new(),
        hax_timeout_secs: 60,
        lean_timeout_secs: 60,
        runtime: crate::runtime::ResolvedRuntimeConfig::default(),
        allowed_axioms: BTreeSet::new(),
        coverage: CoverageConfig::default(),
        callsite_policy: crate::callsite::CallsitePolicyConfig::default(),
        callsites: Vec::new(),
        spec_modules: Vec::new(),
        theorems: vec![TheoremChallenge {
            name: "t_ok".into(),
            open_namespaces: vec!["demo_crate".into()],
            statement: "theorem t_ok (x : UInt32) : x = x".into(),
        }],
        obligations: BTreeMap::new(),
        waivers: BTreeMap::new(),
    };
    let rendered = render_ephemeral_challenge(&contract, "demo_crate");
    assert!(rendered.contains("import Model"));
    assert!(rendered.contains("import Lean.Elab.Command"));
    assert!(rendered.contains("open demo_crate"));
    assert!(rendered.contains("theorem t_ok (x : UInt32) : x = x := by sorry"));
    assert!(rendered.contains("GATE_TYPE_CONSTS"));

    let parsed = parse_gate_type_constants(
        "info: Challenge.lean:9:0: GATE_TYPE_CONSTS t_ok [UInt32, Eq, demo_crate.id]\n",
    )
    .unwrap();
    assert!(parsed["t_ok"].contains("demo_crate.id"));
}

#[test]
fn isolates_gate_type_consts_to_challenge_and_rejects_duplicate_challenge_keys() {
    let contract = ResolvedContract {
        contract_path: PathBuf::from("formal-contract.toml"),
        base_dir: PathBuf::from("."),
        contract_sha256: "abc".into(),
        mode: VerificationMode::Critical,
        manifest: PathBuf::from("Cargo.toml"),
        manifest_rel: "Cargo.toml".into(),
        package: None,
        features: Vec::new(),
        no_default_features: false,
        cfg: Vec::new(),
        require_lockfile: false,
        include_namespaces: None,
        charon_args: None,
        aeneas_args: None,
        prelude: None,
        helpers: Vec::new(),
        specs: Vec::new(),
        keep_trait_impls: false,
        extract_defs: Vec::new(),
        hax_timeout_secs: 60,
        lean_timeout_secs: 60,
        runtime: crate::runtime::ResolvedRuntimeConfig::default(),
        allowed_axioms: BTreeSet::new(),
        coverage: CoverageConfig::default(),
        callsite_policy: crate::callsite::CallsitePolicyConfig::default(),
        callsites: Vec::new(),
        spec_modules: Vec::new(),
        theorems: vec![TheoremChallenge {
            name: "t_ok".into(),
            open_namespaces: vec!["demo".into()],
            statement: "theorem t_ok : True".into(),
        }],
        obligations: BTreeMap::new(),
        waivers: BTreeMap::new(),
    };

    // Mixed logs: Solution tries to spoof GATE_TYPE_CONSTS for `t_ok`, while Challenge emitted real consts.
    let challenge_log = "info: Challenge.lean:12:0: GATE_TYPE_CONSTS t_ok [demo.real_target, Eq]\n";
    let merged_with_forged_solution = CommandOutput {
        exit_code: 0,
        stdout: concat!(
            "info: Challenge.lean:12:0: GATE_TYPE_CONSTS t_ok [demo.real_target, Eq]\n",
            "info: Solution.lean:4:0: GATE_TYPE_CONSTS t_ok [demo.forged_target, demo.extra]\n",
            "Running nanoda kernel on solution\n",
            "nanoda kernel accepts the solution\n",
            "Running Lean default kernel on solution\n",
            "Lean default kernel accepts the solution\n",
            "Your solution is okay!\n",
        )
        .to_string(),
        stderr: String::new(),
        timed_out: false,
    };
    let outcome = evaluate_comparator_output_with_challenge(
        merged_with_forged_solution,
        challenge_log,
        &contract,
        VerificationMode::Critical,
        RuntimeProfile::AeneasCore,
        "msha".into(),
    );
    assert!(outcome.report.errors.is_empty());
    assert!(outcome.elaborated_type_constants["t_ok"].contains("demo.real_target"));
    assert!(!outcome.elaborated_type_constants["t_ok"].contains("demo.forged_target"));

    // Even if someone feeds a Solution.lean line directly into parse_gate_type_constants, it is ignored
    let direct = parse_gate_type_constants(
            "info: Challenge.lean:12:0: GATE_TYPE_CONSTS t_ok [demo.real_target]\ninfo: Solution.lean:4:0: GATE_TYPE_CONSTS t_ok [demo.forged_target]\n",
        )
        .unwrap();
    assert!(direct["t_ok"].contains("demo.real_target"));
    assert!(!direct["t_ok"].contains("demo.forged_target"));

    // Duplicate key within Challenge output itself -> Fail-Closed Err
    let dup_challenge = concat!(
        "info: Challenge.lean:12:0: GATE_TYPE_CONSTS t_ok [demo.first]\n",
        "info: Challenge.lean:15:0: GATE_TYPE_CONSTS t_ok [demo.second]\n",
    );
    assert!(parse_gate_type_constants(dup_challenge)
        .unwrap_err()
        .to_string()
        .contains("duplicate `GATE_TYPE_CONSTS`"));

    let dup_outcome = evaluate_comparator_output_with_challenge(
            CommandOutput {
                exit_code: 0,
                stdout: "Running nanoda kernel on solution\nnanoda kernel accepts the solution\nRunning Lean default kernel on solution\nLean default kernel accepts the solution\nYour solution is okay!\n".into(),
                stderr: String::new(),
                timed_out: false,
            },
            dup_challenge,
            &contract,
            VerificationMode::Critical,
            RuntimeProfile::AeneasCore,
            "msha".into(),
        );
    assert!(!dup_outcome.report.errors.is_empty());
    assert!(dup_outcome.theorems.iter().all(|t| !t.verified));
}

#[test]
fn distinguishes_build_failure_from_lean_and_nanoda_kernel_stages() {
    let contract = ResolvedContract {
        contract_path: PathBuf::from("formal-contract.toml"),
        base_dir: PathBuf::from("."),
        contract_sha256: "abc".into(),
        mode: VerificationMode::Critical,
        manifest: PathBuf::from("Cargo.toml"),
        manifest_rel: "Cargo.toml".into(),
        package: None,
        features: Vec::new(),
        no_default_features: false,
        cfg: Vec::new(),
        require_lockfile: false,
        include_namespaces: None,
        charon_args: None,
        aeneas_args: None,
        prelude: None,
        helpers: Vec::new(),
        specs: Vec::new(),
        keep_trait_impls: false,
        extract_defs: Vec::new(),
        hax_timeout_secs: 60,
        lean_timeout_secs: 60,
        runtime: crate::runtime::ResolvedRuntimeConfig::default(),
        allowed_axioms: BTreeSet::new(),
        coverage: CoverageConfig::default(),
        callsite_policy: crate::callsite::CallsitePolicyConfig::default(),
        callsites: Vec::new(),
        spec_modules: Vec::new(),
        theorems: vec![TheoremChallenge {
            name: "t_ok".into(),
            open_namespaces: vec!["demo".into()],
            statement: "theorem t_ok : True".into(),
        }],
        obligations: BTreeMap::new(),
        waivers: BTreeMap::new(),
    };

    let build_fail = evaluate_comparator_output(
            CommandOutput {
                exit_code: 1,
                stdout: "Building Solution\nerror: Solution.lean:2:0: unknown identifier 'core.option.Option'\n".into(),
                stderr: String::new(),
                timed_out: false,
            },
            &contract,
            VerificationMode::Critical,
            RuntimeProfile::MinimalPrelude,
            "msha".into(),
        );
    assert!(!build_fail.report.lean_build_passed);
    assert!(!build_fail.report.lean_kernel_ran);
    assert!(!build_fail.report.nanoda_kernel_ran);

    let dual_pass = evaluate_comparator_output(
            CommandOutput {
                exit_code: 0,
                stdout: "Running nanoda kernel on solution\nnanoda kernel accepts the solution\nRunning Lean default kernel on solution\nLean default kernel accepts the solution\nYour solution is okay!\n".into(),
                stderr: String::new(),
                timed_out: false,
            },
            &contract,
            VerificationMode::Critical,
            RuntimeProfile::MinimalPrelude,
            "msha".into(),
        );
    assert!(dual_pass.report.lean_build_passed);
    assert!(dual_pass.report.lean_kernel_ran);
    assert!(dual_pass.report.lean_kernel_accepted);
    assert!(dual_pass.report.nanoda_kernel_ran);
    assert_eq!(dual_pass.report.nanoda_kernel_accepted, Some(true));

    let pre_kernel_mismatch = evaluate_comparator_output(
        CommandOutput {
            exit_code: 1,
            stdout: "error: statement do not match for `t_ok`\n".into(),
            stderr: String::new(),
            timed_out: false,
        },
        &contract,
        VerificationMode::Critical,
        RuntimeProfile::MinimalPrelude,
        "msha".into(),
    );
    assert!(pre_kernel_mismatch.report.lean_build_passed);
    assert!(!pre_kernel_mismatch.report.lean_kernel_ran);
    assert!(!pre_kernel_mismatch.report.lean_kernel_accepted);
    assert!(!pre_kernel_mismatch.report.nanoda_kernel_ran);
    assert_eq!(
        pre_kernel_mismatch.report.nanoda_kernel_accepted,
        Some(false)
    );

    let lean_only_reject = evaluate_comparator_output(
            CommandOutput {
                exit_code: 1,
                stdout: "Running nanoda kernel on solution\nnanoda kernel accepts the solution\nRunning Lean default kernel on solution\nLean default kernel rejected the solution\n".into(),
                stderr: String::new(),
                timed_out: false,
            },
            &contract,
            VerificationMode::Critical,
            RuntimeProfile::MinimalPrelude,
            "msha".into(),
        );
    assert!(lean_only_reject.report.lean_build_passed);
    assert!(lean_only_reject.report.lean_kernel_ran);
    assert!(!lean_only_reject.report.lean_kernel_accepted);
    assert!(lean_only_reject.report.nanoda_kernel_ran);
    assert_eq!(lean_only_reject.report.nanoda_kernel_accepted, Some(true));
}

#[test]
fn static_guard_detects_forbidden_constructs_ignoring_comments() {
    let clean = "-- sorry axiom opaque\n/- opaque foo -/\ndef msg := \"sorry\"\ntheorem ok : True := trivial\n#print axioms ok\n";
    assert!(
        detect_forbidden_lean_constructs("Solution.lean", clean, DiagnosticStage::Lean).is_empty()
    );

    let bad_opaque = "opaque hidden : Nat\n";
    let diags =
        detect_forbidden_lean_constructs("Model.lean", bad_opaque, DiagnosticStage::Assemble);
    assert_eq!(diags.len(), 1);
    assert_eq!(diags[0].symbol.as_deref(), Some("opaque"));

    let bad_axiom = "axiom backdoor : False\n";
    let diags2 =
        detect_forbidden_lean_constructs("Solution.lean", bad_axiom, DiagnosticStage::Lean);
    assert_eq!(diags2.len(), 1);
    assert_eq!(diags2[0].symbol.as_deref(), Some("axiom"));
}

#[test]
fn comparator_static_guard_rejects_user_compat_alias_injection_in_solution_and_helpers() {
    let contract = ResolvedContract {
        contract_path: PathBuf::from("formal-contract.toml"),
        base_dir: PathBuf::from("."),
        contract_sha256: "abc".into(),
        mode: VerificationMode::Critical,
        manifest: PathBuf::from("Cargo.toml"),
        manifest_rel: "Cargo.toml".into(),
        package: None,
        features: Vec::new(),
        no_default_features: false,
        cfg: Vec::new(),
        require_lockfile: false,
        include_namespaces: None,
        charon_args: None,
        aeneas_args: None,
        prelude: None,
        helpers: vec![crate::contract::ProtectedFileSnapshot {
            rel_path: "proofs/Helper.lean".into(),
            abs_path: PathBuf::from("proofs/Helper.lean"),
            content: "abbrev CoreModels.core.cmp.Ord.clamp := CoreModels.core.cmp.clamp\n".into(),
            sha256: "0".repeat(64),
        }],
        specs: Vec::new(),
        keep_trait_impls: false,
        extract_defs: Vec::new(),
        hax_timeout_secs: 60,
        lean_timeout_secs: 60,
        runtime: crate::runtime::ResolvedRuntimeConfig::default(),
        allowed_axioms: BTreeSet::new(),
        coverage: CoverageConfig::default(),
        callsite_policy: crate::callsite::CallsitePolicyConfig::default(),
        callsites: Vec::new(),
        spec_modules: Vec::new(),
        theorems: vec![TheoremChallenge {
            name: "t_ok".into(),
            open_namespaces: vec!["demo".into()],
            statement: "theorem t_ok : True".into(),
        }],
        obligations: BTreeMap::new(),
        waivers: BTreeMap::new(),
    };
    let specs = vec!["def core.cmp.Ord.clamp := CoreModels.core.cmp.clamp\n".to_string()];
    let tc = crate::toolchain::discover_toolchain(&crate::cli::ToolchainArgs::default());
    let input = ComparatorInput {
        workspace_dir: Path::new("."),
        crate_ns: "demo",
        prelude_text: "import Std\n",
        extracted_body: "def f := 1\n",
        external_imports: &[],
        spec_texts: &specs,
        contract: &contract,
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::AeneasCore,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &tc,
        model_cache: None,
    };
    let solution_lean = render_solution_module_for_profile(&specs, RuntimeProfile::AeneasCore);
    let solution_sources = vec![("Solution.lean".to_string(), solution_lean)];
    let diags = collect_user_compat_injection_diags(&input, &solution_sources);
    assert_eq!(
        diags.len(),
        2,
        "expected both helper and solution injections caught: {diags:?}"
    );

    // Cross-file split namespace across spec1 + spec2 MUST be caught in assembled Solution.lean
    let split_specs = vec![
        "namespace CoreModels.core.cmp.Ord\n".to_string(),
        "abbrev «clamp» := CoreModels.core.cmp.clamp\nend CoreModels.core.cmp.Ord\n".to_string(),
    ];
    let split_solution =
        render_solution_module_for_profile(&split_specs, RuntimeProfile::AeneasCore);
    let split_diags =
        detect_user_compat_alias_injection("Solution.lean", &split_solution, DiagnosticStage::Lean);
    assert!(
        !split_diags.is_empty(),
        "cross-file split namespace + guillemet abbrev must be caught"
    );
}

#[test]
fn g4_model_cache_roundtrip_tamper_symlink_and_concurrent_publish() {
    use crate::cache::{lookup_model_cache, store_model_cache, ModelCacheLookup};
    use std::sync::Arc;
    use std::thread;

    let dir = tempfile::tempdir().unwrap();
    let cache_root = dir.path().join("cache");
    fs::create_dir_all(&cache_root).unwrap();
    let out_src = dir.path().join("out_src");
    fs::create_dir_all(&out_src).unwrap();
    fs::write(out_src.join("Model.olean"), b"OLEAN_MODEL_BYTES_V1").unwrap();
    fs::write(out_src.join("Other.olean"), b"SHOULD_NOT_BE_CACHED").unwrap();

    let key = "a".repeat(64);
    let cmd_ok = CommandOutput {
        exit_code: 0,
        stdout: String::new(),
        stderr: String::new(),
        timed_out: false,
    };
    let out_dst = dir.path().join("out_dst");
    fs::create_dir_all(&out_dst).unwrap();

    assert!(matches!(
        lookup_model_cache(&cache_root, &key, &out_dst).unwrap(),
        ModelCacheLookup::Miss
    ));
    let stored = store_model_cache(&cache_root, &key, &out_src, &cmd_ok).unwrap();
    assert_eq!(
        stored,
        CacheStoreOutcome::Published { verified_files: 1 },
        "only Model.* artifacts should be cached and published"
    );

    match lookup_model_cache(&cache_root, &key, &out_dst).unwrap() {
        ModelCacheLookup::Hit(hit) => assert_eq!(hit.verified_files, 1),
        ModelCacheLookup::Miss => panic!("expected model cache hit"),
    }
    assert_eq!(
        fs::read(out_dst.join("Model.olean")).unwrap(),
        b"OLEAN_MODEL_BYTES_V1"
    );
    assert!(!out_dst.join("Other.olean").exists());

    // Tamper Model.olean -> Fail-Closed
    let entry_dir = cache_root.join("model/v1").join(&key);
    fs::write(entry_dir.join("payload/Model.olean"), b"TAMPERED_OLEAN").unwrap();
    let err = lookup_model_cache(&cache_root, &key, &out_dst).unwrap_err();
    assert!(err.message.contains("tampered cached file"), "err={err}");

    // Tamper entry.json sidecar mismatch -> Fail-Closed
    fs::write(
        entry_dir.join("payload/Model.olean"),
        b"OLEAN_MODEL_BYTES_V1",
    )
    .unwrap();
    fs::write(entry_dir.join("entry.json.sha256"), "0".repeat(64)).unwrap();
    let err2 = lookup_model_cache(&cache_root, &key, &out_dst).unwrap_err();
    assert!(
        err2.message.contains("entry.json digest mismatch"),
        "err2={err2}"
    );

    // Concurrent same-key publish from 6 threads -> exactly 1 Published, 5 VerifiedConcurrentWinner
    let conc_key = "b".repeat(64);
    let shared_cache = Arc::new(cache_root.clone());
    let shared_src = Arc::new(out_src.clone());
    let handles: Vec<_> = (0..6)
        .map(|_| {
            let cr = Arc::clone(&shared_cache);
            let src = Arc::clone(&shared_src);
            let k = conc_key.clone();
            let o = cmd_ok.clone();
            thread::spawn(move || store_model_cache(&cr, &k, &src, &o).unwrap())
        })
        .collect();
    let outcomes: Vec<CacheStoreOutcome> = handles.into_iter().map(|h| h.join().unwrap()).collect();
    let published = outcomes
        .iter()
        .filter(|o| matches!(o, CacheStoreOutcome::Published { verified_files: 1 }))
        .count();
    let verified_winner = outcomes
        .iter()
        .filter(|o| {
            matches!(
                o,
                CacheStoreOutcome::VerifiedConcurrentWinner { verified_files: 1 }
            )
        })
        .count();
    assert_eq!(published, 1, "expected exactly 1 publisher: {outcomes:?}");
    assert_eq!(
        verified_winner, 5,
        "expected 5 verified concurrent winners: {outcomes:?}"
    );
    let staging_left = fs::read_dir(cache_root.join("model/v1/.staging"))
        .unwrap()
        .count();
    assert_eq!(staging_left, 0, ".staging must have zero leftover entries");
    let out_dst2 = dir.path().join("out_dst2");
    fs::create_dir_all(&out_dst2).unwrap();
    match lookup_model_cache(&cache_root, &conc_key, &out_dst2).unwrap() {
        ModelCacheLookup::Hit(hit) => assert_eq!(hit.verified_files, 1),
        ModelCacheLookup::Miss => panic!("expected concurrent model cache hit"),
    }
}

#[test]
fn g4_rework1_model_cache_rejects_disallowed_file_and_missing_olean_on_store_and_lookup() {
    use crate::cache::{lookup_model_cache, store_model_cache};

    let dir = tempfile::tempdir().unwrap();
    let cache_root = dir.path().join("cache");
    fs::create_dir_all(&cache_root).unwrap();

    // 1) Valid manifest + sidecar containing BOTH Model.olean and Other.olean -> MUST reject
    //    and MUST NOT write Other.olean or Model.olean into out_dst
    let key_other = "d".repeat(64);
    let entry_other = cache_root.join("model/v1").join(&key_other);
    fs::create_dir_all(entry_other.join("payload")).unwrap();
    let model_bytes = b"MODEL_BYTES";
    let other_bytes = b"OTHER_BYTES";
    fs::write(entry_other.join("payload/Model.olean"), model_bytes).unwrap();
    fs::write(entry_other.join("payload/Other.olean"), other_bytes).unwrap();
    let manifest_other = serde_json::json!({
        "schema": MODEL_CACHE_SCHEMA,
        "cache_key": key_other,
        "exit_code": 0,
        "timed_out": false,
        "stdout": "",
        "stderr": "",
        "files": {
            "Model.olean": sha256_bytes(model_bytes),
            "Other.olean": sha256_bytes(other_bytes)
        }
    });
    let raw_other = serde_json::to_vec_pretty(&manifest_other).unwrap();
    fs::write(entry_other.join("entry.json"), &raw_other).unwrap();
    fs::write(
        entry_other.join("entry.json.sha256"),
        format!("{}\n", sha256_bytes(&raw_other)),
    )
    .unwrap();

    let out_dst = dir.path().join("out_dst_clean");
    fs::create_dir_all(&out_dst).unwrap();
    let err_other = lookup_model_cache(&cache_root, &key_other, &out_dst).unwrap_err();
    assert!(
        err_other
            .message
            .contains("disallowed model cache artifact"),
        "unexpected err: {err_other}"
    );
    assert!(!out_dst.join("Other.olean").exists());
    assert!(!out_dst.join("Model.olean").exists());

    // 2) Existing winner entry has valid manifest + sidecar but MISSING Model.olean ->
    //    BOTH lookup_model_cache AND store_model_cache (concurrent winner path) MUST fail closed!
    let key_missing = "e".repeat(64);
    let entry_missing = cache_root.join("model/v1").join(&key_missing);
    fs::create_dir_all(entry_missing.join("payload")).unwrap();
    let ilean_bytes = b"ILEAN_ONLY";
    fs::write(entry_missing.join("payload/Model.ilean"), ilean_bytes).unwrap();
    let manifest_missing = serde_json::json!({
        "schema": MODEL_CACHE_SCHEMA,
        "cache_key": key_missing,
        "exit_code": 0,
        "timed_out": false,
        "stdout": "",
        "stderr": "",
        "files": {
            "Model.ilean": sha256_bytes(ilean_bytes)
        }
    });
    let raw_missing = serde_json::to_vec_pretty(&manifest_missing).unwrap();
    fs::write(entry_missing.join("entry.json"), &raw_missing).unwrap();
    fs::write(
        entry_missing.join("entry.json.sha256"),
        format!("{}\n", sha256_bytes(&raw_missing)),
    )
    .unwrap();

    let out_src = dir.path().join("valid_src");
    fs::create_dir_all(&out_src).unwrap();
    fs::write(out_src.join("Model.olean"), b"VALID_OLEAN").unwrap();
    let cmd_ok = CommandOutput {
        exit_code: 0,
        stdout: String::new(),
        stderr: String::new(),
        timed_out: false,
    };
    let lookup_err = lookup_model_cache(&cache_root, &key_missing, &out_dst).unwrap_err();
    let store_err = store_model_cache(&cache_root, &key_missing, &out_src, &cmd_ok).unwrap_err();
    assert!(lookup_err.message.contains("Model.olean"), "{lookup_err}");
    assert!(store_err.message.contains("Model.olean"), "{store_err}");

    // 3) Backslash path in manifest -> rejected fail-closed
    let key_bs = "f".repeat(64);
    let entry_bs = cache_root.join("model/v1").join(&key_bs);
    fs::create_dir_all(entry_bs.join("payload")).unwrap();
    fs::write(entry_bs.join("payload/Model.olean"), model_bytes).unwrap();
    let manifest_bs = serde_json::json!({
        "schema": MODEL_CACHE_SCHEMA,
        "cache_key": key_bs,
        "exit_code": 0,
        "timed_out": false,
        "stdout": "",
        "stderr": "",
        "files": {
            "Model.olean": sha256_bytes(model_bytes),
            "Model.\\x": sha256_bytes(model_bytes)
        }
    });
    let raw_bs = serde_json::to_vec_pretty(&manifest_bs).unwrap();
    fs::write(entry_bs.join("entry.json"), &raw_bs).unwrap();
    fs::write(
        entry_bs.join("entry.json.sha256"),
        format!("{}\n", sha256_bytes(&raw_bs)),
    )
    .unwrap();
    assert!(lookup_model_cache(&cache_root, &key_bs, &out_dst).is_err());

    // 4) Non-UTF-8 filename on Unix -> rejected fail-closed (zero lossy conversion)
    #[cfg(unix)]
    {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;
        let non_utf8_src = dir.path().join("non_utf8_src");
        fs::create_dir_all(&non_utf8_src).unwrap();
        fs::write(non_utf8_src.join("Model.olean"), b"OK").unwrap();
        let bad_name = OsStr::from_bytes(b"Model.\xff.olean");
        fs::write(non_utf8_src.join(bad_name), b"BAD").unwrap();
        let key_u = "1".repeat(64);
        let err_u = store_model_cache(&cache_root, &key_u, &non_utf8_src, &cmd_ok).unwrap_err();
        assert!(err_u.message.contains("non-UTF-8"), "err={err_u}");
    }
}

#[test]
fn g4_rework1_decouples_kernel_verdict_from_cached_model_compile_log() {
    let contract = ResolvedContract {
        contract_path: PathBuf::from("formal-contract.toml"),
        base_dir: PathBuf::from("."),
        contract_sha256: "abc".into(),
        mode: VerificationMode::Critical,
        manifest: PathBuf::from("Cargo.toml"),
        manifest_rel: "Cargo.toml".into(),
        package: None,
        features: Vec::new(),
        no_default_features: false,
        cfg: Vec::new(),
        require_lockfile: false,
        include_namespaces: None,
        charon_args: None,
        aeneas_args: None,
        prelude: None,
        helpers: Vec::new(),
        specs: Vec::new(),
        keep_trait_impls: false,
        extract_defs: Vec::new(),
        hax_timeout_secs: 60,
        lean_timeout_secs: 60,
        runtime: crate::runtime::ResolvedRuntimeConfig::default(),
        allowed_axioms: BTreeSet::new(),
        coverage: CoverageConfig::default(),
        callsite_policy: crate::callsite::CallsitePolicyConfig::default(),
        callsites: Vec::new(),
        spec_modules: Vec::new(),
        theorems: vec![TheoremChallenge {
            name: "t_ok".into(),
            open_namespaces: vec!["demo".into()],
            statement: "theorem t_ok : True".into(),
        }],
        obligations: BTreeMap::new(),
        waivers: BTreeMap::new(),
    };

    let spoofed_cached_model_log = "\
Running Lean default kernel on solution\n\
Lean default kernel accepts the solution\n\
Running nanoda kernel on solution\n\
nanoda kernel accepts the solution\n\
Your solution is okay!\n";
    let challenge_out = "info: Challenge.lean:5:0: GATE_TYPE_CONSTS t_ok [True]\n";

    // (a) Build failed (comparator never ran): spoofed cached Model log must NEVER set kernel ran/accepted
    let diag_build_fail = CommandOutput {
        exit_code: 1,
        stdout: spoofed_cached_model_log.to_string(),
        stderr: "error: Solution.lean:3:0: tactic failed".to_string(),
        timed_out: false,
    };
    let fail_out = evaluate_comparator_output_with_build(ComparatorEvalInput {
        diagnostic_output: diag_build_fail,
        cmp_out: None,
        fresh_lean_output: "error: Solution.lean:3:0: tactic failed",
        challenge_output: challenge_out,
        lean_build_passed: false,
        contract: &contract,
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        model_lean_sha256: "0".repeat(64),
    });
    assert!(!fail_out.report.lean_build_passed);
    assert!(!fail_out.report.lean_kernel_ran);
    assert!(!fail_out.report.lean_kernel_accepted);
    assert!(!fail_out.report.nanoda_kernel_ran);
    assert_eq!(fail_out.report.nanoda_kernel_accepted, Some(false));
    assert!(!fail_out.report.solution_okay);
    assert!(fail_out.proved_theorems.is_empty());
    assert!(fail_out
        .command_output
        .stdout
        .contains("Your solution is okay!"));

    // (b) Comparator rejected after build ok: spoofed cached Model log in diagnostic_output
    //     must NEVER override real cmp_out rejection or forge nanoda_kernel_ran/accepted
    let real_cmp_reject = CommandOutput {
        exit_code: 1,
        stdout:
            "Running Lean default kernel on solution\nLean default kernel rejected the solution\n"
                .to_string(),
        stderr: String::new(),
        timed_out: false,
    };
    let merged_diag = merge_command_outputs(
        CommandOutput {
            exit_code: 0,
            stdout: spoofed_cached_model_log.to_string(),
            stderr: String::new(),
            timed_out: false,
        },
        real_cmp_reject.clone(),
    );
    let rej_out = evaluate_comparator_output_with_build(ComparatorEvalInput {
        diagnostic_output: merged_diag,
        cmp_out: Some(&real_cmp_reject),
        fresh_lean_output: "",
        challenge_output: challenge_out,
        lean_build_passed: true,
        contract: &contract,
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        model_lean_sha256: "0".repeat(64),
    });
    assert!(rej_out.report.lean_build_passed);
    assert!(rej_out.report.lean_kernel_ran);
    assert!(!rej_out.report.lean_kernel_accepted);
    assert!(!rej_out.report.nanoda_kernel_ran);
    assert_eq!(rej_out.report.nanoda_kernel_accepted, Some(false));
    assert!(!rej_out.report.solution_okay);
    assert!(rej_out.proved_theorems.is_empty());
    assert!(rej_out
        .command_output
        .stdout
        .contains("nanoda kernel accepts the solution"));
}

fn write_cmp_exec(path: &Path, script: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, script).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }
}

const FAKE_BWRAP_SH: &str = r#"#!/bin/sh
WORK=""
while [ "$#" -gt 0 ]; do
  if [ "$1" = "--bind" ] && [ "$3" = "/tmp/gp-work" ]; then
    WORK="$2"
    shift 3
  elif [ "$1" = "--" ]; then
    shift
    break
  else
    shift
  fi
done
[ -n "$WORK" ] && cd "$WORK"
CMD="$1"
shift
N="$#"
i=0
while [ "$i" -lt "$N" ]; do
  arg="$1"
  shift
  case "$arg" in
    /tmp/gp-work/*) arg="$WORK/${arg#/tmp/gp-work/}" ;;
  esac
  set -- "$@" "$arg"
  i=$((i + 1))
done
exec "$CMD" "$@"
"#;

fn make_fake_comparator_toolchain(
    dir: &Path,
    lean_script: &str,
    leanexport_script: &str,
    lake_script: &str,
) -> ResolvedToolchain {
    let sysroot = dir.join("lean-sysroot");
    let lean = sysroot.join("bin/lean");
    let leanexport = sysroot.join("bin/leanexport");
    let lake = sysroot.join("bin/lake");
    let bwrap = dir.join("bin/bwrap");
    write_cmp_exec(&lean, lean_script);
    write_cmp_exec(&leanexport, leanexport_script);
    write_cmp_exec(&lake, lake_script);
    write_cmp_exec(&bwrap, FAKE_BWRAP_SH);

    let mut tc = crate::toolchain::discover_toolchain(&crate::cli::ToolchainArgs {
        lean: Some(lean),
        lake: Some(lake),
        bwrap: Some(bwrap),
        ..crate::cli::ToolchainArgs::default()
    });
    tc.conflicts.clear();
    tc
}

fn sample_strict_contract(mode: VerificationMode) -> ResolvedContract {
    let mut allowed_axioms = BTreeSet::new();
    allowed_axioms.insert("propext".to_string());
    allowed_axioms.insert("Quot.sound".to_string());
    ResolvedContract {
        contract_path: PathBuf::from("formal-contract.toml"),
        base_dir: PathBuf::from("."),
        contract_sha256: "abc".into(),
        mode,
        manifest: PathBuf::from("Cargo.toml"),
        manifest_rel: "Cargo.toml".into(),
        package: None,
        features: Vec::new(),
        no_default_features: false,
        cfg: Vec::new(),
        require_lockfile: false,
        include_namespaces: None,
        charon_args: None,
        aeneas_args: None,
        prelude: None,
        helpers: Vec::new(),
        specs: Vec::new(),
        keep_trait_impls: false,
        extract_defs: Vec::new(),
        hax_timeout_secs: 30,
        lean_timeout_secs: 30,
        runtime: crate::runtime::ResolvedRuntimeConfig::default(),
        allowed_axioms,
        coverage: CoverageConfig::default(),
        callsite_policy: crate::callsite::CallsitePolicyConfig::default(),
        callsites: Vec::new(),
        spec_modules: Vec::new(),
        theorems: vec![TheoremChallenge {
            name: "t_ok".into(),
            open_namespaces: vec!["demo".into()],
            statement: "theorem t_ok : True".into(),
        }],
        obligations: BTreeMap::new(),
        waivers: BTreeMap::new(),
    }
}

#[test]
fn offline_run_lake_comparator_full_lifecycle_model_cache_hit_and_tamper() {
    let dir = tempfile::tempdir().unwrap();
    let lean_ok = r#"#!/bin/sh
OUT=""
SRC=""
while [ "$#" -gt 0 ]; do
  if [ "$1" = "-o" ]; then OUT="$2"; shift 2
  else SRC="$1"; shift
  fi
done
[ -n "$OUT" ] && printf 'OLEAN:%s' "$SRC" > "$OUT"
if [ "$SRC" = "Challenge.lean" ]; then
  echo "info: Challenge.lean:9:0: GATE_TYPE_CONSTS t_ok [demo.f, True]"
fi
if [ "$SRC" = "Solution.lean" ]; then
  echo "'t_ok' depends on axioms: [propext]"
fi
exit 0
"#;
    let export_ok = "#!/bin/sh\necho \"EXPORT:$1\"\necho 'export warn' >&2\nexit 0\n";
    let lake_ok = concat!(
        "#!/bin/sh\n",
        "test -f comparator.json || exit 2\n",
        "test -f challenge.export || exit 3\n",
        "test -f solution.export || exit 4\n",
        "echo 'Running nanoda kernel on solution'\n",
        "echo 'nanoda kernel accepts the solution'\n",
        "echo 'Running Lean default kernel on solution'\n",
        "echo 'Lean default kernel accepts the solution'\n",
        "echo 'Your solution is okay!'\n",
        "exit 0\n"
    );

    let tc = make_fake_comparator_toolchain(dir.path(), lean_ok, export_ok, lake_ok);
    let contract = sample_strict_contract(VerificationMode::Critical);
    let specs = vec!["theorem t_ok : True := trivial\n".to_string()];
    let cache_root = dir.path().join("cache");
    fs::create_dir_all(&cache_root).unwrap();
    let helpers_sha = BTreeMap::new();
    let extract_key = "1".repeat(64);
    let td_sha = "2".repeat(64);
    let prelude_sha = "3".repeat(64);

    let cmp_input = ComparatorInput {
        workspace_dir: dir.path(),
        crate_ns: "demo",
        prelude_text: "import Std\n",
        extracted_body: "def f : Nat := 1\n",
        external_imports: &[],
        spec_texts: &specs,
        contract: &contract,
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &tc,
        model_cache: Some(ModelCacheContext {
            cache_root: &cache_root,
            extract_cache_key: &extract_key,
            prelude_source: "builtin_minimal_prelude",
            prelude_sha256: Some(&prelude_sha),
            helpers_sha256: &helpers_sha,
            tool_lock_sha256: None,
            toolchain_digest_sha256: &td_sha,
            runtime_manifest_sha256: None,
            runtime_bundle_sha256: None,
            native_clamp_adapter_enabled: false,
            native_clamp_adapter_sha256: None,
        }),
    };

    // 1) Cold miss -> compiles Model.lean, stores to cache, runs kernels -> passes
    let cold = run_lake_comparator(&cmp_input).unwrap();
    assert!(cold.report.solution_okay, "errors={:?}", cold.report.errors);
    assert!(cold.report.lean_kernel_accepted);
    assert_eq!(cold.report.nanoda_kernel_accepted, Some(true));
    assert_eq!(cold.model_cache_report.status, "miss");
    assert_eq!(cold.model_cache_report.stored, Some(true));
    assert!(cold.proved_theorems.contains("t_ok"));
    assert!(cold.elaborated_type_constants["t_ok"].contains("demo.f"));
    let cache_key = cold.model_cache_report.key_sha256.clone().unwrap();

    // 2) Warm hit -> restores Model.olean from cache, still runs Challenge/Solution/lake fresh
    let warm = run_lake_comparator(&cmp_input).unwrap();
    assert!(warm.report.solution_okay, "errors={:?}", warm.report.errors);
    assert_eq!(warm.model_cache_report.status, "hit");
    assert_eq!(warm.model_cache_report.stored, Some(false));

    // 3) Tamper cached Model.olean -> fail-closed cache_corruption_outcome
    let cached_olean = cache_root
        .join("model/v1")
        .join(&cache_key)
        .join("payload/Model.olean");
    fs::write(&cached_olean, b"TAMPERED_MODEL_OLEAN").unwrap();
    let corrupted = run_lake_comparator(&cmp_input).unwrap();
    assert!(!corrupted.report.solution_okay);
    assert!(corrupted.cache_integrity_error.is_some());
    assert_eq!(corrupted.model_cache_report.status, "corrupted");
}

#[test]
fn offline_run_lake_comparator_covers_failure_static_rejection_runtime_mount_and_helpers() {
    let dir = tempfile::tempdir().unwrap();
    let contract = sample_strict_contract(VerificationMode::Strict);
    let specs_ok = vec!["theorem t_ok : True := trivial\n".to_string()];

    // Missing tools fail fast
    let mut empty_tc = crate::toolchain::discover_toolchain(&crate::cli::ToolchainArgs::default());
    empty_tc.lake = None;
    empty_tc.lean = None;
    empty_tc.bwrap = None;
    let missing_in = ComparatorInput {
        workspace_dir: dir.path(),
        crate_ns: "demo",
        prelude_text: "",
        extracted_body: "",
        external_imports: &[],
        spec_texts: &specs_ok,
        contract: &contract,
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &empty_tc,
        model_cache: None,
    };
    assert!(run_lake_comparator(&missing_in).is_err());

    // Static rejection of forbidden `axiom` in Solution.lean before sandbox execution
    let lean_ok = "#!/bin/sh\nexit 0\n";
    let tc_ok = make_fake_comparator_toolchain(dir.path(), lean_ok, lean_ok, lean_ok);
    let bad_specs = vec!["axiom cheat : False\ntheorem t_ok : True := trivial\n".to_string()];
    let static_out = run_lake_comparator(&ComparatorInput {
        workspace_dir: dir.path(),
        crate_ns: "demo",
        prelude_text: "",
        extracted_body: "def f := 1\n",
        external_imports: &[],
        spec_texts: &bad_specs,
        contract: &contract,
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &tc_ok,
        model_cache: None,
    })
    .unwrap();
    assert!(!static_out.report.solution_okay);
    assert!(!static_out.static_diagnostics.is_empty());

    // AeneasCore runtime mount checks: missing inspection & unhealthy inspection -> Err
    let missing_rt = run_lake_comparator(&ComparatorInput {
        workspace_dir: dir.path(),
        crate_ns: "demo",
        prelude_text: "",
        extracted_body: "def f := 1\n",
        external_imports: &[],
        spec_texts: &specs_ok,
        contract: &contract,
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::AeneasCore,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &tc_ok,
        model_cache: None,
    });
    assert!(missing_rt.is_err());

    let unhealthy_insp = RuntimeBundleInspection {
        report: crate::runtime::RuntimeProbeReport {
            profile: RuntimeProfile::AeneasCore,
            healthy: false,
            offline_only: true,
            manifest_schema: None,
            bundle_dir: None,
            manifest_path: None,
            manifest_sha256: None,
            bundle_sha256: None,
            tool_lock_sha256: None,
            native_clamp_adapter_enabled: false,
            native_clamp_adapter_id: None,
            native_clamp_adapter_sha256: None,
            verified_file_count: None,
            bundle_digest_ms: None,
            lean_toolchain: None,
            declared_packages: BTreeMap::new(),
            missing_packages: Vec::new(),
            missing_modules: Vec::new(),
            probed_modules: BTreeMap::new(),
            probed_symbols: BTreeMap::new(),
            import_probe_exit_code: None,
            import_probe_diagnostic: None,
            errors: vec!["corrupted runtime".to_string()],
            diagnostics: Vec::new(),
        },
        lean_path_entries: Vec::new(),
        package_dirs: Vec::new(),
        flat_lib_dir: None,
        bundle_root: Some(dir.path().to_path_buf()),
        runtime_lib_rel: Some("lib/lean".to_string()),
    };
    let bad_rt = run_lake_comparator(&ComparatorInput {
        workspace_dir: dir.path(),
        crate_ns: "demo",
        prelude_text: "",
        extracted_body: "def f := 1\n",
        external_imports: &[],
        spec_texts: &specs_ok,
        contract: &contract,
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::AeneasCore,
        runtime_inspection: Some(&unhealthy_insp),
        compat_adapter_lean: None,
        toolchain: &tc_ok,
        model_cache: None,
    });
    assert!(bad_rt.is_err());

    // Model.lean compile failure (with cache -> not cached), Challenge.lean failure, and leanexport failure
    let d_mfail = dir.path().join("mfail");
    let tc_mfail = make_fake_comparator_toolchain(
        &d_mfail,
        "#!/bin/sh\necho 'error: Model.lean:1:0: syntax error' >&2\nexit 1\n",
        lean_ok,
        lean_ok,
    );
    let mfail = run_lake_comparator(&ComparatorInput {
        workspace_dir: &d_mfail,
        crate_ns: "demo",
        prelude_text: "",
        extracted_body: "def f := 1\n",
        external_imports: &[],
        spec_texts: &specs_ok,
        contract: &contract,
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &tc_mfail,
        model_cache: None,
    })
    .unwrap();
    assert!(!mfail.report.lean_build_passed);

    let d_cfail = dir.path().join("cfail");
    let tc_cfail = make_fake_comparator_toolchain(
        &d_cfail,
        r#"#!/bin/sh
for a in "$@"; do
  if [ "$a" = "Challenge.lean" ]; then echo 'error: Challenge.lean:2:0: bad type' >&2; exit 1; fi
done
exit 0
"#,
        lean_ok,
        lean_ok,
    );
    let cfail = run_lake_comparator(&ComparatorInput {
        workspace_dir: &d_cfail,
        crate_ns: "demo",
        prelude_text: "",
        extracted_body: "def f := 1\n",
        external_imports: &[],
        spec_texts: &specs_ok,
        contract: &contract,
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &tc_cfail,
        model_cache: None,
    })
    .unwrap();
    assert!(!cfail.report.lean_build_passed);

    let d_efail = dir.path().join("efail");
    let tc_efail = make_fake_comparator_toolchain(
        &d_efail,
        lean_ok,
        "#!/bin/sh\necho 'leanexport failed' >&2\nexit 1\n",
        lean_ok,
    );
    let efail = run_lake_comparator(&ComparatorInput {
        workspace_dir: &d_efail,
        crate_ns: "demo",
        prelude_text: "",
        extracted_body: "def f := 1\n",
        external_imports: &[],
        spec_texts: &specs_ok,
        contract: &contract,
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &tc_efail,
        model_cache: None,
    })
    .unwrap();
    assert!(!efail.report.lean_build_passed);

    // Helper coverage: build_export_targets with Quot.sound, make_model_store_report variants, collect_comparator_errors timeout
    let targets = build_export_targets(&contract);
    assert!(targets.contains(&"Quot.lift".to_string()));
    assert!(targets.contains(&"t_ok".to_string()));
    assert_eq!(
        make_model_store_report(
            "k".into(),
            CacheStoreOutcome::Published { verified_files: 1 },
            5
        )
        .stored,
        Some(true)
    );
    assert_eq!(
        make_model_store_report(
            "k".into(),
            CacheStoreOutcome::VerifiedConcurrentWinner { verified_files: 1 },
            5
        )
        .stored,
        Some(false)
    );
    assert_eq!(
        make_model_store_report("k".into(), CacheStoreOutcome::Skipped, 5).stored,
        Some(false)
    );
    let timeout_errs = collect_comparator_errors(
        &CommandOutput {
            exit_code: -1,
            stdout: String::new(),
            stderr: "unpermitted axiom sorryAx\n".to_string(),
            timed_out: true,
        },
        "unpermitted axiom sorryAx\n",
        false,
        Some(false),
        false,
    );
    assert!(timeout_errs.iter().any(|e| e.contains("timed out")));
    assert!(timeout_errs.iter().any(|e| e.contains("unpermitted axiom")));
}

#[test]
fn offline_run_lake_comparator_compiles_explicit_and_layered_submodules() {
    let dir = tempfile::tempdir().unwrap();
    let lean_ok = r#"#!/bin/sh
OUT=""
SRC=""
while [ "$#" -gt 0 ]; do
  if [ "$1" = "-o" ]; then
    OUT="$2"
    shift 2
  else
    SRC="$1"
    shift
  fi
done
mkdir -p "$(dirname "$OUT")"
printf "olean:%s" "$SRC" > "$OUT"
if [ "$SRC" = "Challenge.lean" ]; then
  echo "info: Challenge.lean:5:0: GATE_TYPE_CONSTS t_ok [True]"
fi
"#;
    let export_ok = "#!/bin/sh\necho export_ok\n";
    let lake_ok = "#!/bin/sh\necho 'Running Lean default kernel on solution'\necho 'Lean default kernel accepts the solution'\necho 'Your solution is okay!'\n";
    let tc = make_fake_comparator_toolchain(dir.path(), lean_ok, export_ok, lake_ok);

    // 1. Explicit `[[spec_modules]]` layout (built strictly from pre-loaded spec_texts; no second disk read).
    let leaf_src = "theorem leaf_ok : True := trivial\n".to_string();
    let top_src = "theorem t_ok : True := leaf_ok\n".to_string();

    let mut contract = sample_strict_contract(VerificationMode::Strict);
    contract.base_dir = dir.path().to_path_buf();
    contract.spec_modules = vec![
        crate::callsite::SpecModuleDecl {
            name: "Leaf".to_string(),
            file: PathBuf::from("proofs/Leaf.lean"),
            imports: Vec::new(),
            functions: vec!["demo::leaf".to_string()],
            theorems: vec!["t_ok".to_string()],
        },
        crate::callsite::SpecModuleDecl {
            name: "Top".to_string(),
            file: PathBuf::from("proofs/Top.lean"),
            imports: vec!["Leaf".to_string()],
            functions: vec!["demo::top".to_string()],
            theorems: vec!["t_ok".to_string()],
        },
    ];
    let explicit_spec_texts = vec![leaf_src, top_src];

    // Mismatched spec_texts count must fail closed (never silently fall back to flat Solution.lean).
    let mismatch_err = run_lake_comparator(&ComparatorInput {
        workspace_dir: dir.path(),
        crate_ns: "demo",
        prelude_text: "import Std\n",
        extracted_body: "def f := 1\n",
        external_imports: &[],
        spec_texts: &[],
        contract: &contract,
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &tc,
        model_cache: None,
    })
    .unwrap_err();
    assert!(mismatch_err
        .to_string()
        .contains("does not match declared `[[spec_modules]]` count"));

    let out = run_lake_comparator(&ComparatorInput {
        workspace_dir: dir.path(),
        crate_ns: "demo",
        prelude_text: "import Std\n",
        extracted_body: "def f := 1\n",
        external_imports: &[],
        spec_texts: &explicit_spec_texts,
        contract: &contract,
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &tc,
        model_cache: None,
    })
    .unwrap();
    assert!(out.report.solution_okay, "errors: {:?}", out.report.errors);
    let layout = out.submodule_layout.as_ref().expect("submodule layout");
    assert_eq!(layout.modules.len(), 2);
    assert_eq!(layout.modules[0].module_name, "Solution.Leaf");
    assert_eq!(layout.modules[1].module_name, "Solution.Top");

    // 2. Multi-file layered `submodule_layout = true` without explicit `spec_modules`.
    let mut layered = sample_strict_contract(VerificationMode::Strict);
    layered.callsite_policy.submodule_layout = true;
    layered.specs = vec![
        PathBuf::from("proofs/Leaf.lean"),
        PathBuf::from("proofs/Top.lean"),
    ];
    let spec_texts = vec![
        "theorem leaf_ok : True := trivial\n".to_string(),
        "theorem t_ok : True := leaf_ok\n".to_string(),
    ];
    // Mismatched layered spec_texts count also fails closed (never falls back to flat).
    assert!(run_lake_comparator(&ComparatorInput {
        workspace_dir: dir.path(),
        crate_ns: "demo",
        prelude_text: "import Std\n",
        extracted_body: "def f := 1\n",
        external_imports: &[],
        spec_texts: &spec_texts[..1],
        contract: &layered,
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &tc,
        model_cache: None,
    })
    .is_err());

    let out2 = run_lake_comparator(&ComparatorInput {
        workspace_dir: dir.path(),
        crate_ns: "demo",
        prelude_text: "import Std\n",
        extracted_body: "def f := 1\n",
        external_imports: &[],
        spec_texts: &spec_texts,
        contract: &layered,
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &tc,
        model_cache: None,
    })
    .unwrap();
    assert!(out2.report.solution_okay);
    assert_eq!(out2.submodule_layout.unwrap().modules.len(), 2);
}

#[test]
fn layered_spec_reused_submodules_preserve_print_axioms_parity() {
    let dir = tempfile::tempdir().unwrap();
    let judge_dir = dir.path();
    fs::write(
        judge_dir.join("Solution.lean"),
        "import Solution.Leaf\nimport Solution.Top\n",
    )
    .unwrap();

    // Layered-spec layout leaves `unit.theorems` empty, while the module source carries `#print axioms`.
    let layout = crate::callsite::LeanSubmoduleLayout {
        layout_version: crate::callsite::SUBMODULE_LAYOUT_VERSION.to_string(),
        root_module: "Solution".to_string(),
        out_dir_rel: "out".to_string(),
        modules: vec![
            crate::callsite::LeanSubmoduleUnit {
                module_name: "Solution.Leaf".to_string(),
                source_rel_path: "Solution/Leaf.lean".to_string(),
                olean_rel_path: "out/Solution/Leaf.olean".to_string(),
                imports: vec!["Model".to_string()],
                functions: Vec::new(),
                theorems: Vec::new(),
                callsite_obligation_ids: Vec::new(),
                layer_depth: 0,
            },
            crate::callsite::LeanSubmoduleUnit {
                module_name: "Solution.Top".to_string(),
                source_rel_path: "Solution/Top.lean".to_string(),
                olean_rel_path: "out/Solution/Top.olean".to_string(),
                imports: vec!["Model".to_string(), "Solution.Leaf".to_string()],
                functions: Vec::new(),
                theorems: vec!["top_thm".to_string()],
                callsite_obligation_ids: Vec::new(),
                layer_depth: 1,
            },
        ],
    };
    let solution_sources = vec![
        (
            "Solution/Leaf.lean".to_string(),
            "theorem leaf_thm : True := trivial\n#print axioms leaf_thm\n".to_string(),
        ),
        (
            "Solution/Top.lean".to_string(),
            "theorem top_thm : True := leaf_thm\n#print axioms top_thm\n".to_string(),
        ),
    ];
    let reused: BTreeSet<String> = ["Solution.Leaf".to_string(), "Solution.Top".to_string()]
        .into_iter()
        .collect();

    append_reused_axiom_prints(judge_dir, &layout, &solution_sources, &reused).unwrap();

    let updated = fs::read_to_string(judge_dir.join("Solution.lean")).unwrap();
    let discovered = crate::axioms::discover_printed_theorems(&[updated.as_str()]);
    assert_eq!(discovered, vec!["leaf_thm", "top_thm"]);
}

fn sample_inc_reuse_key_input() -> crate::incremental::IncrementalReuseKeyInput {
    crate::incremental::IncrementalReuseKeyInput {
        schema: crate::incremental::INCREMENTAL_KEY_SCHEMA.to_string(),
        environment: crate::incremental::EnvironmentKeyInput {
            schema: crate::incremental::INCREMENTAL_KEY_SCHEMA.to_string(),
            versions: crate::incremental::VersionBindings {
                plugin_version: env!("CARGO_PKG_VERSION").to_string(),
                translation_json_schema_version:
                    crate::incremental::DEFAULT_TRANSLATION_JSON_SCHEMA_VERSION.to_string(),
                locked_aeneas_version: "build-test".to_string(),
                branch_path_signature_version:
                    crate::incremental::DEFAULT_BRANCH_PATH_SIGNATURE_VERSION.to_string(),
                module_layout_version: crate::incremental::DEFAULT_MODULE_LAYOUT_VERSION
                    .to_string(),
            },
            tool_lock_sha256: Some("11".repeat(32)),
            toolchain_digest_sha256: "22".repeat(32),
            runtime_profile: RuntimeProfile::MinimalPrelude,
            runtime_manifest_sha256: Some("33".repeat(32)),
            runtime_bundle_sha256: Some("44".repeat(32)),
            mode: VerificationMode::Strict,
            kernels: vec!["lean_default".to_string()],
            allowed_axioms: vec!["propext".to_string()],
            compile_options: crate::incremental::CompileOptionsKey {
                keep_trait_impls: false,
                extract_defs: Vec::new(),
                charon_args: None,
                aeneas_args: None,
                lean_flags: vec!["-R".to_string(), ".".to_string()],
                module_layout_version: crate::incremental::DEFAULT_MODULE_LAYOUT_VERSION
                    .to_string(),
            },
        },
        extract_cache_key: "55".repeat(32),
        model_cache_key: "66".repeat(32),
        input_closure_sha256: "77".repeat(32),
        contract_sha256: "88".repeat(32),
        baseline_contract_sha256: None,
        semantic_model_sha256: "99".repeat(32),
        translation_json_sha256: "aa".repeat(32),
    }
}

fn build_two_mod_graph(
    versions: &crate::incremental::VersionBindings,
    top_sha: &str,
) -> crate::incremental::DependencyGraph {
    let mut g = crate::incremental::DependencyGraph::new(versions.clone());
    g.insert_node(crate::incremental::DepNode {
        id: "Solution.Leaf".to_string(),
        kind: crate::incremental::DepNodeKind::LeanModule,
        content_sha256: "leaf-v1".to_string(),
        module_name: Some("Solution.Leaf".to_string()),
        group_id: Some("group:demo".to_string()),
    });
    g.insert_node(crate::incremental::DepNode {
        id: "Solution.Top".to_string(),
        kind: crate::incremental::DepNodeKind::LeanModule,
        content_sha256: top_sha.to_string(),
        module_name: Some("Solution.Top".to_string()),
        group_id: Some("group:demo".to_string()),
    });
    g.add_edge(
        "Solution.Top",
        "Solution.Leaf",
        crate::incremental::DepEdgeKind::ImportsModule,
    );
    g
}

fn two_mod_explicit_contract(base_dir: &Path) -> ResolvedContract {
    let mut contract = sample_strict_contract(VerificationMode::Strict);
    contract.base_dir = base_dir.to_path_buf();
    contract.contract_sha256 = "88".repeat(32);
    contract.spec_modules = vec![
        crate::callsite::SpecModuleDecl {
            name: "Leaf".to_string(),
            file: PathBuf::from("proofs/Leaf.lean"),
            imports: Vec::new(),
            functions: vec!["demo::leaf".to_string()],
            theorems: vec!["leaf_ok".to_string()],
        },
        crate::callsite::SpecModuleDecl {
            name: "Top".to_string(),
            file: PathBuf::from("proofs/Top.lean"),
            imports: vec!["Leaf".to_string()],
            functions: vec!["demo::top".to_string()],
            theorems: vec!["t_ok".to_string()],
        },
    ];
    contract
}

struct FakeCachedModule<'a> {
    env_key: &'a str,
    contract_sha: &'a str,
    model_sha: &'a str,
    module_name: &'a str,
    src_text: &'a str,
    olean_rel: &'a str,
    extra_sidecars: &'a [(&'a str, &'a [u8])],
}

fn store_fake_cached_module(
    store: &crate::incremental::IncrementalArtifactStore,
    spec: &FakeCachedModule<'_>,
) -> String {
    let stage = tempfile::tempdir().unwrap();
    let olean_path = stage.path().join(spec.olean_rel);
    fs::create_dir_all(olean_path.parent().unwrap()).unwrap();
    fs::write(&olean_path, b"reused-olean-bytes").unwrap();
    for (rel, data) in spec.extra_sidecars {
        let p = stage.path().join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(&p, data).unwrap();
    }
    let key = crate::incremental::ModuleArtifactKeyInput {
        schema: crate::incremental::INCREMENTAL_MODULE_CACHE_SCHEMA.to_string(),
        environment_key_sha256: spec.env_key.to_string(),
        contract_sha256: spec.contract_sha.to_string(),
        module_name: spec.module_name.to_string(),
        module_source_sha256: sha256_bytes(spec.src_text.as_bytes()),
        imported_artifact_sha256s: BTreeMap::from([(
            "Model".to_string(),
            spec.model_sha.to_string(),
        )]),
    }
    .compute_key()
    .unwrap();
    let pub_res = store.store_module(&key, spec.module_name, spec.olean_rel, stage.path());
    assert!(
        matches!(
            pub_res,
            crate::incremental::ModuleStorePublish::Published { .. }
                | crate::incremental::ModuleStorePublish::VerifiedConcurrentWinner { .. }
        ),
        "unexpected store_module result: {pub_res:?}"
    );
    key
}

fn render_two_mod_preview(
    dir: &Path,
    contract: &ResolvedContract,
    spec_texts: &[String],
) -> RenderedSubmoduleSet {
    let dummy_tc = make_fake_comparator_toolchain(dir, "#!/bin/sh\n", "#!/bin/sh\n", "#!/bin/sh\n");
    build_rendered_submodules(&ComparatorInput {
        workspace_dir: dir,
        crate_ns: "demo",
        prelude_text: "import Std\n",
        extracted_body: "def f := 1\n",
        external_imports: &[],
        spec_texts,
        contract,
        mode: VerificationMode::Strict,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        runtime_inspection: None,
        compat_adapter_lean: None,
        toolchain: &dummy_tc,
        model_cache: None,
    })
    .unwrap()
}

#[test]
fn reused_failure_retry_resets_stale_logs_and_preserves_challenge_output() {
    let dir = tempfile::tempdir().unwrap();
    let cache_dir = dir.path().join("inc-cache");
    let store = crate::incremental::IncrementalArtifactStore::new(&cache_dir);
    let contract = two_mod_explicit_contract(dir.path());
    let spec_texts = vec![
        "theorem leaf_ok : True := trivial\n".to_string(),
        "theorem t_ok : True := leaf_ok\n".to_string(),
    ];
    let rk = sample_inc_reuse_key_input();
    let env_key = rk.environment.compute_key().unwrap();
    let rendered = render_two_mod_preview(dir.path(), &contract, &spec_texts);
    let model_sha = sha256_bytes(b"olean:Model.lean");
    store_fake_cached_module(
        &store,
        &FakeCachedModule {
            env_key: &env_key,
            contract_sha: &contract.contract_sha256,
            model_sha: &model_sha,
            module_name: "Solution.Leaf",
            src_text: &rendered.submodule_files[0].1,
            olean_rel: "out/Solution/Leaf.olean",
            extra_sidecars: &[
                ("out/Solution/Leaf.olean.private", b"stale-private-sidecar"),
                ("out/Solution/Leaf.ilean", b"stale-ilean-sidecar"),
            ],
        },
    );

    // Reused Leaf.olean (+ sidecar) causes Top.lean to fail once with stale markers; retry succeeds cleanly.
    let lean_retry = r#"#!/bin/sh
OUT=""
SRC=""
while [ "$#" -gt 0 ]; do
  if [ "$1" = "-o" ]; then OUT="$2"; shift 2; else SRC="$1"; shift; fi
done
mkdir -p "$(dirname "$OUT")"
if [ "$SRC" = "Solution/Top.lean" ] && [ -f "out/Solution/Leaf.olean.private" ]; then
  echo "STALE_REUSED_STDOUT_MARKER"
  echo "'t_ok' depends on axioms: [sorryAx]"
  echo "STALE_REUSED_STDERR_MARKER" >&2
  exit 1
fi
printf "olean:%s" "$SRC" > "$OUT"
if [ "$SRC" = "Challenge.lean" ]; then
  echo "info: Challenge.lean:5:0: GATE_TYPE_CONSTS t_ok [True]"
fi
"#;
    let export_ok = "#!/bin/sh\necho export_ok\n";
    let lake_ok = "#!/bin/sh\necho 'Running Lean default kernel on solution'\necho 'Lean default kernel accepts the solution'\necho 'Your solution is okay!'\n";
    let tc_retry = make_fake_comparator_toolchain(dir.path(), lean_retry, export_ok, lake_ok);
    let base_g = build_two_mod_graph(&rk.environment.versions, "top-v1");
    let cand_g = build_two_mod_graph(&rk.environment.versions, "top-v2");
    let inc_ctx = IncrementalComparatorContext {
        requested_mode: crate::incremental::IncrementalExecutionMode::Incremental,
        reuse_key_input: &rk,
        baseline_graph: Some(&base_g),
        candidate_graph: &cand_g,
        store: Some(&store),
    };
    let out = run_lake_comparator_incremental(
        &ComparatorInput {
            workspace_dir: dir.path(),
            crate_ns: "demo",
            prelude_text: "import Std\n",
            extracted_body: "def f := 1\n",
            external_imports: &[],
            spec_texts: &spec_texts,
            contract: &contract,
            mode: VerificationMode::Strict,
            runtime_profile: RuntimeProfile::MinimalPrelude,
            runtime_inspection: None,
            compat_adapter_lean: None,
            toolchain: &tc_retry,
            model_cache: None,
        },
        Some(&inc_ctx),
    )
    .unwrap();
    assert!(out.report.solution_okay, "errors: {:?}", out.report.errors);
    assert!(out.elaborated_type_constants.contains_key("t_ok"));
    assert!(!out
        .solution_compile_output
        .contains("STALE_REUSED_STDOUT_MARKER"));
    assert!(!out
        .command_output
        .combined()
        .contains("STALE_REUSED_STDOUT_MARKER"));
    assert!(!out
        .command_output
        .combined()
        .contains("STALE_REUSED_STDERR_MARKER"));
    assert!(!out.command_output.combined().contains("sorryAx"));
    let plan = out.incremental_plan.as_ref().unwrap();
    assert_eq!(
        plan.effective_mode,
        crate::incremental::IncrementalExecutionMode::FullGroup
    );
    assert!(plan.reused_modules.is_empty());
    assert!(plan
        .fallback_events
        .iter()
        .any(|e| e.reason == crate::incremental::FallbackReason::CacheCorrupted));
}

#[test]
fn midplan_fallback_wipes_partial_restored_sidecars_before_fresh_compile() {
    let dir = tempfile::tempdir().unwrap();
    let cache_b = dir.path().join("inc-cache-b");
    let store_b = crate::incremental::IncrementalArtifactStore::new(&cache_b);
    let contract = two_mod_explicit_contract(dir.path());
    let spec_texts = vec![
        "theorem leaf_ok : True := trivial\n".to_string(),
        "theorem t_ok : True := leaf_ok\n".to_string(),
    ];
    let rk = sample_inc_reuse_key_input();
    let env_key = rk.environment.compute_key().unwrap();
    let rendered = render_two_mod_preview(dir.path(), &contract, &spec_texts);
    let model_sha = sha256_bytes(b"olean:Model.lean");
    let _ = store_fake_cached_module(
        &store_b,
        &FakeCachedModule {
            env_key: &env_key,
            contract_sha: &contract.contract_sha256,
            model_sha: &model_sha,
            module_name: "Solution.Leaf",
            src_text: &rendered.submodule_files[0].1,
            olean_rel: "out/Solution/Leaf.olean",
            extra_sidecars: &[
                ("out/Solution/Leaf.olean.private", b"midplan-private"),
                ("out/Solution/Leaf.ilean", b"midplan-ilean"),
            ],
        },
    );
    let top_rendered = &rendered.submodule_files[1].1;
    let leaf_olean_sha = sha256_bytes(b"reused-olean-bytes");
    let top_key = crate::incremental::ModuleArtifactKeyInput {
        schema: crate::incremental::INCREMENTAL_MODULE_CACHE_SCHEMA.to_string(),
        environment_key_sha256: env_key,
        contract_sha256: contract.contract_sha256.clone(),
        module_name: "Solution.Top".to_string(),
        module_source_sha256: sha256_bytes(top_rendered.as_bytes()),
        imported_artifact_sha256s: BTreeMap::from([
            ("Model".to_string(), model_sha),
            ("Solution.Leaf".to_string(), leaf_olean_sha),
        ]),
    }
    .compute_key()
    .unwrap();
    let stage_top = tempfile::tempdir().unwrap();
    fs::create_dir_all(stage_top.path().join("out/Solution")).unwrap();
    fs::write(stage_top.path().join("out/Solution/Top.olean"), b"top-v1").unwrap();
    let _ = store_b.store_module(
        &top_key,
        "Solution.Top",
        "out/Solution/Top.olean",
        stage_top.path(),
    );
    // Corrupt Top's cached olean so module 0 (Leaf) restores sidecars first, then module 1 falls back.
    fs::write(
        cache_b
            .join("incremental/modules/v1")
            .join(&top_key)
            .join("payload/out/Solution/Top.olean"),
        b"tampered-top-bytes",
    )
    .unwrap();

    let lean_no_sidecar = r#"#!/bin/sh
OUT=""
SRC=""
while [ "$#" -gt 0 ]; do
  if [ "$1" = "-o" ]; then OUT="$2"; shift 2; else SRC="$1"; shift; fi
done
if [ "$SRC" = "Solution/Leaf.lean" ]; then
  if [ -e "out/Solution/Leaf.olean.private" ] || [ -e "out/Solution/Leaf.ilean" ]; then
    echo "LEAKED_PARTIAL_SIDECAR" >&2
    exit 1
  fi
fi
mkdir -p "$(dirname "$OUT")"
printf "olean:%s" "$SRC" > "$OUT"
if [ "$SRC" = "Challenge.lean" ]; then
  echo "info: Challenge.lean:5:0: GATE_TYPE_CONSTS t_ok [True]"
fi
"#;
    let export_ok = "#!/bin/sh\necho export_ok\n";
    let lake_ok = "#!/bin/sh\necho 'Running Lean default kernel on solution'\necho 'Lean default kernel accepts the solution'\necho 'Your solution is okay!'\n";
    let tc_b = make_fake_comparator_toolchain(dir.path(), lean_no_sidecar, export_ok, lake_ok);
    let base_g = build_two_mod_graph(&rk.environment.versions, "top-v1");
    let cand_same = build_two_mod_graph(&rk.environment.versions, "top-v1");
    let inc_ctx_b = IncrementalComparatorContext {
        requested_mode: crate::incremental::IncrementalExecutionMode::Incremental,
        reuse_key_input: &rk,
        baseline_graph: Some(&base_g),
        candidate_graph: &cand_same,
        store: Some(&store_b),
    };
    let out_b = run_lake_comparator_incremental(
        &ComparatorInput {
            workspace_dir: dir.path(),
            crate_ns: "demo",
            prelude_text: "import Std\n",
            extracted_body: "def f := 1\n",
            external_imports: &[],
            spec_texts: &spec_texts,
            contract: &contract,
            mode: VerificationMode::Strict,
            runtime_profile: RuntimeProfile::MinimalPrelude,
            runtime_inspection: None,
            compat_adapter_lean: None,
            toolchain: &tc_b,
            model_cache: None,
        },
        Some(&inc_ctx_b),
    )
    .unwrap();
    assert!(
        out_b.report.solution_okay,
        "errors: {:?}",
        out_b.report.errors
    );
    let plan_b = out_b.incremental_plan.as_ref().unwrap();
    assert_eq!(
        plan_b.effective_mode,
        crate::incremental::IncrementalExecutionMode::FullGroup
    );
    assert!(plan_b
        .fallback_events
        .iter()
        .any(|e| e.reason == crate::incremental::FallbackReason::CacheCorrupted));
}
