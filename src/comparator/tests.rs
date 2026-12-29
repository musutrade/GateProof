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
    let diags = collect_user_compat_injection_diags(&input, &solution_lean);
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
