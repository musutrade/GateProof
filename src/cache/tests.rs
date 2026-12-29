use super::*;
use std::os::unix::fs::symlink;
use tempfile::TempDir;

fn valid_hex_key(ch: char) -> String {
    std::iter::repeat_n(ch, 64).collect()
}

fn ok_cmd(stdout: &str) -> CommandOutput {
    CommandOutput {
        exit_code: 0,
        stdout: stdout.to_string(),
        stderr: String::new(),
        timed_out: false,
    }
}

#[test]
fn validate_cache_root_rejects_empty_and_nul_paths() {
    let err = precheck_cache_root_no_mkdir(Path::new(""), None).unwrap_err();
    assert!(err.message.contains("must not be empty"));

    let nul_path = PathBuf::from("bad\0cache");
    let err = precheck_cache_root_no_mkdir(&nul_path, None).unwrap_err();
    assert!(err.message.contains("NUL"));
}

#[test]
fn validate_cache_root_handles_nested_missing_and_nonexistent_forbidden_roots() {
    let tmp = TempDir::new().unwrap();
    let cache_dir = tmp.path().join("deep").join("nested").join("cache");
    let nonexistent_forbidden = tmp.path().join("future_ws").join("crate_a");

    // Non-overlapping nonexistent forbidden root succeeds and creates cache_dir.
    let canon = validate_cache_root_with_forbidden(
        &cache_dir,
        None,
        &[("workspace", &nonexistent_forbidden)],
    )
    .unwrap();
    assert!(canon.is_dir());

    // Overlapping nonexistent forbidden root (parent or child) must fail closed before mkdir.
    let nested_in_forbidden = nonexistent_forbidden.join("sub_cache");
    let err = precheck_cache_root_no_mkdir_with_forbidden(
        &nested_in_forbidden,
        None,
        &[("workspace", &nonexistent_forbidden)],
    )
    .unwrap_err();
    assert!(err.message.contains("overlaps with workspace"));
    assert!(!nested_in_forbidden.exists());

    // Forbidden root with invalid `..` across nonexistent dir fails closed.
    let bad_forbidden = tmp.path().join("does_not_exist").join("..").join("escape");
    let err = resolve_forbidden_root_projected(&bad_forbidden, "forbidden_tree").unwrap_err();
    assert!(err.message.contains("failed to resolve forbidden_tree"));
}

#[test]
fn project_cache_root_rejects_parent_dir_in_missing_tail_and_symlink_and_file() {
    let tmp = TempDir::new().unwrap();
    let existing = tmp.path().join("real_dir");
    fs::create_dir(&existing).unwrap();

    // ParentDir in existing prefix resolves cleanly, CurDir ignored.
    let ok_path = existing.join(".").join("..").join("real_dir").join("sub");
    let (prefix, missing) = project_cache_root_before_create(&ok_path).unwrap();
    assert_eq!(prefix, existing);
    assert_eq!(missing, vec![OsString::from("sub")]);

    // ParentDir in missing tail is rejected.
    let bad_parent = tmp.path().join("missing_a").join("..").join("b");
    let err = project_cache_root_before_create(&bad_parent).unwrap_err();
    assert!(err.message.contains("refusing `..`"));

    // Regular file component is rejected.
    let reg_file = tmp.path().join("not_a_dir");
    fs::write(&reg_file, b"hello").unwrap();
    let err = project_cache_root_before_create(&reg_file.join("child")).unwrap_err();
    assert!(err.message.contains("not a directory"));

    // Symlink component is rejected.
    let link_dir = tmp.path().join("link_dir");
    symlink(&existing, &link_dir).unwrap();
    let err = project_cache_root_before_create(&link_dir.join("child")).unwrap_err();
    assert!(err.message.contains("refusing symlink"));
}

#[test]
fn validate_cache_root_rejects_runtime_bundle_overlap_and_missing_runtime() {
    let tmp = TempDir::new().unwrap();
    let rt = tmp.path().join("runtime_bundle");
    fs::create_dir(&rt).unwrap();

    // Cache inside runtime bundle rejected.
    let err = validate_cache_root(&rt.join("cache"), Some(&rt)).unwrap_err();
    assert!(err
        .message
        .contains("overlaps with read-only frozen runtime bundle"));

    // Cache parent of runtime bundle rejected.
    let err = validate_cache_root(tmp.path(), Some(&rt)).unwrap_err();
    assert!(err
        .message
        .contains("overlaps with read-only frozen runtime bundle"));

    // Non-existent runtime bundle fails canonicalize check.
    let err = validate_cache_root(
        &tmp.path().join("ok_cache"),
        Some(&tmp.path().join("no_rt")),
    )
    .unwrap_err();
    assert!(err
        .message
        .contains("failed to canonicalize frozen runtime bundle"));
}

#[test]
fn ensure_real_directory_and_check_existing_dir_handle_missing_file_symlink_and_create() {
    let tmp = TempDir::new().unwrap();
    let real_dir = tmp.path().join("real");
    fs::create_dir(&real_dir).unwrap();
    let file_path = tmp.path().join("file");
    fs::write(&file_path, b"x").unwrap();
    let sym_path = tmp.path().join("sym");
    symlink(&real_dir, &sym_path).unwrap();
    let missing_path = tmp.path().join("to_create").join("nested");

    assert!(check_existing_dir_no_symlink(&real_dir, "extract").unwrap());
    assert!(!check_existing_dir_no_symlink(&missing_path, "extract").unwrap());
    assert!(check_existing_dir_no_symlink(&file_path, "extract")
        .unwrap_err()
        .message
        .contains("not a directory"));
    assert!(check_existing_dir_no_symlink(&sym_path, "extract")
        .unwrap_err()
        .message
        .contains("refusing symlink"));

    ensure_real_directory(&real_dir, "extract", false).unwrap();
    assert!(ensure_real_directory(&missing_path, "extract", false)
        .unwrap_err()
        .message
        .contains("unavailable"));
    ensure_real_directory(&missing_path, "extract", true).unwrap();
    assert!(missing_path.is_dir());
    assert!(ensure_real_directory(&file_path, "extract", true)
        .unwrap_err()
        .message
        .contains("not a directory"));
    assert!(ensure_real_directory(&sym_path, "extract", true)
        .unwrap_err()
        .message
        .contains("refusing symlink"));
}

#[test]
fn validate_rel_cache_path_and_os_name_strict_cover_invalid_and_valid_cases() {
    for bad in [
        "", "a\0b", "a\\b", "/abs", "trail/", "a//b", ".", "..", "a/./b", "a/../b",
    ] {
        assert!(
            validate_rel_cache_path(bad, "extract").is_err(),
            "expected error for `{bad}`"
        );
    }
    validate_rel_cache_path("target/Extraction/Foo.lean", "extract").unwrap();

    for bad_seg in ["", ".", "..", "a/b", "a\\b", "a\0b"] {
        assert!(os_name_strict(OsStr::new(bad_seg), "extract").is_err());
    }
    assert_eq!(
        os_name_strict(OsStr::new("Model.olean"), "model").unwrap(),
        "Model.olean"
    );
}

#[test]
fn store_and_lookup_extract_cache_roundtrip_skip_concurrent_winner_and_tamper() {
    let tmp = TempDir::new().unwrap();
    let cache_root = tmp.path().join("cache");
    fs::create_dir(&cache_root).unwrap();
    let iso_dir = tmp.path().join("iso_crate");
    let lean_dir = iso_dir
        .join("proofs")
        .join("lean")
        .join("Crate")
        .join("Extraction");
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(lean_dir.join("Lib.lean"), b"def x := 1\n").unwrap();
    fs::write(lean_dir.join("Crate.llbc"), b"llbc-bytes").unwrap();
    // Non-allowed extension should be ignored during staging.
    fs::write(lean_dir.join("README.txt"), b"ignored").unwrap();

    let key = valid_hex_key('a');
    let slots = vec![ExtractCrateSlot {
        slot_id: "target".to_string(),
        package_name: "demo",
        crate_ident: "demo",
        rel_dir: ".",
        isolated_dir: &iso_dir,
    }];

    // Non-zero or timed-out command skips caching.
    let skipped = store_extract_cache(
        &cache_root,
        &key,
        &slots,
        &CommandOutput {
            exit_code: 1,
            stdout: String::new(),
            stderr: "fail".to_string(),
            timed_out: false,
        },
    )
    .unwrap();
    assert_eq!(skipped, CacheStoreOutcome::Skipped);

    // Miss before store.
    assert!(matches!(
        lookup_extract_cache(&cache_root, &key, &slots).unwrap(),
        ExtractCacheLookup::Miss
    ));

    // Store publishes 2 allowed files (.lean and .llbc).
    let stored = store_extract_cache(&cache_root, &key, &slots, &ok_cmd("extracted")).unwrap();
    assert_eq!(stored, CacheStoreOutcome::Published { verified_files: 2 });

    // Second store for same key verifies existing concurrent winner.
    let winner = store_extract_cache(&cache_root, &key, &slots, &ok_cmd("extracted")).unwrap();
    assert_eq!(
        winner,
        CacheStoreOutcome::VerifiedConcurrentWinner { verified_files: 2 }
    );

    // Restore into a fresh isolated dir succeeds.
    let restore_dir = tmp.path().join("restored_iso");
    fs::create_dir(&restore_dir).unwrap();
    let restore_slots = vec![ExtractCrateSlot {
        slot_id: "target".to_string(),
        package_name: "demo",
        crate_ident: "demo",
        rel_dir: ".",
        isolated_dir: &restore_dir,
    }];
    let hit = lookup_extract_cache(&cache_root, &key, &restore_slots).unwrap();
    match hit {
        ExtractCacheLookup::Hit(restored) => {
            assert_eq!(restored.verified_files, 2);
            assert_eq!(restored.extract_output.stdout, "extracted");
        }
        ExtractCacheLookup::Miss => panic!("expected cache hit"),
    }
    assert!(restore_dir
        .join("proofs/lean/Crate/Extraction/Lib.lean")
        .is_file());
    assert!(!restore_dir
        .join("proofs/lean/Crate/Extraction/README.txt")
        .exists());

    // Symlink inside source proofs/lean must fail closed during copy_dir_and_hash.
    let key2 = valid_hex_key('b');
    symlink(lean_dir.join("Lib.lean"), lean_dir.join("Link.lean")).unwrap();
    let err = store_extract_cache(&cache_root, &key2, &slots, &ok_cmd("ok")).unwrap_err();
    assert!(err.message.contains("symlink forbidden"));
}

#[test]
fn store_and_lookup_model_cache_roundtrip_and_rejects_bad_artifacts() {
    let tmp = TempDir::new().unwrap();
    let cache_root = tmp.path().join("cache");
    fs::create_dir(&cache_root).unwrap();
    let out_dir = tmp.path().join("model_out");
    fs::create_dir(&out_dir).unwrap();
    let key = valid_hex_key('c');

    // Non-zero skips.
    assert_eq!(
        store_model_cache(
            &cache_root,
            &key,
            &out_dir,
            &CommandOutput {
                exit_code: 0,
                stdout: String::new(),
                stderr: String::new(),
                timed_out: true,
            },
        )
        .unwrap(),
        CacheStoreOutcome::Skipped
    );

    // Missing Model.olean fails closed.
    fs::write(out_dir.join("other.txt"), b"ignored").unwrap();
    let err = store_model_cache(&cache_root, &key, &out_dir, &ok_cmd("ok")).unwrap_err();
    assert!(err.message.contains("missing `Model.olean`"));

    // Valid Model.olean + Model.ilean succeeds.
    fs::write(out_dir.join("Model.olean"), b"olean-data").unwrap();
    fs::write(out_dir.join("Model.ilean"), b"ilean-data").unwrap();
    let stored = store_model_cache(&cache_root, &key, &out_dir, &ok_cmd("compiled")).unwrap();
    assert_eq!(stored, CacheStoreOutcome::Published { verified_files: 2 });

    // Concurrent winner path.
    let winner = store_model_cache(&cache_root, &key, &out_dir, &ok_cmd("compiled")).unwrap();
    assert_eq!(
        winner,
        CacheStoreOutcome::VerifiedConcurrentWinner { verified_files: 2 }
    );

    // Restore into fresh dir.
    let restore_out = tmp.path().join("restored_model");
    fs::create_dir(&restore_out).unwrap();
    let hit = lookup_model_cache(&cache_root, &key, &restore_out).unwrap();
    match hit {
        ModelCacheLookup::Hit(r) => assert_eq!(r.verified_files, 2),
        ModelCacheLookup::Miss => panic!("expected model cache hit"),
    }
    assert_eq!(
        fs::read(restore_out.join("Model.olean")).unwrap(),
        b"olean-data"
    );

    // Non-regular Model.* symlink fails closed.
    let bad_out = tmp.path().join("bad_model_out");
    fs::create_dir(&bad_out).unwrap();
    symlink(out_dir.join("Model.olean"), bad_out.join("Model.olean")).unwrap();
    let key2 = valid_hex_key('d');
    let err = store_model_cache(&cache_root, &key2, &bad_out, &ok_cmd("ok")).unwrap_err();
    assert!(err.message.contains("non-regular model artifact"));
}

#[test]
fn entry_root_layout_manifest_sidecar_and_payload_tamper_fail_closed() {
    let tmp = TempDir::new().unwrap();
    let cache_root = tmp.path().join("cache");
    fs::create_dir(&cache_root).unwrap();
    let out_dir = tmp.path().join("out");
    fs::create_dir(&out_dir).unwrap();
    fs::write(out_dir.join("Model.olean"), b"good").unwrap();
    let key = valid_hex_key('e');
    store_model_cache(&cache_root, &key, &out_dir, &ok_cmd("")).unwrap();
    let entry_dir = cache_root.join("model").join("v1").join(&key);

    // Extra file in entry root fails layout verification.
    let extra = entry_dir.join("extra.tmp");
    fs::write(&extra, b"bad").unwrap();
    assert!(verify_model_entry(&entry_dir, &key)
        .unwrap_err()
        .message
        .contains("unexpected cache entry layout"));
    fs::remove_file(&extra).unwrap();

    // Symlink in entry root fails layout verification.
    let link = entry_dir.join("sym_extra");
    symlink(entry_dir.join("entry.json"), &link).unwrap();
    assert!(verify_model_entry(&entry_dir, &key)
        .unwrap_err()
        .message
        .contains("symlink forbidden"));
    fs::remove_file(&link).unwrap();

    // Invalid UTF-8 in entry.json.sha256 fails.
    let orig_sidecar = fs::read(entry_dir.join("entry.json.sha256")).unwrap();
    fs::write(entry_dir.join("entry.json.sha256"), [0xff, 0xfe]).unwrap();
    assert!(verify_model_entry(&entry_dir, &key)
        .unwrap_err()
        .message
        .contains("not valid UTF-8"));

    // Wrong digest in entry.json.sha256 fails.
    fs::write(entry_dir.join("entry.json.sha256"), valid_hex_key('0')).unwrap();
    assert!(verify_model_entry(&entry_dir, &key)
        .unwrap_err()
        .message
        .contains("digest mismatch"));

    // Malformed entry.json with matching sidecar fails JSON parse.
    let orig_manifest = fs::read(entry_dir.join("entry.json")).unwrap();
    let bad_json = b"{not-json";
    fs::write(entry_dir.join("entry.json"), bad_json).unwrap();
    fs::write(entry_dir.join("entry.json.sha256"), sha256_bytes(bad_json)).unwrap();
    assert!(verify_model_entry(&entry_dir, &key)
        .unwrap_err()
        .message
        .contains("malformed entry.json"));

    // Wrong schema with matching sidecar fails schema check.
    let wrong_schema = serde_json::json!({
        "schema": "wrong/v0",
        "cache_key": key,
        "exit_code": 0,
        "timed_out": false,
        "stdout": "",
        "stderr": "",
        "files": { "Model.olean": sha256_bytes(b"good") }
    });
    let raw_ws = serde_json::to_vec(&wrong_schema).unwrap();
    fs::write(entry_dir.join("entry.json"), &raw_ws).unwrap();
    fs::write(entry_dir.join("entry.json.sha256"), sha256_bytes(&raw_ws)).unwrap();
    assert!(verify_model_entry(&entry_dir, &key)
        .unwrap_err()
        .message
        .contains("unexpected cache entry schema"));

    // Wrong key with matching sidecar fails key check.
    let wrong_key = serde_json::json!({
        "schema": MODEL_CACHE_SCHEMA,
        "cache_key": valid_hex_key('f'),
        "exit_code": 0,
        "timed_out": false,
        "stdout": "",
        "stderr": "",
        "files": { "Model.olean": sha256_bytes(b"good") }
    });
    let raw_wk = serde_json::to_vec(&wrong_key).unwrap();
    fs::write(entry_dir.join("entry.json"), &raw_wk).unwrap();
    fs::write(entry_dir.join("entry.json.sha256"), sha256_bytes(&raw_wk)).unwrap();
    assert!(verify_model_entry(&entry_dir, &key)
        .unwrap_err()
        .message
        .contains("does not match requested key"));

    // Restore valid manifest/sidecar, then inject symlink in payload dir.
    fs::write(entry_dir.join("entry.json"), &orig_manifest).unwrap();
    fs::write(entry_dir.join("entry.json.sha256"), &orig_sidecar).unwrap();
    let payload_dir = entry_dir.join("payload");
    let p_link = payload_dir.join("evil.link");
    symlink(payload_dir.join("Model.olean"), &p_link).unwrap();
    assert!(verify_model_entry(&entry_dir, &key)
        .unwrap_err()
        .message
        .contains("symlink forbidden in cache payload"));
    fs::remove_file(&p_link).unwrap();

    // Tampered payload file content fails sha256 check.
    fs::write(payload_dir.join("Model.olean"), b"tampered").unwrap();
    assert!(verify_model_entry(&entry_dir, &key)
        .unwrap_err()
        .message
        .contains("tampered cached file"));
}

#[test]
fn publish_staging_atomically_handles_rename_failure_without_winner() {
    let tmp = TempDir::new().unwrap();
    let staging = create_staging_dir(tmp.path(), &valid_hex_key('1'), "model").unwrap();
    // Point final_dir under a non-existent parent so fs::rename fails and no winner exists.
    let missing_parent_target = tmp.path().join("no_such_parent").join("entry");
    let err = publish_staging_atomically(staging, &missing_parent_target, "model", 1, |_| Ok(1))
        .unwrap_err();
    assert!(err.message.contains("atomic publish of cache entry"));
}

#[test]
fn cache_report_helpers_and_key_validation_cover_variants() {
    let disabled = CacheReport::disabled();
    assert!(!disabled.enabled);
    assert_eq!(disabled.extract.status, "disabled");

    let na = CacheLayerReport::not_applicable("no model");
    assert_eq!(na.status, "not_applicable");
    assert_eq!(na.detail.as_deref(), Some("no model"));

    let err = CacheIntegrityError::new("extract", "bad");
    assert!(err
        .to_string()
        .contains("cache integrity error (extract): bad"));

    // Invalid cache key hex fails closed.
    let tmp = TempDir::new().unwrap();
    assert!(resolve_existing_entry_dir(tmp.path(), "extract", "short")
        .unwrap_err()
        .message
        .contains("invalid cache key"));
}

#[test]
fn extract_cache_binds_and_verifies_translation_json_schema_and_digest() {
    let tmp = TempDir::new().unwrap();
    let cache_root = tmp.path().join("cache");
    fs::create_dir(&cache_root).unwrap();
    let iso_dir = tmp.path().join("iso_tj");
    let lean_dir = iso_dir.join("proofs/lean");
    fs::create_dir_all(lean_dir.join("Demo/Extraction")).unwrap();
    fs::write(lean_dir.join("Demo/Extraction/Funs.lean"), b"def f := 1\n").unwrap();
    fs::write(lean_dir.join("translation.json"), br#"{"crate":"demo"}"#).unwrap();

    let key = valid_hex_key('9');
    let slots = vec![ExtractCrateSlot {
        slot_id: "target".to_string(),
        package_name: "demo",
        crate_ident: "demo",
        rel_dir: ".",
        isolated_dir: &iso_dir,
    }];
    let stored = store_extract_cache(&cache_root, &key, &slots, &ok_cmd("ok")).unwrap();
    assert_eq!(stored, CacheStoreOutcome::Published { verified_files: 2 });

    let restore_dir = tmp.path().join("restored_tj");
    fs::create_dir(&restore_dir).unwrap();
    let restore_slots = vec![ExtractCrateSlot {
        slot_id: "target".to_string(),
        package_name: "demo",
        crate_ident: "demo",
        rel_dir: ".",
        isolated_dir: &restore_dir,
    }];
    let hit = lookup_extract_cache(&cache_root, &key, &restore_slots).unwrap();
    assert!(matches!(hit, ExtractCacheLookup::Hit(r) if r.verified_files == 2));
    assert!(restore_dir.join("proofs/lean/translation.json").is_file());

    // Tampering schema version in entry.json fails closed.
    let entry_dir = cache_root.join("extract/v1").join(&key);
    let mut manifest: ExtractCacheManifest =
        serde_json::from_slice(&fs::read(entry_dir.join("entry.json")).unwrap()).unwrap();
    manifest.translation_json_schema_version = "wrong/v99".to_string();
    let raw = serde_json::to_vec(&manifest).unwrap();
    fs::write(entry_dir.join("entry.json"), &raw).unwrap();
    fs::write(entry_dir.join("entry.json.sha256"), sha256_bytes(&raw)).unwrap();
    assert!(lookup_extract_cache(&cache_root, &key, &restore_slots)
        .unwrap_err()
        .message
        .contains("translation_json_schema_version"));

    // Tampering translation_json_sha256 metadata disagrees with payload and fails closed.
    manifest.translation_json_schema_version =
        crate::callsite::TRANSLATION_JSON_SCHEMA_VERSION.to_string();
    manifest
        .translation_json_sha256
        .insert("target".to_string(), valid_hex_key('0'));
    let raw2 = serde_json::to_vec(&manifest).unwrap();
    fs::write(entry_dir.join("entry.json"), &raw2).unwrap();
    fs::write(entry_dir.join("entry.json.sha256"), sha256_bytes(&raw2)).unwrap();
    assert!(lookup_extract_cache(&cache_root, &key, &restore_slots)
        .unwrap_err()
        .message
        .contains("translation_json_sha256"));
}
