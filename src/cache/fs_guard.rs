use super::*;

pub(super) fn check_canonical_overlap_labeled(
    canon_cache: &Path,
    forbidden_root: &Path,
    label: &str,
) -> Result<(), CacheIntegrityError> {
    let canon_forbidden = resolve_forbidden_root_projected(forbidden_root, label)?;
    if canon_cache.starts_with(&canon_forbidden) || canon_forbidden.starts_with(canon_cache) {
        return Err(CacheIntegrityError::new(
            "root",
            format!(
                "cache directory {} overlaps with {label} {} (configure --cache-dir outside protected workspace/runtime trees)",
                canon_cache.display(),
                canon_forbidden.display()
            ),
        ));
    }
    Ok(())
}

pub(super) fn canonicalize_projected_path(
    existing: &Path,
    missing: &[OsString],
    label: &str,
) -> Result<PathBuf, CacheIntegrityError> {
    let mut projected = fs::canonicalize(existing).map_err(|e| {
        CacheIntegrityError::new(
            "root",
            format!("failed to canonicalize {label} {}: {e}", existing.display()),
        )
    })?;
    for seg in missing {
        projected.push(seg);
    }
    Ok(projected)
}

pub(super) fn resolve_forbidden_root_projected(
    forbidden_root: &Path,
    label: &str,
) -> Result<PathBuf, CacheIntegrityError> {
    if let Ok(canon) = fs::canonicalize(forbidden_root) {
        return Ok(canon);
    }
    let abs = absolutize_cache_root(forbidden_root)?;
    let (existing, missing) = project_cache_root_before_create(&abs).map_err(|e| {
        CacheIntegrityError::new(
            "root",
            format!(
                "failed to resolve {label} {} for cache overlap check: {}",
                forbidden_root.display(),
                e.message
            ),
        )
    })?;
    let ancestor_label = format!("{label} ancestor");
    canonicalize_projected_path(&existing, &missing, &ancestor_label)
}

pub(super) fn absolutize_cache_root(cache_root: &Path) -> Result<PathBuf, CacheIntegrityError> {
    if cache_root.is_absolute() {
        return Ok(cache_root.to_path_buf());
    }
    let cwd = std::env::current_dir().map_err(|e| {
        CacheIntegrityError::new("root", format!("failed to resolve current directory: {e}"))
    })?;
    Ok(cwd.join(cache_root))
}

pub(super) fn project_cache_root_before_create(
    abs_root: &Path,
) -> Result<(PathBuf, Vec<OsString>), CacheIntegrityError> {
    let mut existing = PathBuf::new();
    let mut missing: Vec<OsString> = Vec::new();
    let mut in_missing_tail = false;

    for comp in abs_root.components() {
        apply_cache_path_component(
            abs_root,
            comp,
            &mut existing,
            &mut missing,
            &mut in_missing_tail,
        )?;
    }
    if existing.as_os_str().is_empty() {
        return Err(CacheIntegrityError::new(
            "root",
            format!("no existing ancestor for cache path {}", abs_root.display()),
        ));
    }
    Ok((existing, missing))
}

fn apply_cache_path_component(
    abs_root: &Path,
    comp: Component<'_>,
    existing: &mut PathBuf,
    missing: &mut Vec<OsString>,
    in_missing_tail: &mut bool,
) -> Result<(), CacheIntegrityError> {
    match comp {
        Component::Prefix(p) => existing.push(p.as_os_str()),
        Component::RootDir => existing.push(Component::RootDir.as_os_str()),
        Component::CurDir => {}
        Component::ParentDir => apply_parent_dir_component(abs_root, existing, *in_missing_tail)?,
        Component::Normal(seg) => {
            apply_normal_component(seg, existing, missing, in_missing_tail)?;
        }
    }
    Ok(())
}

fn apply_parent_dir_component(
    abs_root: &Path,
    existing: &mut PathBuf,
    in_missing_tail: bool,
) -> Result<(), CacheIntegrityError> {
    if in_missing_tail {
        return Err(CacheIntegrityError::new(
            "root",
            format!(
                "refusing `..` across non-existent directory in cache path {}",
                abs_root.display()
            ),
        ));
    }
    if !existing.pop() {
        return Err(CacheIntegrityError::new(
            "root",
            format!(
                "cache directory path {} escapes filesystem root",
                abs_root.display()
            ),
        ));
    }
    Ok(())
}

fn apply_normal_component(
    seg: &OsStr,
    existing: &mut PathBuf,
    missing: &mut Vec<OsString>,
    in_missing_tail: &mut bool,
) -> Result<(), CacheIntegrityError> {
    if *in_missing_tail {
        missing.push(seg.to_os_string());
        return Ok(());
    }
    let next = existing.join(seg);
    if probe_existing_cache_dir_component(&next)? {
        *existing = next;
    } else {
        *in_missing_tail = true;
        missing.push(seg.to_os_string());
    }
    Ok(())
}

pub(super) fn probe_existing_cache_dir_component(path: &Path) -> Result<bool, CacheIntegrityError> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(CacheIntegrityError::new(
                    "root",
                    format!(
                        "refusing symlink in cache directory path {}",
                        path.display()
                    ),
                ));
            }
            if !meta.file_type().is_dir() {
                return Err(CacheIntegrityError::new(
                    "root",
                    format!(
                        "cache path component {} exists and is not a directory",
                        path.display()
                    ),
                ));
            }
            Ok(true)
        }
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(false),
        Err(e) => Err(CacheIntegrityError::new(
            "root",
            format!("failed to inspect cache path {}: {e}", path.display()),
        )),
    }
}

pub(super) fn create_missing_dirs_no_symlinks(
    existing_prefix: &Path,
    missing_suffix: &[OsString],
) -> Result<(), CacheIntegrityError> {
    let mut cur = existing_prefix.to_path_buf();
    for seg in missing_suffix {
        cur.push(seg);
        match fs::create_dir(&cur) {
            Ok(()) => {}
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
            Err(e) => {
                return Err(CacheIntegrityError::new(
                    "root",
                    format!("failed to create cache directory {}: {e}", cur.display()),
                ));
            }
        }
        ensure_real_directory(&cur, "root", false)?;
    }
    Ok(())
}

pub(super) fn check_canonical_overlap(
    canon_cache: &Path,
    runtime_bundle_root: Option<&Path>,
) -> Result<(), CacheIntegrityError> {
    let Some(rt_root) = runtime_bundle_root else {
        return Ok(());
    };
    let canon_rt = fs::canonicalize(rt_root).map_err(|e| {
        CacheIntegrityError::new(
            "root",
            format!(
                "failed to canonicalize frozen runtime bundle {} for overlap check: {e}",
                rt_root.display()
            ),
        )
    })?;
    if canon_cache.starts_with(&canon_rt) || canon_rt.starts_with(canon_cache) {
        return Err(CacheIntegrityError::new(
            "root",
            format!(
                "cache directory {} overlaps with read-only frozen runtime bundle {}",
                canon_cache.display(),
                canon_rt.display()
            ),
        ));
    }
    Ok(())
}

pub fn lookup_extract_cache(
    cache_root: &Path,
    key: &str,
    slots: &[ExtractCrateSlot<'_>],
) -> Result<ExtractCacheLookup, CacheIntegrityError> {
    let started = Instant::now();
    let Some(entry_dir) = resolve_existing_entry_dir(cache_root, "extract", key)? else {
        return Ok(ExtractCacheLookup::Miss);
    };
    let expected_crates = slots_to_meta(slots);
    let (manifest, verified_payloads) = verify_extract_entry(&entry_dir, key, &expected_crates)?;
    let slot_map: BTreeMap<&str, &Path> = slots
        .iter()
        .map(|s| (s.slot_id.as_str(), s.isolated_dir))
        .collect();
    let staged_writes = map_extract_restore_paths(&verified_payloads, &slot_map)?;
    write_restored_files(&staged_writes, "extract")?;

    Ok(ExtractCacheLookup::Hit(RestoredExtractCache {
        extract_output: CommandOutput {
            exit_code: manifest.exit_code,
            stdout: manifest.stdout,
            stderr: manifest.stderr,
            timed_out: false,
        },
        verified_files: verified_payloads.len(),
        elapsed_ms: started.elapsed().as_millis() as u64,
    }))
}

pub fn store_extract_cache(
    cache_root: &Path,
    key: &str,
    slots: &[ExtractCrateSlot<'_>],
    extract_output: &CommandOutput,
) -> Result<CacheStoreOutcome, CacheIntegrityError> {
    if extract_output.timed_out || extract_output.exit_code != 0 {
        return Ok(CacheStoreOutcome::Skipped);
    }
    validate_cache_key_hex(key, "extract")?;
    let (base_dir, staging_root) = prepare_layer_dirs(cache_root, "extract")?;
    let staging = create_staging_dir(&staging_root, key, "extract")?;
    let files = stage_extract_slots(slots, staging.path())?;
    let aeneas_version = extract_staged_aeneas_version(staging.path(), &files)?;
    let expected_crates = slots_to_meta(slots);
    let manifest = build_extract_manifest(
        key,
        &expected_crates,
        extract_output,
        &files,
        aeneas_version,
    );
    write_manifest_and_sidecar(staging.path(), &manifest, "extract")?;
    let final_dir = base_dir.join(key);
    publish_staging_atomically(staging, &final_dir, "extract", files.len(), |winner_dir| {
        verify_extract_entry(winner_dir, key, &expected_crates).map(|(_, p)| p.len())
    })
}

fn stage_extract_slots(
    slots: &[ExtractCrateSlot<'_>],
    staging_path: &Path,
) -> Result<BTreeMap<String, String>, CacheIntegrityError> {
    let payload_root = staging_path.join(ENTRY_PAYLOAD_DIR);
    fs::create_dir_all(&payload_root).map_err(|e| {
        CacheIntegrityError::new("extract", format!("create staging payload dir: {e}"))
    })?;
    let mut files = BTreeMap::new();
    for slot in slots {
        let lean_src = slot.isolated_dir.join("proofs").join("lean");
        if lean_src.is_dir() {
            let slot_dst = payload_root.join(&slot.slot_id);
            copy_dir_and_hash(
                &lean_src,
                &lean_src,
                &slot_dst,
                &slot.slot_id,
                "extract",
                &mut files,
            )?;
        }
    }
    Ok(files)
}

fn build_extract_manifest(
    key: &str,
    expected_crates: &[CachedCrateMeta],
    extract_output: &CommandOutput,
    files: &BTreeMap<String, String>,
    aeneas_version: Option<String>,
) -> ExtractCacheManifest {
    let translation_json_sha256 = collect_translation_json_digests(files);
    ExtractCacheManifest {
        schema: EXTRACT_CACHE_SCHEMA.to_string(),
        cache_key: key.to_string(),
        crates: expected_crates.to_vec(),
        exit_code: extract_output.exit_code,
        timed_out: false,
        stdout: extract_output.stdout.clone(),
        stderr: extract_output.stderr.clone(),
        files: files.clone(),
        translation_json_schema_version: TRANSLATION_JSON_SCHEMA_VERSION.to_string(),
        translation_json_sha256,
        aeneas_version,
    }
}

fn is_translation_json_payload_rel(rel: &str) -> bool {
    rel.split_once('/')
        .is_some_and(|(_, sub)| is_translation_json_subpath(sub))
}

fn extract_aeneas_version_from_bytes(
    rel: &str,
    bytes: &[u8],
) -> Result<String, CacheIntegrityError> {
    let val: serde_json::Value = serde_json::from_slice(bytes).map_err(|e| {
        CacheIntegrityError::new(
            "extract",
            format!("cached `{rel}` is not valid JSON while reading aeneas_version: {e}"),
        )
    })?;
    val.get("aeneas_version")
        .and_then(serde_json::Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .ok_or_else(|| {
            CacheIntegrityError::new(
                "extract",
                format!("cached `{rel}` is missing a non-empty `aeneas_version` field"),
            )
        })
}

fn extract_staged_aeneas_version(
    staging_path: &Path,
    files: &BTreeMap<String, String>,
) -> Result<Option<String>, CacheIntegrityError> {
    let payload_root = staging_path.join(ENTRY_PAYLOAD_DIR);
    let mut detected: Option<String> = None;
    for rel in files.keys() {
        if !is_translation_json_payload_rel(rel) {
            continue;
        }
        let bytes = fs::read(payload_root.join(rel)).map_err(|e| {
            CacheIntegrityError::new(
                "extract",
                format!("read staged `{rel}` for aeneas_version: {e}"),
            )
        })?;
        let ver = extract_aeneas_version_from_bytes(rel, &bytes)?;
        if let Some(ref prev) = detected {
            if prev != &ver {
                return Err(CacheIntegrityError::new(
                    "extract",
                    format!(
                        "inconsistent `aeneas_version` across translation.json files: `{prev}` vs `{ver}`"
                    ),
                ));
            }
        } else {
            detected = Some(ver);
        }
    }
    Ok(detected)
}

fn collect_translation_json_digests(files: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for (rel, sha) in files {
        if let Some((slot, sub)) = rel.split_once('/') {
            if is_translation_json_subpath(sub) {
                map.insert(slot.to_string(), sha.clone());
            }
        }
    }
    map
}

fn is_translation_json_subpath(sub_rel: &str) -> bool {
    sub_rel == "translation.json" || sub_rel.ends_with("/translation.json")
}

pub fn lookup_model_cache(
    cache_root: &Path,
    key: &str,
    out_dir: &Path,
) -> Result<ModelCacheLookup, CacheIntegrityError> {
    let started = Instant::now();
    let Some(entry_dir) = resolve_existing_entry_dir(cache_root, "model", key)? else {
        return Ok(ModelCacheLookup::Miss);
    };
    let (manifest, verified_payloads) = verify_model_entry(&entry_dir, key)?;
    let staged_writes: Vec<(PathBuf, Vec<u8>)> = verified_payloads
        .into_iter()
        .map(|(rel, bytes)| (out_dir.join(rel), bytes))
        .collect();
    let count = staged_writes.len();
    write_restored_files(&staged_writes, "model")?;

    Ok(ModelCacheLookup::Hit(RestoredModelCache {
        output: CommandOutput {
            exit_code: manifest.exit_code,
            stdout: manifest.stdout,
            stderr: manifest.stderr,
            timed_out: false,
        },
        verified_files: count,
        elapsed_ms: started.elapsed().as_millis() as u64,
    }))
}

pub fn store_model_cache(
    cache_root: &Path,
    key: &str,
    out_dir: &Path,
    model_output: &CommandOutput,
) -> Result<CacheStoreOutcome, CacheIntegrityError> {
    if model_output.timed_out || model_output.exit_code != 0 {
        return Ok(CacheStoreOutcome::Skipped);
    }
    validate_cache_key_hex(key, "model")?;
    let (base_dir, staging_root) = prepare_layer_dirs(cache_root, "model")?;
    let staging = create_staging_dir(&staging_root, key, "model")?;
    let files = stage_model_payload(out_dir, staging.path())?;
    let manifest = build_model_manifest(key, model_output, &files);
    write_manifest_and_sidecar(staging.path(), &manifest, "model")?;
    let final_dir = base_dir.join(key);
    publish_staging_atomically(staging, &final_dir, "model", files.len(), |winner_dir| {
        verify_model_entry(winner_dir, key).map(|(_, p)| p.len())
    })
}

fn stage_model_payload(
    out_dir: &Path,
    staging_path: &Path,
) -> Result<BTreeMap<String, String>, CacheIntegrityError> {
    let payload_root = staging_path.join(ENTRY_PAYLOAD_DIR);
    fs::create_dir_all(&payload_root).map_err(|e| {
        CacheIntegrityError::new("model", format!("create model staging payload dir: {e}"))
    })?;
    let files = copy_model_outputs_and_hash(out_dir, &payload_root)?;
    if !files.contains_key("Model.olean") {
        return Err(CacheIntegrityError::new(
            "model",
            "compiled Model output directory missing `Model.olean`",
        ));
    }
    Ok(files)
}

fn build_model_manifest(
    key: &str,
    model_output: &CommandOutput,
    files: &BTreeMap<String, String>,
) -> ModelCacheManifest {
    ModelCacheManifest {
        schema: MODEL_CACHE_SCHEMA.to_string(),
        cache_key: key.to_string(),
        exit_code: model_output.exit_code,
        timed_out: false,
        stdout: model_output.stdout.clone(),
        stderr: model_output.stderr.clone(),
        files: files.clone(),
    }
}

pub(super) fn is_allowed_model_artifact_rel(rel: &str) -> bool {
    !rel.contains('/') && rel.starts_with("Model.") && rel.len() > "Model.".len()
}

pub(super) fn is_allowed_extract_artifact_subpath(sub_rel: &str) -> bool {
    sub_rel.ends_with(".lean") || sub_rel.ends_with(".llbc") || is_translation_json_subpath(sub_rel)
}

pub(super) fn validate_extract_payload_rel<'a>(
    rel: &'a str,
    allowed_slots: &BTreeSet<&str>,
) -> Result<(&'a str, &'a str), CacheIntegrityError> {
    validate_rel_cache_path(rel, "extract")?;
    let Some((slot_id, sub_rel)) = rel.split_once('/') else {
        return Err(CacheIntegrityError::new(
            "extract",
            format!("invalid extract payload path `{rel}` (missing crate slot prefix)"),
        ));
    };
    if !allowed_slots.contains(slot_id) {
        return Err(CacheIntegrityError::new(
            "extract",
            format!("unknown crate slot `{slot_id}` in cached extract payload `{rel}`"),
        ));
    }
    validate_rel_cache_path(sub_rel, "extract")?;
    if !is_allowed_extract_artifact_subpath(sub_rel) {
        return Err(CacheIntegrityError::new(
            "extract",
            format!(
                "disallowed extract artifact `{rel}` (only `.lean`, `.llbc`, and `translation.json` files are permitted)"
            ),
        ));
    }
    Ok((slot_id, sub_rel))
}

pub(super) type PayloadEntries = Vec<(String, Vec<u8>)>;

pub(super) fn verify_extract_entry(
    entry_dir: &Path,
    key: &str,
    expected_crates: &[CachedCrateMeta],
) -> Result<(ExtractCacheManifest, PayloadEntries), CacheIntegrityError> {
    let manifest: ExtractCacheManifest = read_and_verify_manifest(
        entry_dir,
        "extract",
        key,
        EXTRACT_CACHE_SCHEMA,
        |m: &ExtractCacheManifest| (&m.schema, &m.cache_key),
    )?;
    validate_extract_manifest_meta(&manifest, expected_crates)?;
    let verified_payloads = verify_and_read_payload_files(entry_dir, "extract", &manifest.files)?;
    verify_manifest_translation_binding(&manifest, &verified_payloads)?;
    Ok((manifest, verified_payloads))
}

fn validate_extract_manifest_meta(
    manifest: &ExtractCacheManifest,
    expected_crates: &[CachedCrateMeta],
) -> Result<(), CacheIntegrityError> {
    if manifest.exit_code != 0 || manifest.timed_out {
        return Err(CacheIntegrityError::new(
            "extract",
            "cached extract entry recorded non-zero exit or timeout",
        ));
    }
    if manifest.crates != expected_crates {
        return Err(CacheIntegrityError::new(
            "extract",
            "cached extract entry crate slot metadata does not match workspace closure",
        ));
    }
    let allowed_slots: BTreeSet<&str> =
        expected_crates.iter().map(|c| c.slot_id.as_str()).collect();
    for rel in manifest.files.keys() {
        validate_extract_payload_rel(rel, &allowed_slots)?;
    }
    Ok(())
}

fn verify_manifest_translation_binding(
    manifest: &ExtractCacheManifest,
    verified_payloads: &PayloadEntries,
) -> Result<(), CacheIntegrityError> {
    if manifest.translation_json_schema_version != TRANSLATION_JSON_SCHEMA_VERSION {
        return Err(CacheIntegrityError::new(
            "extract",
            format!(
                "cached extract entry translation_json_schema_version `{}` != `{TRANSLATION_JSON_SCHEMA_VERSION}`",
                manifest.translation_json_schema_version
            ),
        ));
    }
    let actual_digests = collect_translation_json_digests(&manifest.files);
    if manifest.translation_json_sha256 != actual_digests {
        return Err(CacheIntegrityError::new(
            "extract",
            "cached extract entry translation_json_sha256 metadata disagrees with payload files",
        ));
    }
    verify_manifest_aeneas_version(manifest, &actual_digests, verified_payloads)
}

fn verify_manifest_aeneas_version(
    manifest: &ExtractCacheManifest,
    actual_digests: &BTreeMap<String, String>,
    verified_payloads: &PayloadEntries,
) -> Result<(), CacheIntegrityError> {
    if actual_digests.is_empty() {
        if manifest.aeneas_version.is_some() {
            return Err(CacheIntegrityError::new(
                "extract",
                "cached extract entry records aeneas_version without any translation.json payload",
            ));
        }
        return Ok(());
    }
    let Some(ver) = manifest
        .aeneas_version
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
    else {
        return Err(CacheIntegrityError::new(
            "extract",
            "cached extract entry contains translation.json but is missing aeneas_version",
        ));
    };
    verify_payload_aeneas_versions(ver, verified_payloads)
}

fn verify_payload_aeneas_versions(
    expected_ver: &str,
    verified_payloads: &PayloadEntries,
) -> Result<(), CacheIntegrityError> {
    for (rel, bytes) in verified_payloads {
        if !is_translation_json_payload_rel(rel) {
            continue;
        }
        let actual = extract_aeneas_version_from_bytes(rel, bytes)?;
        if actual != expected_ver {
            return Err(CacheIntegrityError::new(
                "extract",
                format!(
                    "cached `{rel}` aeneas_version `{actual}` disagrees with manifest aeneas_version `{expected_ver}`"
                ),
            ));
        }
    }
    Ok(())
}

pub(super) fn verify_model_entry(
    entry_dir: &Path,
    key: &str,
) -> Result<(ModelCacheManifest, PayloadEntries), CacheIntegrityError> {
    let manifest: ModelCacheManifest = read_and_verify_manifest(
        entry_dir,
        "model",
        key,
        MODEL_CACHE_SCHEMA,
        |m: &ModelCacheManifest| (&m.schema, &m.cache_key),
    )?;
    if manifest.exit_code != 0 || manifest.timed_out {
        return Err(CacheIntegrityError::new(
            "model",
            "cached model entry recorded non-zero exit or timeout",
        ));
    }
    if !manifest.files.contains_key("Model.olean") {
        return Err(CacheIntegrityError::new(
            "model",
            "cached model entry missing required `Model.olean` artifact",
        ));
    }
    for rel in manifest.files.keys() {
        validate_rel_cache_path(rel, "model")?;
        if !is_allowed_model_artifact_rel(rel) {
            return Err(CacheIntegrityError::new(
                "model",
                format!("disallowed model cache artifact `{rel}` (only `Model.*` files permitted)"),
            ));
        }
    }
    let verified_payloads = verify_and_read_payload_files(entry_dir, "model", &manifest.files)?;
    Ok((manifest, verified_payloads))
}

pub(super) fn copy_model_outputs_and_hash(
    out_dir: &Path,
    payload_root: &Path,
) -> Result<BTreeMap<String, String>, CacheIntegrityError> {
    let mut files = BTreeMap::new();
    let entries = fs::read_dir(out_dir).map_err(|e| {
        CacheIntegrityError::new(
            "model",
            format!("read model out_dir {}: {e}", out_dir.display()),
        )
    })?;
    for entry in entries {
        let entry = entry.map_err(|e| {
            CacheIntegrityError::new("model", format!("read model out_dir entry: {e}"))
        })?;
        stage_model_output_entry(&entry, payload_root, &mut files)?;
    }
    Ok(files)
}

fn stage_model_output_entry(
    entry: &fs::DirEntry,
    payload_root: &Path,
    files: &mut BTreeMap<String, String>,
) -> Result<(), CacheIntegrityError> {
    let name = os_name_strict(entry.file_name().as_os_str(), "model")?;
    if !is_allowed_model_artifact_rel(&name) {
        return Ok(());
    }
    let src = entry.path();
    let bytes = read_regular_model_artifact(&src)?;
    fs::write(payload_root.join(&name), &bytes)
        .map_err(|e| CacheIntegrityError::new("model", format!("stage {}: {e}", name)))?;
    if files.insert(name.clone(), sha256_bytes(&bytes)).is_some() {
        return Err(CacheIntegrityError::new(
            "model",
            format!("duplicate model artifact key `{name}`"),
        ));
    }
    Ok(())
}

fn read_regular_model_artifact(src: &Path) -> Result<Vec<u8>, CacheIntegrityError> {
    let meta = fs::symlink_metadata(src)
        .map_err(|e| CacheIntegrityError::new("model", format!("stat {}: {e}", src.display())))?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(CacheIntegrityError::new(
            "model",
            format!("unexpected non-regular model artifact {}", src.display()),
        ));
    }
    fs::read(src)
        .map_err(|e| CacheIntegrityError::new("model", format!("read {}: {e}", src.display())))
}

pub(super) fn slots_to_meta(slots: &[ExtractCrateSlot<'_>]) -> Vec<CachedCrateMeta> {
    slots
        .iter()
        .map(|s| CachedCrateMeta {
            slot_id: s.slot_id.clone(),
            package_name: s.package_name.to_string(),
            crate_ident: s.crate_ident.to_string(),
            rel_dir: s.rel_dir.to_string(),
        })
        .collect()
}

pub(super) fn map_extract_restore_paths(
    verified_payloads: &[(String, Vec<u8>)],
    slot_map: &BTreeMap<&str, &Path>,
) -> Result<Vec<(PathBuf, Vec<u8>)>, CacheIntegrityError> {
    let mut out = Vec::with_capacity(verified_payloads.len());
    for (rel, bytes) in verified_payloads {
        let Some((slot_id, sub_rel)) = rel.split_once('/') else {
            return Err(CacheIntegrityError::new(
                "extract",
                format!("invalid extract payload path `{rel}` (missing crate slot prefix)"),
            ));
        };
        let Some(iso_dir) = slot_map.get(slot_id) else {
            return Err(CacheIntegrityError::new(
                "extract",
                format!("unknown crate slot `{slot_id}` in cached extract payload `{rel}`"),
            ));
        };
        validate_rel_cache_path(sub_rel, "extract")?;
        out.push((
            iso_dir.join("proofs").join("lean").join(sub_rel),
            bytes.clone(),
        ));
    }
    Ok(out)
}
