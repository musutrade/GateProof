use super::*;

pub(super) fn write_restored_files(
    writes: &[(PathBuf, Vec<u8>)],
    layer: &'static str,
) -> Result<(), CacheIntegrityError> {
    for (dst, bytes) in writes {
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent).map_err(|e| {
                CacheIntegrityError::new(
                    layer,
                    format!("create restore dir {}: {e}", parent.display()),
                )
            })?;
        }
        fs::write(dst, bytes).map_err(|e| {
            CacheIntegrityError::new(layer, format!("write restored {}: {e}", dst.display()))
        })?;
    }
    Ok(())
}

pub(super) fn prepare_layer_dirs(
    cache_root: &Path,
    layer: &'static str,
) -> Result<(PathBuf, PathBuf), CacheIntegrityError> {
    ensure_real_directory(cache_root, layer, false)?;
    let layer_dir = cache_root.join(layer);
    ensure_real_directory(&layer_dir, layer, true)?;
    let v1_dir = layer_dir.join("v1");
    ensure_real_directory(&v1_dir, layer, true)?;
    let staging_dir = v1_dir.join(STAGING_DIR_NAME);
    ensure_real_directory(&staging_dir, layer, true)?;
    Ok((v1_dir, staging_dir))
}

pub(super) fn create_staging_dir(
    staging_root: &Path,
    key: &str,
    layer: &'static str,
) -> Result<tempfile::TempDir, CacheIntegrityError> {
    let prefix = format!("{}-", &key[..key.len().min(16)]);
    tempfile::Builder::new()
        .prefix(&prefix)
        .tempdir_in(staging_root)
        .map_err(|e| {
            CacheIntegrityError::new(
                layer,
                format!(
                    "create unique staging dir in {}: {e}",
                    staging_root.display()
                ),
            )
        })
}

pub(super) fn resolve_existing_entry_dir(
    cache_root: &Path,
    layer: &'static str,
    key: &str,
) -> Result<Option<PathBuf>, CacheIntegrityError> {
    validate_cache_key_hex(key, layer)?;
    ensure_real_directory(cache_root, layer, false)?;
    let layer_dir = cache_root.join(layer);
    if !check_existing_dir_no_symlink(&layer_dir, layer)? {
        return Ok(None);
    }
    let v1_dir = layer_dir.join("v1");
    if !check_existing_dir_no_symlink(&v1_dir, layer)? {
        return Ok(None);
    }
    let entry_dir = v1_dir.join(key);
    if !check_existing_dir_no_symlink(&entry_dir, layer)? {
        return Ok(None);
    }
    Ok(Some(entry_dir))
}

pub(super) fn validate_cache_key_hex(
    key: &str,
    layer: &'static str,
) -> Result<(), CacheIntegrityError> {
    if key.len() != 64 || !key.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(CacheIntegrityError::new(
            layer,
            format!("invalid cache key `{key}` (expected 64 lowercase hex chars)"),
        ));
    }
    Ok(())
}

fn validate_dir_metadata(
    meta: &fs::Metadata,
    path: &Path,
    layer: &'static str,
) -> Result<(), CacheIntegrityError> {
    if meta.file_type().is_symlink() {
        return Err(CacheIntegrityError::new(
            layer,
            format!("refusing symlink in cache path {}", path.display()),
        ));
    }
    if !meta.file_type().is_dir() {
        return Err(CacheIntegrityError::new(
            layer,
            format!(
                "cache path {} exists and is not a directory",
                path.display()
            ),
        ));
    }
    Ok(())
}

pub(super) fn check_existing_dir_no_symlink(
    path: &Path,
    layer: &'static str,
) -> Result<bool, CacheIntegrityError> {
    match fs::symlink_metadata(path) {
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(false),
        Err(e) => Err(CacheIntegrityError::new(
            layer,
            format!("failed to stat {}: {e}", path.display()),
        )),
        Ok(meta) => {
            validate_dir_metadata(&meta, path, layer)?;
            Ok(true)
        }
    }
}

pub(super) fn ensure_real_directory(
    path: &Path,
    layer: &'static str,
    create: bool,
) -> Result<(), CacheIntegrityError> {
    match fs::symlink_metadata(path) {
        Ok(meta) => validate_dir_metadata(&meta, path, layer),
        Err(e) if e.kind() == ErrorKind::NotFound && create => {
            create_and_verify_real_dir(path, layer)
        }
        Err(e) => Err(CacheIntegrityError::new(
            layer,
            format!("cache directory {} unavailable: {e}", path.display()),
        )),
    }
}

fn create_and_verify_real_dir(path: &Path, layer: &'static str) -> Result<(), CacheIntegrityError> {
    fs::create_dir_all(path).map_err(|err| {
        CacheIntegrityError::new(
            layer,
            format!("failed to create cache directory {}: {err}", path.display()),
        )
    })?;
    ensure_real_directory(path, layer, false)
}

pub(super) fn read_and_verify_manifest<T, F>(
    entry_dir: &Path,
    layer: &'static str,
    expected_key: &str,
    expected_schema: &str,
    extract_header: F,
) -> Result<T, CacheIntegrityError>
where
    T: for<'de> Deserialize<'de>,
    F: FnOnce(&T) -> (&str, &str),
{
    verify_entry_root_layout(entry_dir, layer)?;
    let manifest_bytes = read_verified_manifest_bytes(entry_dir, layer)?;
    let parsed: T = serde_json::from_slice(&manifest_bytes).map_err(|e| {
        CacheIntegrityError::new(
            layer,
            format!("malformed entry.json in {}: {e}", entry_dir.display()),
        )
    })?;
    let (schema, key) = extract_header(&parsed);
    validate_manifest_header(schema, key, expected_schema, expected_key, layer)?;
    Ok(parsed)
}

fn read_verified_manifest_bytes(
    entry_dir: &Path,
    layer: &'static str,
) -> Result<Vec<u8>, CacheIntegrityError> {
    let manifest_bytes = read_regular_file(&entry_dir.join(ENTRY_MANIFEST_NAME), layer)?;
    let sidecar_bytes = read_regular_file(&entry_dir.join(ENTRY_SIDECAR_NAME), layer)?;
    let sidecar_sha = std::str::from_utf8(&sidecar_bytes)
        .map_err(|_| CacheIntegrityError::new(layer, "entry.json.sha256 is not valid UTF-8"))?
        .trim();
    let actual_sha = sha256_bytes(&manifest_bytes);
    if actual_sha != sidecar_sha {
        return Err(CacheIntegrityError::new(
            layer,
            format!(
                "entry.json digest mismatch in {} (expected {sidecar_sha}, actual {actual_sha})",
                entry_dir.display()
            ),
        ));
    }
    Ok(manifest_bytes)
}

fn validate_manifest_header(
    schema: &str,
    key: &str,
    expected_schema: &str,
    expected_key: &str,
    layer: &'static str,
) -> Result<(), CacheIntegrityError> {
    if schema != expected_schema {
        return Err(CacheIntegrityError::new(
            layer,
            format!("unexpected cache entry schema `{schema}` (expected `{expected_schema}`)"),
        ));
    }
    if key != expected_key {
        return Err(CacheIntegrityError::new(
            layer,
            format!("cache entry key `{key}` does not match requested key `{expected_key}`"),
        ));
    }
    Ok(())
}

pub(super) fn verify_entry_root_layout(
    entry_dir: &Path,
    layer: &'static str,
) -> Result<(), CacheIntegrityError> {
    let mut names = BTreeSet::new();
    let entries = fs::read_dir(entry_dir).map_err(|e| {
        CacheIntegrityError::new(
            layer,
            format!("failed to read cache entry {}: {e}", entry_dir.display()),
        )
    })?;
    for entry in entries {
        let entry = entry.map_err(|e| {
            CacheIntegrityError::new(layer, format!("failed to inspect cache entry child: {e}"))
        })?;
        record_entry_root_child(&entry, layer, &mut names)?;
    }
    let expected: BTreeSet<String> = [ENTRY_MANIFEST_NAME, ENTRY_SIDECAR_NAME, ENTRY_PAYLOAD_DIR]
        .into_iter()
        .map(str::to_string)
        .collect();
    if names != expected {
        return Err(CacheIntegrityError::new(
            layer,
            format!(
                "unexpected cache entry layout in {} (found {:?}, expected {:?})",
                entry_dir.display(),
                names,
                expected
            ),
        ));
    }
    Ok(())
}

fn record_entry_root_child(
    entry: &fs::DirEntry,
    layer: &'static str,
    names: &mut BTreeSet<String>,
) -> Result<(), CacheIntegrityError> {
    let name = os_name_strict(entry.file_name().as_os_str(), layer)?;
    let meta = fs::symlink_metadata(entry.path()).map_err(|e| {
        CacheIntegrityError::new(layer, format!("stat {}: {e}", entry.path().display()))
    })?;
    if meta.file_type().is_symlink() {
        return Err(CacheIntegrityError::new(
            layer,
            format!(
                "symlink forbidden in cache entry: {}",
                entry.path().display()
            ),
        ));
    }
    if !names.insert(name.clone()) {
        return Err(CacheIntegrityError::new(
            layer,
            format!("duplicate entry root name `{name}` in cache entry"),
        ));
    }
    Ok(())
}

pub(super) fn verify_and_read_payload_files(
    entry_dir: &Path,
    layer: &'static str,
    expected_files: &BTreeMap<String, String>,
) -> Result<Vec<(String, Vec<u8>)>, CacheIntegrityError> {
    let payload_dir = entry_dir.join(ENTRY_PAYLOAD_DIR);
    if !check_existing_dir_no_symlink(&payload_dir, layer)? {
        return Err(CacheIntegrityError::new(
            layer,
            format!("missing payload directory in {}", entry_dir.display()),
        ));
    }
    let mut actual_rel_paths = BTreeSet::new();
    collect_regular_rel_paths(&payload_dir, &payload_dir, layer, &mut actual_rel_paths)?;
    let expected_rel_paths: BTreeSet<String> = expected_files.keys().cloned().collect();
    if actual_rel_paths != expected_rel_paths {
        return Err(CacheIntegrityError::new(
            layer,
            format!(
                "cached payload file set mismatch in {} (actual {} files, manifest {} files)",
                entry_dir.display(),
                actual_rel_paths.len(),
                expected_rel_paths.len()
            ),
        ));
    }
    let mut out = Vec::with_capacity(expected_files.len());
    for (rel, expected_sha) in expected_files {
        validate_rel_cache_path(rel, layer)?;
        let file_path = payload_dir.join(rel);
        let bytes = read_regular_file(&file_path, layer)?;
        let actual_sha = sha256_bytes(&bytes);
        if &actual_sha != expected_sha {
            return Err(CacheIntegrityError::new(
                layer,
                format!(
                    "tampered cached file `{rel}` (expected sha256 {expected_sha}, actual {actual_sha})"
                ),
            ));
        }
        out.push((rel.clone(), bytes));
    }
    Ok(out)
}

enum CacheEntryKind {
    Dir,
    File,
}

fn classify_cache_entry_type(
    path: &Path,
    layer: &'static str,
) -> Result<CacheEntryKind, CacheIntegrityError> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| CacheIntegrityError::new(layer, format!("stat {}: {e}", path.display())))?;
    if meta.file_type().is_symlink() {
        return Err(CacheIntegrityError::new(
            layer,
            format!("symlink forbidden in cache payload: {}", path.display()),
        ));
    }
    if meta.file_type().is_dir() {
        Ok(CacheEntryKind::Dir)
    } else if meta.file_type().is_file() {
        Ok(CacheEntryKind::File)
    } else {
        Err(CacheIntegrityError::new(
            layer,
            format!(
                "non-regular file forbidden in cache payload: {}",
                path.display()
            ),
        ))
    }
}

pub(super) fn collect_regular_rel_paths(
    root: &Path,
    cur: &Path,
    layer: &'static str,
    out: &mut BTreeSet<String>,
) -> Result<(), CacheIntegrityError> {
    let entries = fs::read_dir(cur).map_err(|e| {
        CacheIntegrityError::new(layer, format!("read payload dir {}: {e}", cur.display()))
    })?;
    for entry in entries {
        let entry = entry
            .map_err(|e| CacheIntegrityError::new(layer, format!("read payload entry: {e}")))?;
        collect_regular_rel_entry(root, &entry, layer, out)?;
    }
    Ok(())
}

fn collect_regular_rel_entry(
    root: &Path,
    entry: &fs::DirEntry,
    layer: &'static str,
    out: &mut BTreeSet<String>,
) -> Result<(), CacheIntegrityError> {
    let _ = os_name_strict(entry.file_name().as_os_str(), layer)?;
    let path = entry.path();
    match classify_cache_entry_type(&path, layer)? {
        CacheEntryKind::Dir => collect_regular_rel_paths(root, &path, layer, out),
        CacheEntryKind::File => {
            let rel = rel_path_strict(root, &path, layer)?;
            if !out.insert(rel.clone()) {
                return Err(CacheIntegrityError::new(
                    layer,
                    format!("duplicate normalized payload path `{rel}`"),
                ));
            }
            Ok(())
        }
    }
}

pub(super) fn copy_dir_and_hash(
    src_root: &Path,
    cur_src: &Path,
    dst_root: &Path,
    slot_prefix: &str,
    layer: &'static str,
    files: &mut BTreeMap<String, String>,
) -> Result<(), CacheIntegrityError> {
    let entries = fs::read_dir(cur_src).map_err(|e| {
        CacheIntegrityError::new(
            layer,
            format!("read extract dir {}: {e}", cur_src.display()),
        )
    })?;
    for entry in entries {
        let entry = entry
            .map_err(|e| CacheIntegrityError::new(layer, format!("read extract entry: {e}")))?;
        let path = entry.path();
        match classify_cache_entry_type(&path, layer)? {
            CacheEntryKind::Dir => {
                copy_dir_and_hash(src_root, &path, dst_root, slot_prefix, layer, files)?;
            }
            CacheEntryKind::File => {
                stage_extract_file(src_root, &path, dst_root, slot_prefix, layer, files)?;
            }
        }
    }
    Ok(())
}

fn stage_extract_file(
    src_root: &Path,
    path: &Path,
    dst_root: &Path,
    slot_prefix: &str,
    layer: &'static str,
    files: &mut BTreeMap<String, String>,
) -> Result<(), CacheIntegrityError> {
    let rel = rel_path_strict(src_root, path, layer)?;
    if !is_allowed_extract_artifact_subpath(&rel) {
        return Ok(());
    }
    let bytes = fs::read(path)
        .map_err(|e| CacheIntegrityError::new(layer, format!("read {}: {e}", path.display())))?;
    let dst = dst_root.join(&rel);
    write_staged_file(&dst, &bytes, layer)?;
    let full_key = format!("{slot_prefix}/{rel}");
    if files
        .insert(full_key.clone(), sha256_bytes(&bytes))
        .is_some()
    {
        return Err(CacheIntegrityError::new(
            layer,
            format!("duplicate extract payload key `{full_key}`"),
        ));
    }
    Ok(())
}

fn write_staged_file(
    dst: &Path,
    bytes: &[u8],
    layer: &'static str,
) -> Result<(), CacheIntegrityError> {
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| CacheIntegrityError::new(layer, format!("create staging dir: {e}")))?;
    }
    fs::write(dst, bytes).map_err(|e| {
        CacheIntegrityError::new(layer, format!("write staging file {}: {e}", dst.display()))
    })
}

pub(super) fn read_regular_file(
    path: &Path,
    layer: &'static str,
) -> Result<Vec<u8>, CacheIntegrityError> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| CacheIntegrityError::new(layer, format!("stat {}: {e}", path.display())))?;
    if meta.file_type().is_symlink() {
        return Err(CacheIntegrityError::new(
            layer,
            format!("symlink forbidden in cache: {}", path.display()),
        ));
    }
    if !meta.file_type().is_file() {
        return Err(CacheIntegrityError::new(
            layer,
            format!("non-regular file in cache: {}", path.display()),
        ));
    }
    fs::read(path)
        .map_err(|e| CacheIntegrityError::new(layer, format!("read {}: {e}", path.display())))
}

pub(super) fn write_manifest_and_sidecar<T: Serialize>(
    staging_dir: &Path,
    manifest: &T,
    layer: &'static str,
) -> Result<(), CacheIntegrityError> {
    let raw = serde_json::to_vec_pretty(manifest)
        .map_err(|e| CacheIntegrityError::new(layer, format!("serialize cache manifest: {e}")))?;
    let sha = sha256_bytes(&raw);
    fs::write(staging_dir.join(ENTRY_MANIFEST_NAME), &raw)
        .map_err(|e| CacheIntegrityError::new(layer, format!("write entry.json: {e}")))?;
    fs::write(staging_dir.join(ENTRY_SIDECAR_NAME), format!("{sha}\n"))
        .map_err(|e| CacheIntegrityError::new(layer, format!("write entry.json.sha256: {e}")))?;
    Ok(())
}

pub(super) fn publish_staging_atomically<F>(
    staging: tempfile::TempDir,
    final_dir: &Path,
    layer: &'static str,
    staged_files: usize,
    verify_winner: F,
) -> Result<CacheStoreOutcome, CacheIntegrityError>
where
    F: FnOnce(&Path) -> Result<usize, CacheIntegrityError>,
{
    if check_existing_dir_no_symlink(final_dir, layer)? {
        drop(staging);
        return verify_concurrent_winner(final_dir, verify_winner);
    }
    let staging_path = staging.keep();
    match fs::rename(&staging_path, final_dir) {
        Ok(()) => Ok(CacheStoreOutcome::Published {
            verified_files: staged_files,
        }),
        Err(err) => {
            handle_publish_rename_error(&staging_path, final_dir, layer, err, verify_winner)
        }
    }
}

fn verify_concurrent_winner<F>(
    final_dir: &Path,
    verify_winner: F,
) -> Result<CacheStoreOutcome, CacheIntegrityError>
where
    F: FnOnce(&Path) -> Result<usize, CacheIntegrityError>,
{
    let winner_files = verify_winner(final_dir)?;
    Ok(CacheStoreOutcome::VerifiedConcurrentWinner {
        verified_files: winner_files,
    })
}

fn handle_publish_rename_error<F>(
    staging_path: &Path,
    final_dir: &Path,
    layer: &'static str,
    err: std::io::Error,
    verify_winner: F,
) -> Result<CacheStoreOutcome, CacheIntegrityError>
where
    F: FnOnce(&Path) -> Result<usize, CacheIntegrityError>,
{
    let _ = fs::remove_dir_all(staging_path);
    if check_existing_dir_no_symlink(final_dir, layer)? {
        return verify_concurrent_winner(final_dir, verify_winner);
    }
    Err(CacheIntegrityError::new(
        layer,
        format!(
            "atomic publish of cache entry {} failed: {err}",
            final_dir.display()
        ),
    ))
}

pub(super) fn os_name_strict(
    name: &OsStr,
    layer: &'static str,
) -> Result<String, CacheIntegrityError> {
    let Some(s) = name.to_str() else {
        return Err(CacheIntegrityError::new(
            layer,
            "non-UTF-8 file name forbidden in cache",
        ));
    };
    if s.is_empty()
        || s == "."
        || s == ".."
        || s.contains('/')
        || s.contains('\\')
        || s.contains('\0')
    {
        return Err(CacheIntegrityError::new(
            layer,
            format!("invalid cache path segment `{s}`"),
        ));
    }
    Ok(s.to_string())
}

pub(super) fn rel_path_strict(
    root: &Path,
    path: &Path,
    layer: &'static str,
) -> Result<String, CacheIntegrityError> {
    let rel = path
        .strip_prefix(root)
        .map_err(|_| CacheIntegrityError::new(layer, "cache payload strip_prefix failed"))?;
    let mut parts = Vec::new();
    for comp in rel.components() {
        let Component::Normal(seg) = comp else {
            return Err(CacheIntegrityError::new(
                layer,
                format!("unsafe path component in cache path {}", path.display()),
            ));
        };
        parts.push(os_name_strict(seg, layer)?);
    }
    if parts.is_empty() {
        return Err(CacheIntegrityError::new(
            layer,
            format!("empty relative cache path for {}", path.display()),
        ));
    }
    let joined = parts.join("/");
    validate_rel_cache_path(&joined, layer)?;
    Ok(joined)
}

pub(super) fn validate_rel_cache_path(
    rel: &str,
    layer: &'static str,
) -> Result<(), CacheIntegrityError> {
    if has_invalid_rel_syntax(rel) {
        return Err(CacheIntegrityError::new(
            layer,
            format!("invalid relative cache payload path `{rel}`"),
        ));
    }
    validate_rel_segments(rel, layer)?;
    validate_rel_components(rel, layer)
}

fn has_invalid_rel_syntax(rel: &str) -> bool {
    rel.is_empty()
        || rel.contains('\0')
        || rel.contains('\\')
        || rel.starts_with('/')
        || rel.ends_with('/')
        || rel.contains("//")
}

fn validate_rel_segments(rel: &str, layer: &'static str) -> Result<(), CacheIntegrityError> {
    for seg in rel.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return Err(CacheIntegrityError::new(
                layer,
                format!("unsafe path segment `{seg}` in cache payload path `{rel}`"),
            ));
        }
    }
    Ok(())
}

fn validate_rel_components(rel: &str, layer: &'static str) -> Result<(), CacheIntegrityError> {
    for comp in Path::new(rel).components() {
        match comp {
            Component::Normal(seg) if !seg.is_empty() => {}
            _ => {
                return Err(CacheIntegrityError::new(
                    layer,
                    format!("unsafe path component in cache payload path `{rel}`"),
                ));
            }
        }
    }
    Ok(())
}
