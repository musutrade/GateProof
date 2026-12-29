use super::{
    DependencyGraph, FallbackEvent, FallbackReason, INCREMENTAL_GRAPH_SCHEMA,
    INCREMENTAL_MODULE_CACHE_SCHEMA,
};
use crate::runtime::sha256_bytes;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::ErrorKind;
use std::path::{Component, Path, PathBuf};

const ENTRY_MANIFEST_NAME: &str = "entry.json";
const ENTRY_SIDECAR_NAME: &str = "entry.json.sha256";
const ENTRY_PAYLOAD_DIR: &str = "payload";
const STAGING_DIR_NAME: &str = ".staging";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModuleStoreLookup {
    Hit(RestoredModuleArtifact),
    Miss,
    Fallback(FallbackEvent),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RestoredModuleArtifact {
    pub module_name: String,
    pub artifact_key: String,
    pub olean_rel_path: String,
    pub olean_sha256: String,
    pub verified_files: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModuleStorePublish {
    Published { verified_files: usize },
    VerifiedConcurrentWinner { verified_files: usize },
    Fallback(FallbackEvent),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct ModuleArtifactManifest {
    schema: String,
    cache_key: String,
    module_name: String,
    olean_rel_path: String,
    olean_sha256: String,
    files: BTreeMap<String, String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct GraphSnapshotEnvelope {
    schema: String,
    group_id: String,
    graph_sha256: String,
    graph: DependencyGraph,
}

/// Content-addressed offline store for verified intermediate Lean sub-module `.olean` artifacts
/// and baseline dependency graph snapshots. Never stores or returns verification verdicts.
/// Any corruption, symlink, missing sidecar, or interrupted concurrent publish returns a typed
/// `FallbackEvent` so the caller falls back cleanly to full-group verification.
#[derive(Debug, Clone)]
pub struct IncrementalArtifactStore {
    root: PathBuf,
}

impl IncrementalArtifactStore {
    pub fn new(cache_root: &Path) -> Self {
        Self {
            root: cache_root.join("incremental"),
        }
    }

    pub fn lookup_module(
        &self,
        artifact_key: &str,
        expected_module_name: &str,
        expected_olean_rel_path: &str,
        dest_root: &Path,
    ) -> ModuleStoreLookup {
        if let Err(ev) = validate_hex_key(artifact_key) {
            return ModuleStoreLookup::Fallback(ev);
        }
        let entry_dir = match resolve_entry_dir(&self.root, "modules", artifact_key) {
            Ok(Some(dir)) => dir,
            Ok(None) => return ModuleStoreLookup::Miss,
            Err(ev) => return ModuleStoreLookup::Fallback(ev),
        };
        let (manifest, payloads) =
            match verify_module_entry(&entry_dir, artifact_key, expected_module_name) {
                Ok(pair) => pair,
                Err(ev) => return ModuleStoreLookup::Fallback(ev),
            };
        if manifest.olean_rel_path != expected_olean_rel_path {
            return ModuleStoreLookup::Fallback(FallbackEvent::new(
                FallbackReason::CacheCorrupted,
                format!(
                    "cached olean path `{}` != expected `{expected_olean_rel_path}`",
                    manifest.olean_rel_path
                ),
            ));
        }
        if let Err(ev) = restore_payloads(dest_root, &payloads) {
            return ModuleStoreLookup::Fallback(ev);
        }
        ModuleStoreLookup::Hit(RestoredModuleArtifact {
            module_name: manifest.module_name,
            artifact_key: manifest.cache_key,
            olean_rel_path: manifest.olean_rel_path,
            olean_sha256: manifest.olean_sha256,
            verified_files: payloads.len(),
        })
    }

    pub fn store_module(
        &self,
        artifact_key: &str,
        module_name: &str,
        olean_rel_path: &str,
        source_root: &Path,
    ) -> ModuleStorePublish {
        if let Err(ev) =
            validate_hex_key(artifact_key).and_then(|_| validate_rel_artifact_path(olean_rel_path))
        {
            return ModuleStorePublish::Fallback(ev);
        }
        let (base_dir, staging_root) = match prepare_layer_dirs(&self.root, "modules") {
            Ok(dirs) => dirs,
            Err(ev) => return ModuleStorePublish::Fallback(ev),
        };
        let staging = match create_staging_dir(&staging_root, artifact_key) {
            Ok(s) => s,
            Err(ev) => return ModuleStorePublish::Fallback(ev),
        };
        let staged = match stage_module_files(source_root, olean_rel_path, staging.path()) {
            Ok(files) => files,
            Err(ev) => return ModuleStorePublish::Fallback(ev),
        };
        let olean_sha256 = staged.get(olean_rel_path).cloned().unwrap_or_default();
        let manifest = ModuleArtifactManifest {
            schema: INCREMENTAL_MODULE_CACHE_SCHEMA.to_string(),
            cache_key: artifact_key.to_string(),
            module_name: module_name.to_string(),
            olean_rel_path: olean_rel_path.to_string(),
            olean_sha256,
            files: staged,
        };
        if let Err(ev) = write_manifest_and_sidecar(staging.path(), &manifest) {
            return ModuleStorePublish::Fallback(ev);
        }
        let final_dir = base_dir.join(artifact_key);
        publish_atomically(staging, &final_dir, manifest.files.len(), |winner| {
            verify_module_entry(winner, artifact_key, module_name).map(|(_, p)| p.len())
        })
    }

    pub fn load_baseline_graph(
        &self,
        group_key: &str,
    ) -> Result<Option<DependencyGraph>, FallbackEvent> {
        validate_hex_key(group_key)?;
        let Some(entry_dir) = resolve_entry_dir(&self.root, "graphs", group_key)? else {
            return Ok(None);
        };
        verify_entry_root_layout(&entry_dir, false)?;
        let raw = read_verified_manifest_bytes(&entry_dir)?;
        let envelope: GraphSnapshotEnvelope = serde_json::from_slice(&raw).map_err(|e| {
            FallbackEvent::new(
                FallbackReason::CacheCorrupted,
                format!("malformed baseline graph snapshot: {e}"),
            )
        })?;
        validate_graph_envelope(&envelope)?;
        Ok(Some(envelope.graph))
    }

    pub fn store_baseline_graph(
        &self,
        group_key: &str,
        group_id: &str,
        graph: &DependencyGraph,
    ) -> Result<(), FallbackEvent> {
        validate_hex_key(group_key)?;
        graph.validate("baseline_snapshot")?;
        let (base_dir, staging_root) = prepare_layer_dirs(&self.root, "graphs")?;
        let staging = create_staging_dir(&staging_root, group_key)?;
        let envelope = GraphSnapshotEnvelope {
            schema: INCREMENTAL_GRAPH_SCHEMA.to_string(),
            group_id: group_id.to_string(),
            graph_sha256: graph.digest_sha256()?,
            graph: graph.clone(),
        };
        write_manifest_and_sidecar(staging.path(), &envelope)?;
        let final_dir = base_dir.join(group_key);
        finish_graph_publish(staging, &final_dir)
    }
}

fn finish_graph_publish(staging: tempfile::TempDir, final_dir: &Path) -> Result<(), FallbackEvent> {
    match publish_atomically(staging, final_dir, 1, verify_concurrent_graph_winner) {
        ModuleStorePublish::Published { .. }
        | ModuleStorePublish::VerifiedConcurrentWinner { .. } => Ok(()),
        ModuleStorePublish::Fallback(ev) => Err(ev),
    }
}

fn verify_concurrent_graph_winner(winner: &Path) -> Result<usize, FallbackEvent> {
    verify_entry_root_layout(winner, false)?;
    let raw = read_verified_manifest_bytes(winner)?;
    let parsed: GraphSnapshotEnvelope = serde_json::from_slice(&raw).map_err(|e| {
        FallbackEvent::new(
            FallbackReason::ConcurrentWriteInterrupted,
            format!("concurrent graph snapshot unreadable: {e}"),
        )
    })?;
    validate_graph_envelope(&parsed)?;
    Ok(1)
}

fn validate_graph_envelope(envelope: &GraphSnapshotEnvelope) -> Result<(), FallbackEvent> {
    if envelope.schema != INCREMENTAL_GRAPH_SCHEMA {
        return Err(FallbackEvent::new(
            FallbackReason::BaselineMigration,
            format!(
                "baseline graph envelope schema `{}` != `{INCREMENTAL_GRAPH_SCHEMA}`",
                envelope.schema
            ),
        ));
    }
    let actual_sha = envelope.graph.digest_sha256()?;
    if actual_sha != envelope.graph_sha256 {
        return Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!(
                "baseline graph digest mismatch (expected {}, actual {actual_sha})",
                envelope.graph_sha256
            ),
        ));
    }
    envelope.graph.validate("baseline_snapshot")
}

fn validate_hex_key(key: &str) -> Result<(), FallbackEvent> {
    if key.len() != 64 || !key.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("invalid incremental cache key `{key}`"),
        ));
    }
    Ok(())
}

fn validate_rel_artifact_path(rel: &str) -> Result<(), FallbackEvent> {
    if rel.is_empty()
        || rel.contains('\0')
        || rel.contains('\\')
        || rel.starts_with('/')
        || rel.ends_with('/')
        || rel.contains("//")
    {
        return Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("invalid relative artifact path `{rel}`"),
        ));
    }
    for comp in Path::new(rel).components() {
        if !matches!(comp, Component::Normal(_)) {
            return Err(FallbackEvent::new(
                FallbackReason::CacheCorrupted,
                format!("unsafe path component in artifact path `{rel}`"),
            ));
        }
    }
    Ok(())
}

fn prepare_layer_dirs(root: &Path, layer: &str) -> Result<(PathBuf, PathBuf), FallbackEvent> {
    ensure_real_dir(root, true)?;
    let layer_dir = root.join(layer);
    ensure_real_dir(&layer_dir, true)?;
    let v1_dir = layer_dir.join("v1");
    ensure_real_dir(&v1_dir, true)?;
    let staging = v1_dir.join(STAGING_DIR_NAME);
    ensure_real_dir(&staging, true)?;
    Ok((v1_dir, staging))
}

fn resolve_entry_dir(
    root: &Path,
    layer: &str,
    key: &str,
) -> Result<Option<PathBuf>, FallbackEvent> {
    let dir = root.join(layer).join("v1").join(key);
    match fs::symlink_metadata(&dir) {
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
        Err(e) => Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("stat cache entry {}: {e}", dir.display()),
        )),
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(FallbackEvent::new(
                    FallbackReason::CacheCorrupted,
                    format!("cache entry {} is symlink or non-directory", dir.display()),
                ));
            }
            Ok(Some(dir))
        }
    }
}

fn ensure_real_dir(path: &Path, create: bool) -> Result<(), FallbackEvent> {
    match fs::symlink_metadata(path) {
        Ok(meta) => check_real_dir_meta(&meta, path),
        Err(e) if e.kind() == ErrorKind::NotFound && create => create_and_check_real_dir(path),
        Err(e) => Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("cache dir {} unavailable: {e}", path.display()),
        )),
    }
}

fn check_real_dir_meta(meta: &fs::Metadata, path: &Path) -> Result<(), FallbackEvent> {
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("non-directory or symlink at {}", path.display()),
        ));
    }
    Ok(())
}

fn create_and_check_real_dir(path: &Path) -> Result<(), FallbackEvent> {
    fs::create_dir_all(path).map_err(|err| {
        FallbackEvent::new(
            FallbackReason::ConcurrentWriteInterrupted,
            format!("create cache dir {}: {err}", path.display()),
        )
    })?;
    ensure_real_dir(path, false)
}

fn create_staging_dir(staging_root: &Path, key: &str) -> Result<tempfile::TempDir, FallbackEvent> {
    let prefix = format!("{}-", &key[..16]);
    tempfile::Builder::new()
        .prefix(&prefix)
        .tempdir_in(staging_root)
        .map_err(|e| {
            FallbackEvent::new(
                FallbackReason::ConcurrentWriteInterrupted,
                format!("create staging dir: {e}"),
            )
        })
}

fn stage_module_files(
    source_root: &Path,
    olean_rel_path: &str,
    staging_dir: &Path,
) -> Result<BTreeMap<String, String>, FallbackEvent> {
    let payload_root = staging_dir.join(ENTRY_PAYLOAD_DIR);
    fs::create_dir_all(&payload_root).map_err(|e| {
        FallbackEvent::new(
            FallbackReason::ConcurrentWriteInterrupted,
            format!("create payload dir: {e}"),
        )
    })?;
    let base_stem = olean_rel_path.strip_suffix(".olean").ok_or_else(|| {
        FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("expected `.olean` path, got `{olean_rel_path}`"),
        )
    })?;
    let mut files = BTreeMap::new();
    stage_single_file(source_root, &payload_root, olean_rel_path, &mut files)?;
    stage_optional_sidecars(source_root, &payload_root, base_stem, &mut files)?;
    Ok(files)
}

fn stage_single_file(
    source_root: &Path,
    payload_root: &Path,
    rel: &str,
    files: &mut BTreeMap<String, String>,
) -> Result<(), FallbackEvent> {
    let bytes = read_regular_file(&source_root.join(rel))?;
    write_staged_payload(payload_root, rel, &bytes)?;
    files.insert(rel.to_string(), sha256_bytes(&bytes));
    Ok(())
}

fn stage_optional_sidecars(
    source_root: &Path,
    payload_root: &Path,
    base_stem: &str,
    files: &mut BTreeMap<String, String>,
) -> Result<(), FallbackEvent> {
    for ext in [".ilean", ".c", ".trace", ".olean.private", ".olean.server"] {
        let sidecar_rel = format!("{base_stem}{ext}");
        if source_root.join(&sidecar_rel).is_file() {
            stage_single_file(source_root, payload_root, &sidecar_rel, files)?;
        }
    }
    Ok(())
}

fn write_staged_payload(payload_root: &Path, rel: &str, bytes: &[u8]) -> Result<(), FallbackEvent> {
    let dst = payload_root.join(rel);
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent).map_err(|e| {
            FallbackEvent::new(
                FallbackReason::ConcurrentWriteInterrupted,
                format!("create payload parent {}: {e}", parent.display()),
            )
        })?;
    }
    fs::write(&dst, bytes).map_err(|e| {
        FallbackEvent::new(
            FallbackReason::ConcurrentWriteInterrupted,
            format!("write staged payload {}: {e}", dst.display()),
        )
    })
}

fn write_manifest_and_sidecar<T: Serialize>(
    staging_dir: &Path,
    manifest: &T,
) -> Result<(), FallbackEvent> {
    let raw = serde_json::to_vec_pretty(manifest).map_err(|e| {
        FallbackEvent::new(
            FallbackReason::ConcurrentWriteInterrupted,
            format!("serialize manifest: {e}"),
        )
    })?;
    let sha = sha256_bytes(&raw);
    fs::write(staging_dir.join(ENTRY_MANIFEST_NAME), &raw).map_err(|e| {
        FallbackEvent::new(
            FallbackReason::ConcurrentWriteInterrupted,
            format!("write entry.json: {e}"),
        )
    })?;
    fs::write(staging_dir.join(ENTRY_SIDECAR_NAME), format!("{sha}\n")).map_err(|e| {
        FallbackEvent::new(
            FallbackReason::ConcurrentWriteInterrupted,
            format!("write entry.json.sha256: {e}"),
        )
    })
}

fn publish_atomically<F>(
    staging: tempfile::TempDir,
    final_dir: &Path,
    staged_files: usize,
    verify_winner: F,
) -> ModuleStorePublish
where
    F: FnOnce(&Path) -> Result<usize, FallbackEvent>,
{
    if final_dir.exists() {
        drop(staging);
        return match verify_winner(final_dir) {
            Ok(verified_files) => ModuleStorePublish::VerifiedConcurrentWinner { verified_files },
            Err(ev) => ModuleStorePublish::Fallback(ev),
        };
    }
    let staging_path = staging.keep();
    match fs::rename(&staging_path, final_dir) {
        Ok(()) => ModuleStorePublish::Published {
            verified_files: staged_files,
        },
        Err(err) => {
            let _ = fs::remove_dir_all(&staging_path);
            if final_dir.exists() {
                match verify_winner(final_dir) {
                    Ok(verified_files) => {
                        ModuleStorePublish::VerifiedConcurrentWinner { verified_files }
                    }
                    Err(ev) => ModuleStorePublish::Fallback(ev),
                }
            } else {
                ModuleStorePublish::Fallback(FallbackEvent::new(
                    FallbackReason::ConcurrentWriteInterrupted,
                    format!("atomic publish {} failed: {err}", final_dir.display()),
                ))
            }
        }
    }
}

type VerifiedPayloads = Vec<(String, Vec<u8>)>;

fn verify_module_entry(
    entry_dir: &Path,
    expected_key: &str,
    expected_module: &str,
) -> Result<(ModuleArtifactManifest, VerifiedPayloads), FallbackEvent> {
    verify_entry_root_layout(entry_dir, true)?;
    let raw = read_verified_manifest_bytes(entry_dir)?;
    let manifest: ModuleArtifactManifest = serde_json::from_slice(&raw).map_err(|e| {
        FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("malformed module entry.json: {e}"),
        )
    })?;
    validate_module_manifest(&manifest, expected_key, expected_module)?;
    let payloads = verify_payload_files(entry_dir, &manifest.files)?;
    Ok((manifest, payloads))
}

fn validate_module_manifest(
    manifest: &ModuleArtifactManifest,
    expected_key: &str,
    expected_module: &str,
) -> Result<(), FallbackEvent> {
    if manifest.schema != INCREMENTAL_MODULE_CACHE_SCHEMA {
        return Err(FallbackEvent::new(
            FallbackReason::VersionMismatch,
            format!(
                "module cache schema `{}` != `{INCREMENTAL_MODULE_CACHE_SCHEMA}`",
                manifest.schema
            ),
        ));
    }
    if manifest.cache_key != expected_key || manifest.module_name != expected_module {
        return Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!(
                "module manifest identity mismatch (key={}, mod={})",
                manifest.cache_key, manifest.module_name
            ),
        ));
    }
    if manifest.files.get(&manifest.olean_rel_path) != Some(&manifest.olean_sha256) {
        return Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            "module manifest missing or mismatched primary `.olean` digest",
        ));
    }
    Ok(())
}

fn verify_entry_root_layout(entry_dir: &Path, expect_payload: bool) -> Result<(), FallbackEvent> {
    let names = collect_entry_root_names(entry_dir)?;
    let mut expected: BTreeSet<String> = [ENTRY_MANIFEST_NAME, ENTRY_SIDECAR_NAME]
        .into_iter()
        .map(str::to_string)
        .collect();
    if expect_payload {
        expected.insert(ENTRY_PAYLOAD_DIR.to_string());
    }
    if names != expected {
        return Err(FallbackEvent::new(
            FallbackReason::ConcurrentWriteInterrupted,
            format!(
                "incomplete or unexpected cache entry layout in {} (found {names:?}, expected {expected:?})",
                entry_dir.display()
            ),
        ));
    }
    Ok(())
}

fn collect_entry_root_names(entry_dir: &Path) -> Result<BTreeSet<String>, FallbackEvent> {
    let entries = fs::read_dir(entry_dir).map_err(|e| {
        FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("read entry dir {}: {e}", entry_dir.display()),
        )
    })?;
    let mut names = BTreeSet::new();
    for entry in entries {
        let entry = entry.map_err(|e| {
            FallbackEvent::new(FallbackReason::CacheCorrupted, format!("read entry: {e}"))
        })?;
        reject_symlink_entry(&entry.path())?;
        names.insert(entry.file_name().to_string_lossy().into_owned());
    }
    Ok(names)
}

fn reject_symlink_entry(path: &Path) -> Result<(), FallbackEvent> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        FallbackEvent::new(FallbackReason::CacheCorrupted, format!("stat entry: {e}"))
    })?;
    if meta.file_type().is_symlink() {
        return Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("symlink forbidden in {}", path.display()),
        ));
    }
    Ok(())
}

fn read_verified_manifest_bytes(entry_dir: &Path) -> Result<Vec<u8>, FallbackEvent> {
    let manifest_bytes = read_regular_file(&entry_dir.join(ENTRY_MANIFEST_NAME))?;
    let sidecar_bytes = read_regular_file(&entry_dir.join(ENTRY_SIDECAR_NAME))?;
    let sidecar_sha = std::str::from_utf8(&sidecar_bytes)
        .map_err(|_| {
            FallbackEvent::new(
                FallbackReason::CacheCorrupted,
                "entry.json.sha256 is not valid UTF-8",
            )
        })?
        .trim();
    let actual_sha = sha256_bytes(&manifest_bytes);
    if actual_sha != sidecar_sha {
        return Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("entry.json sidecar mismatch (expected {sidecar_sha}, actual {actual_sha})"),
        ));
    }
    Ok(manifest_bytes)
}

fn verify_payload_files(
    entry_dir: &Path,
    expected_files: &BTreeMap<String, String>,
) -> Result<VerifiedPayloads, FallbackEvent> {
    let payload_dir = entry_dir.join(ENTRY_PAYLOAD_DIR);
    let mut actual_paths = BTreeSet::new();
    collect_payload_rel_paths(&payload_dir, &payload_dir, &mut actual_paths)?;
    let expected_paths: BTreeSet<String> = expected_files.keys().cloned().collect();
    if actual_paths != expected_paths {
        return Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!(
                "payload file set mismatch (actual {}, expected {})",
                actual_paths.len(),
                expected_paths.len()
            ),
        ));
    }
    let mut out = Vec::with_capacity(expected_files.len());
    for (rel, expected_sha) in expected_files {
        validate_rel_artifact_path(rel)?;
        let bytes = read_regular_file(&payload_dir.join(rel))?;
        let actual_sha = sha256_bytes(&bytes);
        if &actual_sha != expected_sha {
            return Err(FallbackEvent::new(
                FallbackReason::CacheCorrupted,
                format!("tampered cached module file `{rel}`"),
            ));
        }
        out.push((rel.clone(), bytes));
    }
    Ok(out)
}

fn collect_payload_rel_paths(
    root: &Path,
    cur: &Path,
    out: &mut BTreeSet<String>,
) -> Result<(), FallbackEvent> {
    let entries = fs::read_dir(cur).map_err(|e| {
        FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("read payload dir {}: {e}", cur.display()),
        )
    })?;
    for entry in entries {
        let entry = entry.map_err(|e| {
            FallbackEvent::new(FallbackReason::CacheCorrupted, format!("read payload: {e}"))
        })?;
        collect_single_payload_path(root, &entry.path(), out)?;
    }
    Ok(())
}

fn collect_single_payload_path(
    root: &Path,
    path: &Path,
    out: &mut BTreeSet<String>,
) -> Result<(), FallbackEvent> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        FallbackEvent::new(FallbackReason::CacheCorrupted, format!("stat payload: {e}"))
    })?;
    if meta.file_type().is_symlink() {
        return Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("symlink forbidden in payload: {}", path.display()),
        ));
    }
    if meta.file_type().is_dir() {
        return collect_payload_rel_paths(root, path, out);
    }
    if meta.file_type().is_file() {
        let rel = path
            .strip_prefix(root)
            .map_err(|_| FallbackEvent::new(FallbackReason::CacheCorrupted, "strip_prefix failed"))?
            .to_string_lossy()
            .replace('\\', "/");
        out.insert(rel);
    }
    Ok(())
}

fn read_regular_file(path: &Path) -> Result<Vec<u8>, FallbackEvent> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("stat {}: {e}", path.display()),
        )
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("non-regular or symlink file {}", path.display()),
        ));
    }
    fs::read(path).map_err(|e| {
        FallbackEvent::new(
            FallbackReason::CacheCorrupted,
            format!("read {}: {e}", path.display()),
        )
    })
}

fn restore_payloads(dest_root: &Path, payloads: &VerifiedPayloads) -> Result<(), FallbackEvent> {
    for (rel, bytes) in payloads {
        let dst = dest_root.join(rel);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent).map_err(|e| {
                FallbackEvent::new(
                    FallbackReason::ConcurrentWriteInterrupted,
                    format!("create restore dir {}: {e}", parent.display()),
                )
            })?;
        }
        fs::write(&dst, bytes).map_err(|e| {
            FallbackEvent::new(
                FallbackReason::ConcurrentWriteInterrupted,
                format!("restore {}: {e}", dst.display()),
            )
        })?;
    }
    Ok(())
}
