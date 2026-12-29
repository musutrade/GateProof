use super::{SUPPORTED_AENEAS_VERSIONS, TRANSLATION_JSON_SCHEMA_VERSION};
use crate::runtime::sha256_bytes;
use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

const REQUIRED_TOP_KEYS: &[&str] = &[
    "aeneas_version",
    "charon_version",
    "crate",
    "functions",
    "types",
    "globals",
    "trait_decls",
    "trait_impls",
];

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TranslationSourceSpan {
    pub file: String,
    pub begin_line: usize,
    pub end_line: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TranslationFunction {
    pub def_id: u64,
    pub lean_name: String,
    pub extract_name: String,
    pub lean_file: String,
    pub rust_name: String,
    pub rust_pattern: String,
    pub is_local: bool,
    pub source: Option<TranslationSourceSpan>,
    pub is_opaque: bool,
    pub can_fail: bool,
    pub can_diverge: bool,
    pub is_rec: bool,
    pub reducible: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TranslationJson {
    pub schema_version: String,
    pub sha256: String,
    pub aeneas_version: String,
    pub charon_version: String,
    pub crate_name: String,
    pub functions: Vec<TranslationFunction>,
    pub type_count: usize,
    pub global_count: usize,
    pub trait_decl_count: usize,
    pub trait_impl_count: usize,
}

impl TranslationJson {
    pub fn local_functions_by_def_id(&self) -> BTreeMap<u64, &TranslationFunction> {
        self.functions
            .iter()
            .filter(|f| f.is_local)
            .map(|f| (f.def_id, f))
            .collect()
    }

    pub fn local_functions_by_rust_name(&self) -> BTreeMap<String, &TranslationFunction> {
        self.functions
            .iter()
            .filter(|f| f.is_local)
            .map(|f| (f.rust_name.clone(), f))
            .collect()
    }

    pub fn local_functions_by_lean_name(&self) -> BTreeMap<String, &TranslationFunction> {
        self.functions
            .iter()
            .filter(|f| f.is_local)
            .map(|f| (f.lean_name.clone(), f))
            .collect()
    }
}

/// Locate a unique `translation.json` emitted by `aeneas -emit-json` under `proofs/lean/`.
pub fn find_translation_json(lean_root: &Path) -> Result<Option<PathBuf>> {
    if !lean_root.is_dir() {
        return Ok(None);
    }
    let direct = lean_root.join("translation.json");
    let mut found = Vec::new();
    if direct.is_file() {
        found.push(direct);
    }
    collect_nested_translation_json(lean_root, &mut found)?;
    found.sort();
    found.dedup();
    match found.len() {
        0 => Ok(None),
        1 => Ok(Some(found.remove(0))),
        n => bail!(
            "ambiguous translation.json output under {}: found {n} files",
            lean_root.display()
        ),
    }
}

fn collect_nested_translation_json(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    let entries = fs::read_dir(dir)
        .with_context(|| format!("failed to scan {} for translation.json", dir.display()))?;
    for entry in entries {
        let entry = entry?;
        let path = entry.path();
        if path.is_dir() {
            collect_nested_translation_json(&path, out)?;
        } else if path.file_name().and_then(|n| n.to_str()) == Some("translation.json") {
            out.push(path);
        }
    }
    Ok(())
}

/// Read, hash, parse, and strictly validate `translation.json` against expected crate,
/// workspace relative directory normalization, and locked Aeneas version.
pub fn load_and_validate_translation_json(
    path: &Path,
    expected_crate: &str,
    crate_rel_dir: &str,
    locked_aeneas_version: Option<&str>,
) -> Result<TranslationJson> {
    let bytes = fs::read(path)
        .with_context(|| format!("failed to read translation.json at {}", path.display()))?;
    let parsed = parse_translation_json(&bytes, expected_crate, crate_rel_dir)?;
    validate_aeneas_version_lock(&parsed.aeneas_version, locked_aeneas_version)?;
    Ok(parsed)
}

/// Fail-closed parser and structural validator for Aeneas `-emit-json` `translation.json`.
pub fn parse_translation_json(
    raw_bytes: &[u8],
    expected_crate: &str,
    crate_rel_dir: &str,
) -> Result<TranslationJson> {
    let sha256 = sha256_bytes(raw_bytes);
    let val: Value =
        serde_json::from_slice(raw_bytes).context("malformed JSON in translation.json")?;
    let obj = val
        .as_object()
        .context("translation.json top-level must be a JSON object")?;
    validate_top_level_schema(obj)?;

    let aeneas_version = require_non_empty_str(obj, "aeneas_version")?;
    let charon_version = require_non_empty_str(obj, "charon_version")?;
    let crate_name = require_non_empty_str(obj, "crate")?;
    if crate_name != expected_crate {
        bail!(
            "translation.json crate `{crate_name}` does not match target crate `{expected_crate}`"
        );
    }

    let functions = parse_functions_array(obj, crate_rel_dir)?;
    let counts = parse_translation_counts(obj)?;

    Ok(TranslationJson {
        schema_version: TRANSLATION_JSON_SCHEMA_VERSION.to_string(),
        sha256,
        aeneas_version,
        charon_version,
        crate_name,
        functions,
        type_count: counts.0,
        global_count: counts.1,
        trait_decl_count: counts.2,
        trait_impl_count: counts.3,
    })
}

fn parse_translation_counts(
    obj: &serde_json::Map<String, Value>,
) -> Result<(usize, usize, usize, usize)> {
    Ok((
        require_array_len(obj, "types")?,
        require_array_len(obj, "globals")?,
        require_array_len(obj, "trait_decls")?,
        require_array_len(obj, "trait_impls")?,
    ))
}

/// Enforce that `translation.json`'s `aeneas_version` matches the supported schema version
/// and any host/contract locked Aeneas version pin.
pub fn validate_aeneas_version_lock(
    actual_version: &str,
    locked_version: Option<&str>,
) -> Result<()> {
    let trimmed = actual_version.trim();
    if trimmed.is_empty() {
        bail!("translation.json reported an empty `aeneas_version`");
    }
    let known_supported = SUPPORTED_AENEAS_VERSIONS
        .iter()
        .any(|v| trimmed == *v || trimmed.contains(v));
    if let Some(pin) = locked_version.filter(|p| !p.trim().is_empty()) {
        let pin_trimmed = pin.trim();
        let matches_pin = trimmed == pin_trimmed
            || trimmed.contains(pin_trimmed)
            || pin_trimmed.contains(trimmed);
        if !matches_pin {
            bail!(
                "translation.json aeneas_version `{trimmed}` does not match locked version `{pin_trimmed}`"
            );
        }
    }
    if !known_supported {
        bail!(
            "unsupported Aeneas translation.json version `{trimmed}` (supported: {:?}); refusing unverified format",
            SUPPORTED_AENEAS_VERSIONS
        );
    }
    Ok(())
}

fn validate_top_level_schema(obj: &serde_json::Map<String, Value>) -> Result<()> {
    for key in REQUIRED_TOP_KEYS {
        if !obj.contains_key(*key) {
            bail!("translation.json missing required top-level field `{key}`");
        }
    }
    if let Some(ver) = obj
        .get("schema_version")
        .or_else(|| obj.get("format_version"))
    {
        let Some(ver_str) = ver.as_str() else {
            bail!("translation.json `schema_version`/`format_version` must be a string");
        };
        if ver_str != TRANSLATION_JSON_SCHEMA_VERSION && ver_str != "1" {
            bail!(
                "incompatible translation.json schema version `{ver_str}` (expected `{TRANSLATION_JSON_SCHEMA_VERSION}`)"
            );
        }
    }
    Ok(())
}

fn require_non_empty_str(obj: &serde_json::Map<String, Value>, key: &str) -> Result<String> {
    let val = obj
        .get(key)
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("");
    if val.is_empty() {
        bail!("translation.json field `{key}` must be a non-empty string");
    }
    Ok(val.to_string())
}

fn require_bool(obj: &serde_json::Map<String, Value>, key: &str, idx: usize) -> Result<bool> {
    obj.get(key)
        .and_then(Value::as_bool)
        .with_context(|| format!("translation.json functions[{idx}] missing boolean `{key}`"))
}

fn require_array_len(obj: &serde_json::Map<String, Value>, key: &str) -> Result<usize> {
    obj.get(key)
        .and_then(Value::as_array)
        .map(Vec::len)
        .with_context(|| format!("translation.json field `{key}` must be an array"))
}

fn parse_functions_array(
    obj: &serde_json::Map<String, Value>,
    crate_rel_dir: &str,
) -> Result<Vec<TranslationFunction>> {
    let arr = obj
        .get("functions")
        .and_then(Value::as_array)
        .context("translation.json `functions` must be an array")?;
    let mut out = Vec::with_capacity(arr.len());
    let mut seen_ids = BTreeSet::new();
    let mut seen_local_lean = BTreeSet::new();
    for (idx, item) in arr.iter().enumerate() {
        let parsed = parse_single_function(item, idx, crate_rel_dir)?;
        if !seen_ids.insert(parsed.def_id) {
            bail!(
                "translation.json contains duplicate function def_id `{}`",
                parsed.def_id
            );
        }
        if parsed.is_local && !seen_local_lean.insert(parsed.lean_name.clone()) {
            bail!(
                "translation.json contains ambiguous duplicate local lean_name `{}`",
                parsed.lean_name
            );
        }
        out.push(parsed);
    }
    Ok(out)
}

struct FnFlags {
    is_local: bool,
    is_opaque: bool,
    can_fail: bool,
    can_diverge: bool,
    is_rec: bool,
    reducible: bool,
}

fn parse_function_flags(obj: &serde_json::Map<String, Value>, idx: usize) -> Result<FnFlags> {
    Ok(FnFlags {
        is_local: require_bool(obj, "is_local", idx)?,
        is_opaque: require_bool(obj, "is_opaque", idx)?,
        can_fail: require_bool(obj, "can_fail", idx)?,
        can_diverge: require_bool(obj, "can_diverge", idx)?,
        is_rec: require_bool(obj, "is_rec", idx)?,
        reducible: obj
            .get("reducible")
            .and_then(Value::as_bool)
            .unwrap_or(false),
    })
}

fn parse_single_function(
    item: &Value,
    idx: usize,
    crate_rel_dir: &str,
) -> Result<TranslationFunction> {
    let obj = item
        .as_object()
        .with_context(|| format!("translation.json functions[{idx}] must be an object"))?;
    let def_id = obj
        .get("def_id")
        .and_then(Value::as_u64)
        .with_context(|| format!("translation.json functions[{idx}] missing integer `def_id`"))?;
    let lean_name = require_fn_str(obj, "lean_name", idx)?;
    let extract_name = require_fn_str(obj, "extract_name", idx)?;
    let lean_file = require_fn_str(obj, "lean_file", idx)?;
    let rust_name = require_fn_str(obj, "rust_name", idx)?;
    let rust_pattern = obj
        .get("rust_pattern")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or(&rust_name)
        .to_string();
    let source = parse_optional_source_span(obj.get("source"), idx, crate_rel_dir)?;
    let flags = parse_function_flags(obj, idx)?;

    Ok(TranslationFunction {
        def_id,
        lean_name,
        extract_name,
        lean_file,
        rust_name,
        rust_pattern,
        is_local: flags.is_local,
        source,
        is_opaque: flags.is_opaque,
        can_fail: flags.can_fail,
        can_diverge: flags.can_diverge,
        is_rec: flags.is_rec,
        reducible: flags.reducible,
    })
}

fn require_fn_str(obj: &serde_json::Map<String, Value>, key: &str, idx: usize) -> Result<String> {
    let val = obj
        .get(key)
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("");
    if val.is_empty() {
        bail!("translation.json functions[{idx}] missing non-empty string `{key}`");
    }
    Ok(val.to_string())
}

fn parse_optional_source_span(
    raw: Option<&Value>,
    idx: usize,
    crate_rel_dir: &str,
) -> Result<Option<TranslationSourceSpan>> {
    let Some(val) = raw else {
        return Ok(None);
    };
    if val.is_null() {
        return Ok(None);
    }
    let obj = val
        .as_object()
        .with_context(|| format!("translation.json functions[{idx}].source must be an object"))?;
    let raw_file = require_fn_str(obj, "file", idx)?;
    let file = normalize_rel_file(&raw_file, crate_rel_dir);
    let begin_line = obj
        .get("begin_line")
        .and_then(Value::as_u64)
        .map(|v| v as usize)
        .with_context(|| {
            format!("translation.json functions[{idx}].source missing `begin_line`")
        })?;
    let end_line = obj
        .get("end_line")
        .and_then(Value::as_u64)
        .map(|v| v as usize)
        .with_context(|| format!("translation.json functions[{idx}].source missing `end_line`"))?;
    if begin_line == 0 || end_line < begin_line {
        bail!(
            "translation.json functions[{idx}].source has invalid line range {begin_line}..{end_line}"
        );
    }
    Ok(Some(TranslationSourceSpan {
        file,
        begin_line,
        end_line,
    }))
}

fn normalize_rel_file(raw: &str, crate_rel_dir: &str) -> String {
    let norm = raw.replace('\\', "/");
    let trimmed = crate_rel_dir.trim_end_matches('/');
    if trimmed.is_empty() {
        return norm;
    }
    let prefix = format!("{trimmed}/");
    norm.strip_prefix(&prefix).unwrap_or(&norm).to_string()
}
