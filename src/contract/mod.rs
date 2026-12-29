use crate::axioms::{validate_allowlist, DEFAULT_ALLOWED_AXIOMS};
use crate::callsite::{
    validate_callsite_contract_specs, CallsiteObligationSpec, CallsitePolicyConfig, SpecModuleDecl,
};
use crate::cli::VerificationMode;
use crate::config::{
    AxiomsConfig, CrateConfig, LeanConfig, DEFAULT_HAX_TIMEOUT_SECS, DEFAULT_LEAN_TIMEOUT_SECS,
};
use crate::diagnostics::{
    detect_forbidden_lean_constructs, detect_user_compat_alias_injection, DiagnosticStage,
};
use crate::runtime::{
    resolve_runtime_config, ResolvedRuntimeConfig, RuntimeConfig, RuntimeProfile,
};
use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

pub const STARTER_THEOREM_NAME: &str = "starter_identity";

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum CoverageVisibility {
    #[default]
    All,
    Public,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoverageConfig {
    #[serde(default = "default_true")]
    pub enabled: bool,
    #[serde(default)]
    pub visibility: CoverageVisibility,
    #[serde(default)]
    pub include_paths: Vec<String>,
    #[serde(default)]
    pub exclude_paths: Vec<String>,
}

impl Default for CoverageConfig {
    fn default() -> Self {
        Self {
            enabled: true,
            visibility: CoverageVisibility::All,
            include_paths: Vec::new(),
            exclude_paths: Vec::new(),
        }
    }
}

fn default_true() -> bool {
    true
}

fn default_version() -> u32 {
    1
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TheoremChallenge {
    pub name: String,
    #[serde(default)]
    pub open_namespaces: Vec<String>,
    pub statement: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FunctionObligation {
    pub function: String,
    pub theorems: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FunctionWaiver {
    pub function: String,
    pub owner: String,
    pub approved_by: String,
    pub reason: String,
    pub expires_at: String,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FormalContractFile {
    #[serde(default = "default_version")]
    pub version: u32,
    pub mode: VerificationMode,
    #[serde(default, rename = "crate")]
    pub crate_cfg: CrateConfig,
    #[serde(default)]
    pub lean: LeanConfig,
    #[serde(default)]
    pub runtime: RuntimeConfig,
    #[serde(default)]
    pub axioms: AxiomsConfig,
    #[serde(default)]
    pub coverage: CoverageConfig,
    #[serde(default)]
    pub callsite_policy: CallsitePolicyConfig,
    #[serde(default)]
    pub callsites: Vec<CallsiteObligationSpec>,
    #[serde(default)]
    pub spec_modules: Vec<SpecModuleDecl>,
    #[serde(default)]
    pub theorems: Vec<TheoremChallenge>,
    #[serde(default)]
    pub obligations: Vec<FunctionObligation>,
    #[serde(default)]
    pub waivers: Vec<FunctionWaiver>,
}

#[derive(Debug, Clone)]
pub struct ProtectedFileSnapshot {
    pub rel_path: String,
    pub abs_path: PathBuf,
    pub content: String,
    pub sha256: String,
}

#[derive(Debug, Clone)]
pub struct ResolvedContract {
    pub contract_path: PathBuf,
    pub base_dir: PathBuf,
    pub contract_sha256: String,
    pub mode: VerificationMode,
    pub manifest: PathBuf,
    pub manifest_rel: String,
    pub package: Option<String>,
    pub features: Vec<String>,
    pub no_default_features: bool,
    pub cfg: Vec<String>,
    pub require_lockfile: bool,
    pub include_namespaces: Option<String>,
    pub charon_args: Option<String>,
    pub aeneas_args: Option<String>,
    pub prelude: Option<ProtectedFileSnapshot>,
    pub helpers: Vec<ProtectedFileSnapshot>,
    pub specs: Vec<PathBuf>,
    pub keep_trait_impls: bool,
    pub extract_defs: Vec<String>,
    pub hax_timeout_secs: u64,
    pub lean_timeout_secs: u64,
    pub runtime: ResolvedRuntimeConfig,
    pub allowed_axioms: BTreeSet<String>,
    pub coverage: CoverageConfig,
    pub callsite_policy: CallsitePolicyConfig,
    pub callsites: Vec<CallsiteObligationSpec>,
    pub spec_modules: Vec<SpecModuleDecl>,
    pub theorems: Vec<TheoremChallenge>,
    pub obligations: BTreeMap<String, Vec<String>>,
    pub waivers: BTreeMap<String, FunctionWaiver>,
}

#[derive(Debug, Clone, Serialize)]
pub struct BaselineAudit {
    pub baseline_attested: bool,
    pub baseline_contract_sha256: Option<String>,
    pub candidate_contract_sha256: Option<String>,
    pub passed: bool,
    pub violations: Vec<String>,
}

fn parse_and_validate_contract_file(path: &Path) -> Result<(FormalContractFile, String)> {
    let raw = fs::read_to_string(path)
        .with_context(|| format!("failed to read formal contract {}", path.display()))?;
    let parsed: FormalContractFile = toml::from_str(&raw)
        .with_context(|| format!("failed to parse formal contract TOML {}", path.display()))?;
    if parsed.version != 1 {
        bail!(
            "unsupported formal contract version {} in {} (expected 1)",
            parsed.version,
            path.display()
        );
    }
    if !parsed.mode.is_strict_or_higher() {
        bail!(
            "formal contract {} must declare mode = \"strict\" or \"critical\" (found `{}`)",
            path.display(),
            parsed.mode
        );
    }
    Ok((parsed, sha256_bytes(raw.as_bytes())))
}

struct ValidatedContractDeps {
    allowed_axioms: BTreeSet<String>,
    obligations: BTreeMap<String, Vec<String>>,
    waivers: BTreeMap<String, FunctionWaiver>,
    prelude: Option<ProtectedFileSnapshot>,
    helpers: Vec<ProtectedFileSnapshot>,
    specs: Vec<PathBuf>,
    runtime: ResolvedRuntimeConfig,
}

fn validate_contract_callsite_sections(parsed: &FormalContractFile) -> Result<()> {
    let known_theorems: BTreeSet<&str> = parsed.theorems.iter().map(|t| t.name.as_str()).collect();
    validate_callsite_contract_specs(&parsed.callsites, &known_theorems)?;
    crate::callsite::modules::validate_spec_modules(&parsed.spec_modules, &known_theorems)
}

fn resolve_contract_deps(
    base_dir: &Path,
    parsed: &FormalContractFile,
) -> Result<ValidatedContractDeps> {
    let allowed_axioms = resolve_contract_axioms(&parsed.axioms.allowed)?;
    validate_theorems(&parsed.theorems)?;
    let obligations = validate_obligations(&parsed.obligations, &parsed.theorems)?;
    validate_contract_callsite_sections(parsed)?;
    let waivers = validate_waivers(&parsed.waivers, &obligations)?;
    let prelude = load_optional_snapshot(base_dir, parsed.lean.prelude.as_deref())?;
    let helpers = load_snapshots(base_dir, &parsed.lean.helpers)?;
    let specs = resolve_contract_specs_with_modules(base_dir, &parsed.lean, &parsed.spec_modules)?;
    let runtime = resolve_runtime_config(
        base_dir,
        parsed.lean.runtime_profile,
        &parsed.runtime,
        None,
        None,
    )?;
    Ok(ValidatedContractDeps {
        allowed_axioms,
        obligations,
        waivers,
        prelude,
        helpers,
        specs,
        runtime,
    })
}

pub fn load_formal_contract(path: &Path) -> Result<ResolvedContract> {
    let (parsed, contract_sha256) = parse_and_validate_contract_file(path)?;
    let base_dir = infer_contract_base_dir(path);
    let deps = resolve_contract_deps(&base_dir, &parsed)?;
    let (manifest, manifest_rel) = resolve_manifest_paths(&base_dir, &parsed.crate_cfg.manifest);

    Ok(ResolvedContract {
        contract_path: path.to_path_buf(),
        base_dir,
        contract_sha256,
        mode: parsed.mode,
        manifest,
        manifest_rel,
        package: parsed.crate_cfg.package,
        features: parsed.crate_cfg.features,
        no_default_features: parsed.crate_cfg.no_default_features,
        cfg: parsed.crate_cfg.cfg,
        require_lockfile: parsed.crate_cfg.require_lockfile,
        include_namespaces: parsed.crate_cfg.include_namespaces,
        charon_args: parsed.crate_cfg.charon_args,
        aeneas_args: parsed.crate_cfg.aeneas_args,
        prelude: deps.prelude,
        helpers: deps.helpers,
        specs: deps.specs,
        keep_trait_impls: parsed.lean.keep_trait_impls,
        extract_defs: parsed.lean.extract_defs,
        hax_timeout_secs: parsed
            .lean
            .hax_timeout_secs
            .unwrap_or(DEFAULT_HAX_TIMEOUT_SECS),
        lean_timeout_secs: parsed
            .lean
            .lean_timeout_secs
            .unwrap_or(DEFAULT_LEAN_TIMEOUT_SECS),
        runtime: deps.runtime,
        allowed_axioms: deps.allowed_axioms,
        coverage: parsed.coverage,
        callsite_policy: parsed.callsite_policy,
        callsites: parsed.callsites,
        spec_modules: parsed.spec_modules,
        theorems: parsed.theorems,
        obligations: deps.obligations,
        waivers: deps.waivers,
    })
}

fn infer_contract_base_dir(path: &Path) -> PathBuf {
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let name = parent.file_name().and_then(|n| n.to_str());
    if matches!(name, Some(".harness-gate") | Some("proofs")) {
        parent.parent().unwrap_or(parent).to_path_buf()
    } else {
        parent.to_path_buf()
    }
}

fn resolve_contract_axioms(raw: &Option<Vec<String>>) -> Result<BTreeSet<String>> {
    let defaults: Vec<String> = DEFAULT_ALLOWED_AXIOMS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let list = raw.as_ref().unwrap_or(&defaults);
    validate_allowlist(list)
}

fn validate_theorems(theorems: &[TheoremChallenge]) -> Result<()> {
    if theorems.is_empty() {
        bail!("formal contract must declare at least one `[[theorems]]` entry");
    }
    let mut seen = BTreeSet::new();
    for thm in theorems {
        let name = thm.name.trim();
        if name.is_empty() {
            bail!("formal contract contains a theorem with an empty name");
        }
        if name == STARTER_THEOREM_NAME {
            bail!(
                "`{STARTER_THEOREM_NAME}` is forbidden in strict/critical formal contracts; replace it with real specification theorems"
            );
        }
        if !seen.insert(name.to_string()) {
            bail!("duplicate theorem `{name}` in formal contract");
        }
        validate_sorry_free_statement(name, &thm.statement)?;
    }
    Ok(())
}

pub fn validate_sorry_free_statement(name: &str, statement: &str) -> Result<()> {
    let trimmed = statement.trim();
    if trimmed.is_empty() {
        bail!("theorem `{name}` has an empty statement");
    }
    if trimmed.contains(":= by") || trimmed.contains(":=") {
        bail!(
            "theorem `{name}` statement in contract must contain only signature/proposition without `:=` proof body"
        );
    }
    for token in [
        "sorry",
        "sorryAx",
        "admit",
        "axiom",
        "opaque",
        "native_decide",
    ] {
        if contains_word(trimmed, token) {
            bail!("theorem `{name}` statement must not contain `{token}`");
        }
    }
    Ok(())
}

fn contains_word(text: &str, word: &str) -> bool {
    text.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|tok| tok == word)
}

fn validate_obligations(
    obligations: &[FunctionObligation],
    theorems: &[TheoremChallenge],
) -> Result<BTreeMap<String, Vec<String>>> {
    let known: BTreeSet<&str> = theorems.iter().map(|t| t.name.as_str()).collect();
    let mut map = BTreeMap::new();
    for entry in obligations {
        let func = entry.function.trim();
        if func.is_empty() || !func.contains("::") {
            bail!(
                "obligation function `{func}` must be a module-qualified Rust path (e.g. `crate_name::mod::fn`)"
            );
        }
        if entry.theorems.is_empty() {
            bail!("obligation for `{func}` must list at least one theorem");
        }
        for thm in &entry.theorems {
            if !known.contains(thm.as_str()) {
                bail!("obligation for `{func}` references unknown theorem `{thm}`");
            }
        }
        if map
            .insert(func.to_string(), entry.theorems.clone())
            .is_some()
        {
            bail!("duplicate obligation entry for function `{func}`");
        }
    }
    Ok(map)
}

fn validate_waivers(
    waivers: &[FunctionWaiver],
    obligations: &BTreeMap<String, Vec<String>>,
) -> Result<BTreeMap<String, FunctionWaiver>> {
    let mut map = BTreeMap::new();
    for waiver in waivers {
        let func = waiver.function.trim();
        if func.is_empty() || !func.contains("::") {
            bail!("waiver function `{func}` must be a module-qualified Rust path");
        }
        if obligations.contains_key(func) {
            bail!("function `{func}` cannot be declared in both `obligations` and `waivers`");
        }
        if map.insert(func.to_string(), waiver.clone()).is_some() {
            bail!("duplicate waiver entry for function `{func}`");
        }
    }
    Ok(map)
}

pub fn validate_waiver_runtime(waiver: &FunctionWaiver, now_unix_secs: i64) -> Option<String> {
    if waiver.owner.trim().is_empty()
        || waiver.approved_by.trim().is_empty()
        || waiver.reason.trim().is_empty()
    {
        return Some(format!(
            "waiver for `{}` is missing required owner, approved_by, or reason",
            waiver.function
        ));
    }
    if waiver.owner.trim() == waiver.approved_by.trim() {
        return Some(format!(
            "waiver for `{}` is self-approved (`owner == approved_by == {}`)",
            waiver.function,
            waiver.owner.trim()
        ));
    }
    let expires = match parse_rfc3339_unix_secs(&waiver.expires_at) {
        Ok(ts) => ts,
        Err(err) => {
            return Some(format!(
                "waiver for `{}` has invalid RFC3339 expires_at `{}`: {err}",
                waiver.function, waiver.expires_at
            ));
        }
    };
    if now_unix_secs >= expires {
        return Some(format!(
            "waiver for `{}` expired at `{}`",
            waiver.function, waiver.expires_at
        ));
    }
    None
}

pub fn current_unix_secs() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0)
}

/// Parse strict RFC3339 timestamps (`YYYY-MM-DDTHH:MM:SSZ` or `±HH:MM`) into UTC Unix seconds.
pub fn parse_rfc3339_unix_secs(input: &str) -> Result<i64> {
    let s = input.trim();
    validate_rfc3339_delimiters(s)?;
    let (year, month, day) = parse_rfc3339_ymd(s)?;
    let (hour, minute, second) = parse_rfc3339_hms(s)?;
    validate_calendar_time(year, month, day, hour, minute, second)?;

    let tz_part = strip_fractional_seconds(&s[19..])?;
    let tz_offset_secs = parse_tz_offset(tz_part)?;
    let days = days_from_civil(year, month, day);
    let local_secs =
        days * 86_400 + i64::from(hour) * 3_600 + i64::from(minute) * 60 + i64::from(second);
    Ok(local_secs - tz_offset_secs)
}

fn validate_rfc3339_delimiters(s: &str) -> Result<()> {
    if s.len() < 20 {
        bail!("timestamp too short");
    }
    let bytes = s.as_bytes();
    let date_ok = bytes[4] == b'-' && bytes[7] == b'-';
    let time_ok = matches!(bytes[10], b'T' | b't') && bytes[13] == b':' && bytes[16] == b':';
    if !date_ok || !time_ok {
        bail!("expected YYYY-MM-DDTHH:MM:SS(Z|±HH:MM)");
    }
    Ok(())
}

fn parse_rfc3339_ymd(s: &str) -> Result<(i64, u32, u32)> {
    Ok((s[0..4].parse()?, s[5..7].parse()?, s[8..10].parse()?))
}

fn parse_rfc3339_hms(s: &str) -> Result<(u32, u32, u32)> {
    Ok((s[11..13].parse()?, s[14..16].parse()?, s[17..19].parse()?))
}

fn validate_calendar_time(
    year: i64,
    month: u32,
    day: u32,
    hour: u32,
    minute: u32,
    second: u32,
) -> Result<()> {
    if !(1..=12).contains(&month) {
        bail!("month out of range");
    }
    let max_day = days_in_month(year, month);
    if !(1..=max_day).contains(&day) {
        bail!("day out of range");
    }
    if hour > 23 || minute > 59 || second > 59 {
        bail!("time of day out of range");
    }
    Ok(())
}

fn is_leap_year(year: i64) -> bool {
    (year % 4 == 0 && year % 100 != 0) || (year % 400 == 0)
}

fn days_in_month(year: i64, month: u32) -> u32 {
    match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => {
            if is_leap_year(year) {
                29
            } else {
                28
            }
        }
        _ => 0,
    }
}

fn strip_fractional_seconds(tail: &str) -> Result<&str> {
    if let Some(rest) = tail.strip_prefix('.') {
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        if digits == 0 {
            bail!("empty fractional seconds");
        }
        Ok(&rest[digits..])
    } else {
        Ok(tail)
    }
}

fn parse_tz_sign(byte: u8) -> Result<i64> {
    match byte {
        b'+' => Ok(1),
        b'-' => Ok(-1),
        _ => bail!("invalid timezone sign"),
    }
}

fn parse_tz_hm(tz: &str) -> Result<(i64, i64)> {
    let h: i64 = tz[1..3].parse()?;
    let m: i64 = tz[4..6].parse()?;
    if h > 23 || m > 59 {
        bail!("timezone offset out of range");
    }
    Ok((h, m))
}

fn parse_tz_offset(tz: &str) -> Result<i64> {
    if tz == "Z" || tz == "z" {
        return Ok(0);
    }
    if tz.len() != 6 || tz.as_bytes()[3] != b':' {
        bail!("invalid timezone offset `{tz}`");
    }
    let sign = parse_tz_sign(tz.as_bytes()[0])?;
    let (h, m) = parse_tz_hm(tz)?;
    Ok(sign * (h * 3_600 + m * 60))
}

fn days_from_civil(year: i64, month: u32, day: u32) -> i64 {
    let y = year - if month <= 2 { 1 } else { 0 };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = y - era * 400;
    let m = i64::from(month);
    let d = i64::from(day);
    let doy = (153 * (m + if m > 2 { -3 } else { 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

mod baseline;
pub use baseline::*;

#[cfg(test)]
mod tests;
