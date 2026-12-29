use crate::runtime::{sha256_bytes, ResolvedRuntimeConfig, RuntimeProfile};
use crate::scaffold::run_scaffold;
use crate::toolchain::{discover_toolchain, format_doctor_report, run_doctor_for_profile};
use crate::verify::run_verify;
use clap::{Args, Parser, Subcommand, ValueEnum};
use serde::{Deserialize, Serialize};
use std::fmt;
use std::path::PathBuf;
use std::process::ExitCode;

#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, ValueEnum, Serialize, Deserialize,
)]
#[serde(rename_all = "lowercase")]
pub enum VerificationMode {
    #[default]
    Lightweight,
    Strict,
    Critical,
}

impl VerificationMode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Lightweight => "lightweight",
            Self::Strict => "strict",
            Self::Critical => "critical",
        }
    }

    pub fn is_strict_or_higher(self) -> bool {
        matches!(self, Self::Strict | Self::Critical)
    }
}

impl fmt::Display for VerificationMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Parser)]
#[command(
    name = "gateprobes-rust-lean",
    version,
    about = "Pure-Rust Rust -> Lean 4 formal verification plugin for Harness-Gate"
)]
pub struct Cli {
    #[command(flatten)]
    pub toolchain: ToolchainArgs,

    #[command(subcommand)]
    pub command: Command,
}

#[derive(Debug, Clone, Default, Args)]
pub struct ToolchainArgs {
    /// Directory containing cargo-hax, lean (e.g. lean-*/bin/lean), and optional cache/.
    #[arg(long, global = true, env = "RUST_LEAN_TOOLS_DIR")]
    pub tools_dir: Option<PathBuf>,

    /// Directory containing cached hax tools (XDG_CACHE_HOME or the hax cache dir).
    #[arg(long, global = true, env = "HAX_CACHE_DIR")]
    pub hax_cache_dir: Option<PathBuf>,

    /// Directory containing offline frozen Lean runtime packages for `aeneas_core`.
    #[arg(long, global = true, env = "RUST_LEAN_RUNTIME_DIR")]
    pub runtime_bundle: Option<PathBuf>,

    /// Path to a `gateprobes-tool-lock/v1` JSON/TOML file pinning tool versions and SHA-256 digests.
    #[arg(long, global = true, env = "RUST_LEAN_TOOL_LOCK")]
    pub tool_lock: Option<PathBuf>,

    /// Optional directory for controlled offline extraction & Model.olean build cache (G4).
    #[arg(long, global = true, env = "RUST_LEAN_CACHE_DIR")]
    pub cache_dir: Option<PathBuf>,

    /// Explicit path to the cargo-hax executable.
    #[arg(long, global = true)]
    pub cargo_hax: Option<PathBuf>,

    /// Explicit path to the lean executable.
    #[arg(long, global = true)]
    pub lean: Option<PathBuf>,

    /// Explicit path to the lake executable (required in strict/critical modes).
    #[arg(long, global = true)]
    pub lake: Option<PathBuf>,

    /// Explicit path to the bwrap sandbox executable (required in strict/critical modes).
    #[arg(long, global = true)]
    pub bwrap: Option<PathBuf>,

    /// Explicit path to the nanoda_bin external Lean kernel (required in critical mode).
    #[arg(long, global = true)]
    pub nanoda: Option<PathBuf>,

    /// Explicit path to the cargo executable.
    #[arg(long, global = true)]
    pub cargo: Option<PathBuf>,

    /// Explicit path to the rustc executable.
    #[arg(long, global = true)]
    pub rustc: Option<PathBuf>,
}

#[derive(Debug, Subcommand)]
pub enum Command {
    /// Extract Rust to Lean 4 via cargo-hax, verify proofs, and enforce kernel axiom allowlist.
    Verify(Box<VerifyArgs>),
    /// Check required formal verification tools for the requested verification mode.
    Doctor(DoctorArgs),
    /// Scaffold starter Lean proof files, lean-formal.toml, and audit rules for a Rust project.
    Scaffold(ScaffoldArgs),
}

#[derive(Debug, Clone, Args)]
pub struct VerifyArgs {
    /// Path to .harness-gate/lean-formal.toml configuration file.
    #[arg(long)]
    pub config: Option<PathBuf>,

    /// Verification mode (`lightweight`, `strict`, or `critical`).
    #[arg(long, value_enum)]
    pub mode: Option<VerificationMode>,

    /// Lean runtime profile (`minimal_prelude` or `aeneas_core`).
    #[arg(long, value_enum)]
    pub runtime_profile: Option<RuntimeProfile>,

    /// Path to the sorry-free protected formal contract TOML (for strict/critical modes).
    #[arg(long)]
    pub contract: Option<PathBuf>,

    /// Host-pinned trusted baseline contract TOML (e.g. from base SHA) for anti-downgrade checks.
    #[arg(long)]
    pub baseline_contract: Option<PathBuf>,

    /// Fail closed if `--baseline-contract` is not supplied (recommended for CI).
    #[arg(long)]
    pub require_baseline: bool,

    /// Path to the Rust Cargo.toml manifest.
    #[arg(long)]
    pub manifest: Option<PathBuf>,

    /// Optional package or crate name inside a Cargo workspace.
    #[arg(long, alias = "crate")]
    pub package: Option<String>,

    /// Cargo feature(s) to activate for target crate extraction (comma-separated or repeatable).
    #[arg(long = "features", alias = "feature", value_delimiter = ',')]
    pub features: Vec<String>,

    /// Do not activate the target crate's `default` feature during extraction.
    #[arg(long)]
    pub no_default_features: bool,

    /// Explicit Rust `--cfg` flag(s) to pass during extraction (e.g. `my_mode` or `tier="pro"`).
    #[arg(long = "cfg")]
    pub cfgs: Vec<String>,

    /// Fail closed if `Cargo.lock` is missing (otherwise enforced automatically whenever present).
    #[arg(long)]
    pub require_lockfile: bool,

    /// Optional namespace filter passed to `cargo hax into -i <expr> lean`.
    #[arg(short = 'i', long)]
    pub include_namespaces: Option<String>,

    /// Optional extra arguments forwarded via `--charon-args`.
    #[arg(long)]
    pub charon_args: Option<String>,

    /// Optional extra arguments forwarded via `--aeneas-args`.
    #[arg(long)]
    pub aeneas_args: Option<String>,

    /// Optional Lean prelude file prepended before extracted Rust definitions.
    #[arg(long)]
    pub prelude: Option<PathBuf>,

    /// Shared Lean specification helper file(s) included in the trusted model.
    #[arg(long = "helper")]
    pub helpers: Vec<PathBuf>,

    /// Lean specification file(s) containing theorems and proofs.
    #[arg(long = "spec")]
    pub specs: Vec<PathBuf>,

    /// Required theorem name(s). If omitted in lightweight mode, auto-discovered from `#print axioms`.
    #[arg(long = "theorem")]
    pub theorems: Vec<String>,

    /// Allowed Lean kernel axiom(s). Defaults to propext, Classical.choice, Quot.sound.
    #[arg(long = "allow-axiom")]
    pub allow_axioms: Vec<String>,

    /// Keep trait impl declarations emitted by Aeneas instead of filtering CoreModels impls.
    #[arg(long)]
    pub keep_trait_impls: bool,

    /// Optional list of extracted function names to include (in addition to all types).
    #[arg(long = "extract-def")]
    pub extract_defs: Vec<String>,

    /// Timeout in seconds for `cargo hax into lean` extraction.
    #[arg(long)]
    pub hax_timeout_secs: Option<u64>,

    /// Timeout in seconds for `lean` / `lake comparator` verification.
    #[arg(long)]
    pub lean_timeout_secs: Option<u64>,

    /// Enable dependency-driven incremental Lean sub-module `.olean` reuse (falls back to full-group on any unknown dep, version mismatch, or cache issue).
    #[arg(long)]
    pub incremental: bool,
}

#[derive(Debug, Clone, Copy, ValueEnum)]
pub enum OutputFormat {
    Json,
    Text,
}

#[derive(Debug, Clone, Args)]
pub struct DoctorArgs {
    /// Output format (`json` or `text`).
    #[arg(long, value_enum, default_value_t = OutputFormat::Json)]
    pub format: OutputFormat,

    /// Verification mode whose toolchain prerequisites should be checked.
    #[arg(long, value_enum, default_value_t = VerificationMode::Lightweight)]
    pub mode: VerificationMode,

    /// Lean runtime profile whose offline dependencies should be checked.
    #[arg(long, value_enum, default_value_t = RuntimeProfile::MinimalPrelude)]
    pub runtime_profile: RuntimeProfile,

    /// Optional symbol(s) to probe via Lean `#check` under the selected runtime profile.
    #[arg(long = "check-symbol")]
    pub check_symbols: Vec<String>,
}

#[derive(Debug, Clone, Args)]
pub struct ScaffoldArgs {
    /// Target project root directory.
    #[arg(long, default_value = ".")]
    pub project_root: PathBuf,

    /// Rust crate name to reference in scaffolded Lean specs (defaults to Cargo.toml package name).
    #[arg(long)]
    pub crate_name: Option<String>,

    /// Overwrite existing scaffold files if present.
    #[arg(long)]
    pub force: bool,

    /// Skip writing or updating `.harness-gate/audit.toml`.
    #[arg(long)]
    pub skip_audit: bool,
}

pub fn run_from_cli(cli: Cli) -> ExitCode {
    exit_code_from_result(dispatch(cli))
}

fn exit_code_from_result(res: anyhow::Result<bool>) -> ExitCode {
    match res {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(err) => {
            eprintln!("error: {err:#}");
            ExitCode::from(2)
        }
    }
}

pub fn dispatch(cli: Cli) -> anyhow::Result<bool> {
    match cli.command {
        Command::Doctor(args) => dispatch_doctor(&cli.toolchain, &args),
        Command::Scaffold(args) => dispatch_scaffold(&args),
        Command::Verify(args) => dispatch_verify(&args, &cli.toolchain),
    }
}

fn dispatch_doctor(toolchain_args: &ToolchainArgs, args: &DoctorArgs) -> anyhow::Result<bool> {
    let toolchain = discover_toolchain(toolchain_args);
    let runtime_cfg = build_doctor_runtime_config(toolchain_args, args)?;
    let report = run_doctor_for_profile(&toolchain, args.mode, &runtime_cfg);
    println!("{}", format_doctor_report(&report, args)?);
    Ok(report.healthy)
}

fn build_doctor_runtime_config(
    toolchain_args: &ToolchainArgs,
    args: &DoctorArgs,
) -> anyhow::Result<ResolvedRuntimeConfig> {
    let mut runtime_cfg = ResolvedRuntimeConfig::for_profile(args.runtime_profile);
    runtime_cfg.bundle_dir = toolchain_args.runtime_bundle.clone();
    runtime_cfg.required_symbols = args.check_symbols.clone();
    if let Some(lock_path) = &toolchain_args.tool_lock {
        let bytes = std::fs::read(lock_path).map_err(|e| {
            anyhow::anyhow!("failed to read tool_lock {}: {e}", lock_path.display())
        })?;
        runtime_cfg.tool_lock_path = Some(lock_path.clone());
        runtime_cfg.tool_lock_sha256 = Some(sha256_bytes(&bytes));
    }
    Ok(runtime_cfg)
}

fn dispatch_scaffold(args: &ScaffoldArgs) -> anyhow::Result<bool> {
    let report = run_scaffold(args)?;
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(true)
}

fn dispatch_verify(args: &VerifyArgs, toolchain: &ToolchainArgs) -> anyhow::Result<bool> {
    let report = run_verify(args, toolchain)?;
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(report.passed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn exit_code_from_result_maps_ok_and_err() {
        assert_eq!(exit_code_from_result(Ok(true)), ExitCode::SUCCESS);
        assert_eq!(exit_code_from_result(Ok(false)), ExitCode::from(1));
        assert_eq!(
            exit_code_from_result(Err(anyhow::anyhow!("boom"))),
            ExitCode::from(2)
        );
    }

    #[test]
    fn build_doctor_runtime_config_reads_tool_lock_and_rejects_missing() {
        let dir = tempdir().unwrap();
        let lock_path = dir.path().join("tool.lock");
        std::fs::write(&lock_path, b"lock-bytes").unwrap();

        let args = DoctorArgs {
            format: OutputFormat::Json,
            mode: VerificationMode::Lightweight,
            runtime_profile: RuntimeProfile::MinimalPrelude,
            check_symbols: vec!["Nat".into()],
        };
        let tc = ToolchainArgs {
            tool_lock: Some(lock_path.clone()),
            ..ToolchainArgs::default()
        };
        let cfg = build_doctor_runtime_config(&tc, &args).unwrap();
        assert_eq!(cfg.tool_lock_path, Some(lock_path));
        assert_eq!(cfg.tool_lock_sha256, Some(sha256_bytes(b"lock-bytes")));
        assert_eq!(cfg.required_symbols, vec!["Nat"]);

        let missing_tc = ToolchainArgs {
            tool_lock: Some(dir.path().join("missing.lock")),
            ..ToolchainArgs::default()
        };
        assert!(build_doctor_runtime_config(&missing_tc, &args)
            .unwrap_err()
            .to_string()
            .contains("failed to read tool_lock"));
    }

    #[test]
    fn run_from_cli_and_dispatch_cover_scaffold_doctor_and_verify_error() {
        let dir = tempdir().unwrap();
        let scaffold_cli = Cli {
            toolchain: ToolchainArgs::default(),
            command: Command::Scaffold(ScaffoldArgs {
                project_root: dir.path().to_path_buf(),
                crate_name: Some("demo-pkg".into()),
                force: false,
                skip_audit: true,
            }),
        };
        assert_eq!(run_from_cli(scaffold_cli), ExitCode::SUCCESS);
        assert!(dir.path().join("proofs/Spec.lean").is_file());

        let doctor_cli = Cli {
            toolchain: ToolchainArgs::default(),
            command: Command::Doctor(DoctorArgs {
                format: OutputFormat::Text,
                mode: VerificationMode::Lightweight,
                runtime_profile: RuntimeProfile::MinimalPrelude,
                check_symbols: Vec::new(),
            }),
        };
        // Doctor returns Ok(healthy) without failing.
        assert!(dispatch(doctor_cli).is_ok());

        let verify_cli = Cli {
            toolchain: ToolchainArgs::default(),
            command: Command::Verify(Box::new(VerifyArgs {
                config: Some(dir.path().join("missing.toml")),
                mode: None,
                runtime_profile: None,
                contract: None,
                baseline_contract: None,
                require_baseline: false,
                manifest: None,
                package: None,
                features: Vec::new(),
                no_default_features: false,
                cfgs: Vec::new(),
                require_lockfile: false,
                include_namespaces: None,
                charon_args: None,
                aeneas_args: None,
                prelude: None,
                helpers: Vec::new(),
                specs: Vec::new(),
                theorems: Vec::new(),
                allow_axioms: Vec::new(),
                keep_trait_impls: false,
                extract_defs: Vec::new(),
                hax_timeout_secs: None,
                lean_timeout_secs: None,
                incremental: false,
            })),
        };
        assert!(dispatch(verify_cli).is_err());
    }
}
