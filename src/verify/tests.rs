#![cfg(test)]

use super::*;
use crate::cli::{ToolchainArgs, VerificationMode, VerifyArgs};
use crate::contract::{CoverageConfig, TheoremChallenge};
use crate::coverage::{CoverageSummary, FunctionCoverageRecord, PendingObligation};
use crate::diagnostics::StageStatus;
use crate::process::CommandOutput;
use crate::runtime::RuntimeProfile;
use std::collections::BTreeSet;
use tempfile::tempdir;

fn write_exec(path: &Path, script: &str) {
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
if [ "$1" = "--version" ]; then echo "bubblewrap 0.9.0"; exit 0; fi
WORK=""
HAS_DD=0
for x in "$@"; do
  if [ "$x" = "--" ]; then HAS_DD=1; break; fi
done
if [ "$HAS_DD" -eq 0 ]; then exit 0; fi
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

fn empty_verify_args() -> VerifyArgs {
    VerifyArgs {
        config: None,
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
        hax_timeout_secs: Some(30),
        lean_timeout_secs: Some(30),
        incremental: false,
    }
}

fn create_mini_rust_crate(dir: &Path) -> PathBuf {
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("proofs")).unwrap();
    let manifest = dir.join("Cargo.toml");
    fs::write(
        &manifest,
        "[package]\nname = \"mini_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        dir.join("src/lib.rs"),
        "pub fn add_one(x: u32) -> u32 {\n    x.wrapping_add(1)\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("proofs/Spec.lean"),
        "theorem t_ok : True := trivial\n#print axioms t_ok\n",
    )
    .unwrap();
    fs::write(dir.join("proofs/Helper.lean"), "def h_ok : Nat := 1\n").unwrap();
    manifest
}

fn create_fake_verify_tools(
    tools_root: &Path,
    hax_exit: i32,
    hax_emit_lean: bool,
    lean_script: &str,
    lake_script: &str,
) -> ToolchainArgs {
    let bin = tools_root.join("bin");
    let lean_sys = tools_root.join("lean-4.36.0-linux/bin");
    fs::create_dir_all(&bin).unwrap();
    fs::create_dir_all(&lean_sys).unwrap();

    let hax_body = if hax_emit_lean {
        format!(
            r#"#!/bin/sh
if [ "$1" = "--version" ]; then echo "hax version=0.5.1"; exit 0; fi
mkdir -p proofs/lean/Mini_demo/Extraction
cat > proofs/lean/Mini_demo/Extraction/Mini_demo.lean <<'EOF'
namespace mini_demo
def add_one (x : UInt32) : UInt32 := x + 1
end mini_demo
EOF
exit {hax_exit}
"#
        )
    } else {
        format!(
            "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo 'hax version=0.5.1'; exit 0; fi\necho 'error: hax failed' >&2\nexit {hax_exit}\n"
        )
    };
    write_exec(&bin.join("cargo-hax"), &hax_body);
    write_exec(&bin.join("charon"), "#!/bin/sh\necho '0.1.333'\n");
    write_exec(&bin.join("aeneas"), "#!/bin/sh\necho 'aeneas build-1'\n");
    write_exec(&bin.join("bwrap"), FAKE_BWRAP_SH);
    write_exec(&lean_sys.join("lean"), lean_script);
    write_exec(
        &lean_sys.join("leanexport"),
        "#!/bin/sh\necho \"EXPORT:$1\"\nexit 0\n",
    );
    write_exec(&lean_sys.join("lake"), lake_script);
    write_exec(
        &lean_sys.join("nanoda_bin"),
        "#!/bin/sh\necho 'nanoda_bin 0.4.17'\nexit 0\n",
    );

    ToolchainArgs {
        tools_dir: Some(tools_root.to_path_buf()),
        cargo_hax: Some(bin.join("cargo-hax")),
        lean: Some(lean_sys.join("lean")),
        lake: Some(lean_sys.join("lake")),
        bwrap: Some(bin.join("bwrap")),
        nanoda: Some(lean_sys.join("nanoda_bin")),
        ..ToolchainArgs::default()
    }
}

const LEAN_PASS_SH: &str = r#"#!/bin/sh
if [ "$1" = "--version" ]; then echo "Lean (version 4.36.0)"; exit 0; fi
if [ "$1" = "--stdin" ]; then cat >/dev/null; exit 0; fi
OUT=""
SRC=""
while [ "$#" -gt 0 ]; do
  if [ "$1" = "-o" ]; then OUT="$2"; shift 2
  else SRC="$1"; shift
  fi
done
[ -n "$OUT" ] && printf 'OLEAN:%s' "$SRC" > "$OUT"
if [ "$SRC" = "Challenge.lean" ]; then
  echo "info: Challenge.lean:9:0: GATE_TYPE_CONSTS t_ok [mini_demo.add_one, True]"
else
  echo "'t_ok' depends on axioms: [propext]"
fi
exit 0
"#;

const LAKE_CRITICAL_PASS_SH: &str = concat!(
    "#!/bin/sh\n",
    "if [ \"$1\" = \"--version\" ]; then echo 'Lake version 5.0.0'; exit 0; fi\n",
    "echo 'Running nanoda kernel on solution'\n",
    "echo 'nanoda kernel accepts the solution'\n",
    "echo 'Running Lean default kernel on solution'\n",
    "echo 'Lean default kernel accepts the solution'\n",
    "echo 'Your solution is okay!'\n",
    "exit 0\n"
);

#[test]
fn run_verify_lightweight_offline_end_to_end_cache_and_failure_modes() {
    let dir = tempdir().unwrap();
    let crate_dir = dir.path().join("crate");
    let manifest = create_mini_rust_crate(&crate_dir);
    let tools_dir = dir.path().join("tools");
    let mut tc_args =
        create_fake_verify_tools(&tools_dir, 0, true, LEAN_PASS_SH, LAKE_CRITICAL_PASS_SH);
    let cache_dir = dir.path().join("cache");
    tc_args.cache_dir = Some(cache_dir.clone());

    let mut args = empty_verify_args();
    args.manifest = Some(manifest.clone());
    args.helpers = vec![crate_dir.join("proofs/Helper.lean")];
    args.specs = vec![crate_dir.join("proofs/Spec.lean")];

    // 1) Cold lightweight pass with cache enabled
    let report = run_verify(&args, &tc_args).unwrap();
    assert!(
        report.passed,
        "errors={:?}, diag={}",
        report.errors, report.diagnostics
    );
    assert!(report.diagnostic_only);
    assert_eq!(report.summary.diagnostic_passed_theorems, 1);
    assert_eq!(report.cache.extract.status, "miss");
    assert_eq!(report.cache.model.status, "not_applicable");
    assert!(report.cache.verification_scope_sha256.is_some());

    // 2) Warm lightweight pass hits extract cache
    let warm = run_verify(&args, &tc_args).unwrap();
    assert!(warm.passed, "warm errors={:?}", warm.errors);
    assert_eq!(warm.cache.extract.status, "hit");

    // 3) Compat alias injection rejected before extraction
    let bad_spec = crate_dir.join("proofs/BadInject.lean");
    fs::write(
        &bad_spec,
        "abbrev CoreModels.core.cmp.Ord.clamp := CoreModels.core.cmp.clamp\ntheorem t_ok : True := trivial\n",
    )
    .unwrap();
    let mut inject_args = args.clone();
    inject_args.specs = vec![bad_spec];
    let inject_rep = run_verify(&inject_args, &tc_args).unwrap();
    assert!(!inject_rep.passed);
    assert!(!inject_rep.structured_diagnostics.is_empty());

    // 4) Cache root inside workspace fails closed after workspace prep
    let mut bad_cache_tc = tc_args.clone();
    bad_cache_tc.cache_dir = Some(crate_dir.join("nested-cache"));
    let overlap_rep = run_verify(&args, &bad_cache_tc).unwrap();
    assert!(!overlap_rep.passed);
    assert_eq!(overlap_rep.cache.extract.status, "corrupted");

    // 5) Cache root overlapping configured runtime bundle fails precheck before workspace prep
    let rt_dir = dir.path().join("protected-rt");
    fs::create_dir_all(&rt_dir).unwrap();
    let mut rt_overlap_tc = tc_args.clone();
    rt_overlap_tc.runtime_bundle = Some(rt_dir.clone());
    rt_overlap_tc.cache_dir = Some(rt_dir.join("cache"));
    let precheck_rep = run_verify(&args, &rt_overlap_tc).unwrap();
    assert!(!precheck_rep.passed);
    assert_eq!(precheck_rep.cache.extract.status, "corrupted");

    // 6) Require baseline without baseline_contract -> baseline failure report
    let mut base_args = args.clone();
    base_args.require_baseline = true;
    let base_rep = run_verify(&base_args, &tc_args).unwrap();
    assert!(!base_rep.passed);
    assert!(base_rep.baseline_audit.is_some());
    assert!(!base_rep.baseline_audit.unwrap().passed);

    // 7) Hax extraction failure in lightweight mode
    let fail_tools = dir.path().join("tools-fail");
    let fail_tc =
        create_fake_verify_tools(&fail_tools, 1, false, LEAN_PASS_SH, LAKE_CRITICAL_PASS_SH);
    let fail_rep = run_verify(&args, &fail_tc).unwrap();
    assert!(!fail_rep.passed);
    assert_eq!(fail_rep.extract_exit_code, Some(1));

    // 8) Hax succeeds with exit 0 but emits no Lean -> assembly failure in lightweight mode
    let asm_tools = dir.path().join("tools-asm-fail");
    let asm_tc =
        create_fake_verify_tools(&asm_tools, 0, false, LEAN_PASS_SH, LAKE_CRITICAL_PASS_SH);
    let asm_rep = run_verify(&args, &asm_tc).unwrap();
    assert!(!asm_rep.passed);
    assert!(asm_rep.errors.iter().any(|e| !e.is_empty()));

    // 9) Lean exits non-zero in lightweight mode -> finalize_lightweight_lean failure path
    let lean_fail_tools = dir.path().join("tools-lean-fail");
    let lean_fail_tc = create_fake_verify_tools(
        &lean_fail_tools,
        0,
        true,
        "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo 'Lean (version 4.36.0)'; exit 0; fi\nif [ \"$1\" = \"--stdin\" ]; then cat >/dev/null; exit 0; fi\necho 'error: Verify.lean:3:0: tactic failed' >&2\nexit 1\n",
        LAKE_CRITICAL_PASS_SH,
    );
    let lean_fail_rep = run_verify(&args, &lean_fail_tc).unwrap();
    assert!(!lean_fail_rep.passed);
    assert_eq!(lean_fail_rep.lean_exit_code, Some(1));

    // 10) Multi-member Cargo workspace with explicit feature exercises workspace_members_closure & resolved_features
    let ws_root = dir.path().join("ws_proj");
    fs::create_dir_all(ws_root.join("dep_crate/src")).unwrap();
    fs::create_dir_all(ws_root.join("app_crate/src")).unwrap();
    fs::create_dir_all(ws_root.join("proofs")).unwrap();
    fs::write(
        ws_root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"dep_crate\", \"app_crate\"]\nresolver = \"2\"\n",
    )
    .unwrap();
    fs::write(
        ws_root.join("dep_crate/Cargo.toml"),
        "[package]\nname = \"dep_crate\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        ws_root.join("dep_crate/src/lib.rs"),
        "pub fn helper(x: u32) -> u32 { x }\n",
    )
    .unwrap();
    fs::write(
        ws_root.join("app_crate/Cargo.toml"),
        "[package]\nname = \"app_crate\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[features]\nextra = []\n[dependencies]\ndep_crate = { path = \"../dep_crate\" }\n",
    )
    .unwrap();
    fs::write(
        ws_root.join("app_crate/src/lib.rs"),
        "pub fn run(x: u32) -> u32 { dep_crate::helper(x) }\n",
    )
    .unwrap();
    let ws_spec = ws_root.join("proofs/Spec.lean");
    fs::write(
        &ws_spec,
        "theorem t_ok : True := trivial\n#print axioms t_ok\n",
    )
    .unwrap();
    let mut ws_args = empty_verify_args();
    ws_args.manifest = Some(ws_root.join("Cargo.toml"));
    ws_args.package = Some("app_crate".to_string());
    ws_args.features = vec!["extra".to_string()];
    ws_args.specs = vec![ws_spec];
    let ws_cfg = resolve_verify_config(&ws_args, &ws_root).unwrap();
    let ws_tc = discover_toolchain(&tc_args);
    let isolated_ws = prepare_isolated_crate_for_config(&ws_cfg, &ws_tc).unwrap();
    let (ws_doc, ws_rt) =
        run_doctor_with_inspection(&ws_tc, VerificationMode::Lightweight, &ws_cfg.runtime);
    let mut ws_inputs = safe_input_digests(&ws_cfg, &ws_doc, &ws_rt.report);
    attach_workspace_inputs(&mut ws_inputs, &isolated_ws);
    assert!(
        ws_inputs
            .workspace_members_closure
            .iter()
            .any(|m| m.contains("app_crate")),
        "members={:?}",
        ws_inputs.workspace_members_closure
    );
    assert!(
        ws_inputs
            .resolved_features
            .get("app_crate")
            .is_some_and(|f| f.contains(&"extra".to_string())),
        "features={:?}",
        ws_inputs.resolved_features
    );
}

#[test]
fn run_verify_critical_offline_end_to_end_and_strict_failures() {
    let dir = tempdir().unwrap();
    let crate_dir = dir.path().join("crate");
    create_mini_rust_crate(&crate_dir);

    let contract_path = crate_dir.join("formal-contract.toml");
    fs::write(
        &contract_path,
        r#"
version = 1
mode = "critical"

[crate]
manifest = "Cargo.toml"

[lean]
helpers = ["proofs/Helper.lean"]
specs = ["proofs/Spec.lean"]

[axioms]
allowed = ["propext", "Quot.sound"]

[coverage]
enabled = false

[[theorems]]
name = "t_ok"
open_namespaces = ["mini_demo"]
statement = "theorem t_ok : True"
"#,
    )
    .unwrap();

    let tools_dir = dir.path().join("tools");
    let mut tc_args =
        create_fake_verify_tools(&tools_dir, 0, true, LEAN_PASS_SH, LAKE_CRITICAL_PASS_SH);
    tc_args.cache_dir = Some(dir.path().join("cache"));

    let mut args = empty_verify_args();
    args.contract = Some(contract_path.clone());
    args.baseline_contract = Some(contract_path.clone());
    args.require_baseline = true;

    // 1) Critical mode end-to-end pass with cache + baseline
    let rep = run_verify(&args, &tc_args).unwrap();
    assert!(
        rep.passed,
        "errors={:?}, diag={}",
        rep.errors, rep.diagnostics
    );
    assert_eq!(rep.mode, VerificationMode::Critical);
    assert_eq!(rep.summary.verified_theorems, 1);
    assert!(rep.comparator.as_ref().unwrap().solution_okay);
    assert_eq!(
        rep.comparator.as_ref().unwrap().nanoda_kernel_accepted,
        Some(true)
    );

    // 2) Forbidden starter_identity theorem rejected in strict/critical mode
    let starter_spec = crate_dir.join("proofs/Starter.lean");
    fs::write(
        &starter_spec,
        "theorem starter_identity : True := trivial\n#print axioms starter_identity\n",
    )
    .unwrap();
    let mut starter_args = args.clone();
    starter_args.specs = vec![starter_spec];
    let starter_rep = run_verify(&starter_args, &tc_args).unwrap();
    assert!(!starter_rep.passed);
    assert!(starter_rep
        .errors
        .iter()
        .any(|e| e.contains("starter_identity")));

    // 3) Extraction failure in strict/critical mode
    let fail_tools = dir.path().join("tools-fail");
    let fail_tc =
        create_fake_verify_tools(&fail_tools, 1, false, LEAN_PASS_SH, LAKE_CRITICAL_PASS_SH);
    let ext_fail = run_verify(&args, &fail_tc).unwrap();
    assert!(!ext_fail.passed);
    assert_eq!(ext_fail.extract_exit_code, Some(1));

    // 4) Assembly failure in strict/critical mode (exit 0, no Lean emitted)
    let asm_tools = dir.path().join("tools-asm");
    let asm_tc =
        create_fake_verify_tools(&asm_tools, 0, false, LEAN_PASS_SH, LAKE_CRITICAL_PASS_SH);
    let asm_fail = run_verify(&args, &asm_tc).unwrap();
    assert!(!asm_fail.passed);

    // 5) Missing candidate contract against baseline triggers baseline failure
    let mut missing_cand = empty_verify_args();
    missing_cand.contract = Some(crate_dir.join("deleted-contract.toml"));
    missing_cand.baseline_contract = Some(contract_path);
    let missing_rep = run_verify(&missing_cand, &tc_args).unwrap();
    assert!(!missing_rep.passed);
}

#[test]
fn strict_stages_coverage_diagnostics_prelude_and_lightweight_edge_helpers() {
    let dir = tempdir().unwrap();

    // load_prelude branches: builtin MinimalPrelude, builtin AeneasCore, custom with/without import Aeneas
    let mut cfg = ResolvedVerifyConfig {
        mode: VerificationMode::Lightweight,
        base_dir: dir.path().to_path_buf(),
        manifest: dir.path().join("Cargo.toml"),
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
        required_theorems: vec!["t_ok".to_string()],
        allowed_axioms: BTreeSet::from(["propext".to_string()]),
        keep_trait_impls: false,
        extract_defs: Vec::new(),
        hax_timeout_secs: 30,
        lean_timeout_secs: 30,
        runtime: crate::runtime::ResolvedRuntimeConfig::default(),
        contract: None,
        baseline_contract: None,
        require_baseline: false,
        candidate_config_error: None,
        incremental: false,
    };
    let (_, src_min, _) = load_prelude(&cfg).unwrap();
    assert_eq!(src_min, "builtin_minimal_prelude");
    cfg.runtime.profile = RuntimeProfile::AeneasCore;
    let (_, src_aen, _) = load_prelude(&cfg).unwrap();
    assert_eq!(src_aen, "aeneas_core_runtime");
    let custom_no_imp = dir.path().join("custom.lean");
    fs::write(&custom_no_imp, "def x := 1\n").unwrap();
    cfg.prelude = Some(custom_no_imp);
    let (txt_prepended, src_cust, _) = load_prelude(&cfg).unwrap();
    assert_eq!(src_cust, "custom_file");
    assert!(txt_prepended.contains("import Aeneas"));
    let custom_with_imp = dir.path().join("custom2.lean");
    fs::write(&custom_with_imp, "import Aeneas\ndef y := 2\n").unwrap();
    cfg.prelude = Some(custom_with_imp);
    let (txt_kept, _, _) = load_prelude(&cfg).unwrap();
    assert!(txt_kept.starts_with("import Aeneas"));

    // static_rejection_detail all 4 branches
    let d_model = simple_diag(
        DiagnosticStage::Assemble,
        RootCauseCategory::ForbiddenConstruct,
        "m".into(),
    );
    let d_sol = simple_diag(
        DiagnosticStage::Lean,
        RootCauseCategory::ForbiddenConstruct,
        "s".into(),
    );
    assert!(static_rejection_detail(&[d_model.clone(), d_sol.clone()])
        .contains("Model.lean and Solution.lean"));
    assert!(static_rejection_detail(&[d_model]).contains("Model.lean before"));
    assert!(static_rejection_detail(&[d_sol]).contains("Solution.lean before"));
    assert!(static_rejection_detail(&[]).contains("rejected candidate"));

    // build_strict_lean_stage / build_lean_kernel_stage / build_nanoda_kernel_stage
    let base_cmp = ComparatorReport {
        enabled: true,
        mode: VerificationMode::Critical,
        runtime_profile: RuntimeProfile::MinimalPrelude,
        sandbox: "bwrap".to_string(),
        external_kernels: vec!["nanoda_bin".to_string()],
        exit_code: Some(1),
        lean_build_passed: false,
        lean_kernel_ran: false,
        lean_kernel_accepted: false,
        nanoda_kernel_ran: false,
        nanoda_kernel_accepted: Some(false),
        solution_okay: false,
        model_lean_sha256: "0".repeat(64),
        errors: Vec::new(),
    };
    assert_eq!(
        build_strict_lean_stage(true, &base_cmp, 1).status,
        StageStatus::NotRun
    );
    assert_eq!(
        build_strict_lean_stage(false, &base_cmp, 1).status,
        StageStatus::Failed
    );
    let mut pre_kernel = base_cmp.clone();
    pre_kernel.lean_build_passed = true;
    assert_eq!(
        build_strict_lean_stage(false, &pre_kernel, 1).status,
        StageStatus::Failed
    );
    assert_eq!(
        build_lean_kernel_stage(&pre_kernel, 1).status,
        StageStatus::NotRun
    );
    assert_eq!(
        build_nanoda_kernel_stage(VerificationMode::Strict, &pre_kernel, 1).status,
        StageStatus::NotApplicable
    );
    assert_eq!(
        build_nanoda_kernel_stage(VerificationMode::Critical, &pre_kernel, 1).status,
        StageStatus::NotRun
    );

    let mut kernels_failed = pre_kernel.clone();
    kernels_failed.lean_kernel_ran = true;
    kernels_failed.nanoda_kernel_ran = true;
    assert_eq!(
        build_strict_lean_stage(false, &kernels_failed, 1).status,
        StageStatus::Passed
    );
    assert_eq!(
        build_lean_kernel_stage(&kernels_failed, 1).status,
        StageStatus::Failed
    );
    assert_eq!(
        build_nanoda_kernel_stage(VerificationMode::Critical, &kernels_failed, 1).status,
        StageStatus::Failed
    );

    let mut kernels_ok = kernels_failed;
    kernels_ok.lean_kernel_accepted = true;
    kernels_ok.nanoda_kernel_accepted = Some(true);
    assert_eq!(
        build_lean_kernel_stage(&kernels_ok, 1).status,
        StageStatus::Passed
    );
    assert_eq!(
        build_nanoda_kernel_stage(VerificationMode::Critical, &kernels_ok, 1).status,
        StageStatus::Passed
    );

    // build_coverage_stage & collect_coverage_diagnostics
    assert_eq!(
        build_coverage_stage(false, None).status,
        StageStatus::NotApplicable
    );
    assert_eq!(build_coverage_stage(true, None).status, StageStatus::NotRun);
    let make_cov_rec = |function: &str, status: &str, file: Option<&str>| FunctionCoverageRecord {
        function: function.into(),
        lean_const: None,
        source: "syn+llbc".into(),
        file: file.map(str::to_string),
        line: file.map(|_| 1),
        col: file.map(|_| 1),
        is_public: Some(true),
        cfg_attrs: Vec::new(),
        mapped_theorems: Vec::new(),
        registration_status: status.into(),
        mapping_grounding: "none".into(),
        theorem_verification_status: "unproved".into(),
    };
    let cov_fail = CoverageReport {
        enabled: true,
        passed: false,
        scope_note: String::new(),
        llbc_path: None,
        summary: CoverageSummary {
            unmapped_functions: 1,
            ungrounded_mappings: 1,
            syn_only_unextracted_functions: 1,
            invalid_waivers: 1,
            stale_obligations: 1,
            ..CoverageSummary::default()
        },
        functions: vec![
            make_cov_rec("demo::f1", "unmapped", Some("src/lib.rs")),
            make_cov_rec("demo::f2", "mapped_ungrounded", None),
            make_cov_rec("demo::f3", "syn_only_unextracted", None),
            make_cov_rec("demo::f4", "waiver_rejected", None),
            make_cov_rec("demo::ok", "mapped", None),
        ],
        skipped_derived_helper_impls: Vec::new(),
        pending_obligations: vec![PendingObligation {
            function: "demo::stale".into(),
            file: None,
            line: None,
            col: None,
            source: "contract_only".into(),
            reason: "function removed from crate".into(),
            cfg_attrs: Vec::new(),
            mapped_theorems: Vec::new(),
        }],
        errors: vec!["coverage gap".into()],
    };
    assert_eq!(
        build_coverage_stage(true, Some(&cov_fail)).status,
        StageStatus::Failed
    );
    let cov_diags = collect_coverage_diagnostics(&cov_fail);
    assert_eq!(cov_diags.len(), 5);

    let cov_ok = CoverageReport {
        enabled: true,
        passed: true,
        scope_note: String::new(),
        llbc_path: None,
        summary: CoverageSummary::default(),
        functions: Vec::new(),
        skipped_derived_helper_impls: Vec::new(),
        pending_obligations: Vec::new(),
        errors: Vec::new(),
    };
    assert_eq!(
        build_coverage_stage(true, Some(&cov_ok)).status,
        StageStatus::Passed
    );

    // run_coverage_phase with enabled coverage on empty dir -> syn scan / LLBC failure paths
    let mut cov_contract = ResolvedContract {
        contract_path: PathBuf::from("c.toml"),
        base_dir: dir.path().to_path_buf(),
        contract_sha256: "abc".into(),
        mode: VerificationMode::Strict,
        manifest: dir.path().join("Cargo.toml"),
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
        allowed_axioms: BTreeSet::new(),
        coverage: CoverageConfig {
            enabled: true,
            ..CoverageConfig::default()
        },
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
    let crate_for_cov = dir.path().join("cov_crate");
    create_mini_rust_crate(&crate_for_cov);
    let cfg_filter = ActiveCfgFilter::from_resolved(&[], &[]);
    let empty_proved = BTreeSet::new();
    let empty_consts = BTreeMap::new();
    // Missing LLBC triggers Charon LLBC verification failed path
    let cov_missing_llbc = run_coverage_phase(&CoveragePhaseInput {
        isolated_crate_dir: &crate_for_cov,
        crate_ns: "mini_demo",
        crate_rel_dir: "",
        cfg_filter: &cfg_filter,
        contract: &cov_contract,
        baseline_contract: None,
        extracted_decls: &[],
        proved_theorems: &empty_proved,
        elaborated_type_constants: &empty_consts,
    })
    .unwrap();
    assert!(!cov_missing_llbc.passed);
    assert!(cov_missing_llbc.errors[0].contains("Charon LLBC verification failed"));

    // Nonexistent crate dir triggers syn scan failure path
    let cov_syn_err = run_coverage_phase(&CoveragePhaseInput {
        isolated_crate_dir: &dir.path().join("no_such_dir"),
        crate_ns: "mini_demo",
        crate_rel_dir: "",
        cfg_filter: &cfg_filter,
        contract: &cov_contract,
        baseline_contract: None,
        extracted_decls: &[],
        proved_theorems: &empty_proved,
        elaborated_type_constants: &empty_consts,
    })
    .unwrap();
    assert!(!cov_syn_err.passed);
    assert!(cov_syn_err.errors[0].contains("syn scan failed"));

    cov_contract.coverage.enabled = false;
    assert!(run_coverage_phase(&CoveragePhaseInput {
        isolated_crate_dir: &crate_for_cov,
        crate_ns: "mini_demo",
        crate_rel_dir: "",
        cfg_filter: &cfg_filter,
        contract: &cov_contract,
        baseline_contract: None,
        extracted_decls: &[],
        proved_theorems: &empty_proved,
        elaborated_type_constants: &empty_consts,
    })
    .is_none());

    // finalize_lightweight_lean: lean_output=None, timeout, and Model.lean forbidden construct
    let tc = discover_toolchain(&ToolchainArgs::default());
    let (doctor, runtime_inspection) =
        run_doctor_with_inspection(&tc, VerificationMode::Lightweight, &cfg.runtime);
    let make_ctx = || VerifyContext {
        cfg: &cfg,
        toolchain: &tc,
        doctor: doctor.clone(),
        runtime_inspection: runtime_inspection.clone(),
        baseline_audit: None,
        inputs: safe_input_digests(&cfg, &doctor, &runtime_inspection.report),
        raw_cache_dir: None,
        cache_root: None,
        cache_report: CacheReport::disabled(),
        started: Instant::now(),
    };
    let no_lean_rep = finalize_lightweight_lean(
        make_ctx(),
        "demo",
        &["t_ok".to_string()],
        Some(0),
        StageBreakdown::not_run_all(false, false, false),
        ExtractionResult {
            extract_output: CommandOutput {
                exit_code: 0,
                stdout: String::new(),
                stderr: String::new(),
                timed_out: false,
            },
            lean_output: None,
            crate_namespace: "demo".into(),
            extracted_lean: Some("def f := 1".into()),
            external_imports: Vec::new(),
            extracted_decls: Vec::new(),
            model_lean: None,
            assembly_error: None,
            external_def_diagnostics: Vec::new(),
            rust_sources_sha256: BTreeMap::new(),
            native_clamp_audit: None,
            translation_json: None,
            cache_report: CacheLayerReport::disabled(),
            cache_integrity_error: None,
        },
    );
    assert!(!no_lean_rep.passed);
    assert!(no_lean_rep
        .errors
        .iter()
        .any(|e| e.contains("lean process did not run")));

    let timed_out_rep = finalize_lightweight_lean(
        make_ctx(),
        "demo",
        &["t_ok".to_string()],
        Some(0),
        StageBreakdown::not_run_all(false, false, false),
        ExtractionResult {
            extract_output: CommandOutput {
                exit_code: 0,
                stdout: String::new(),
                stderr: String::new(),
                timed_out: false,
            },
            lean_output: Some(CommandOutput {
                exit_code: 124,
                stdout: String::new(),
                stderr: String::new(),
                timed_out: true,
            }),
            crate_namespace: "demo".into(),
            extracted_lean: Some("def f := 1".into()),
            external_imports: Vec::new(),
            extracted_decls: Vec::new(),
            model_lean: Some("axiom illegal : False\n".into()),
            assembly_error: None,
            external_def_diagnostics: Vec::new(),
            rust_sources_sha256: BTreeMap::new(),
            native_clamp_audit: None,
            translation_json: None,
            cache_report: CacheLayerReport::disabled(),
            cache_integrity_error: None,
        },
    );
    assert!(!timed_out_rep.passed);
    assert!(timed_out_rep.errors.iter().any(|e| e.contains("timed out")));
    assert!(timed_out_rep
        .structured_diagnostics
        .iter()
        .any(|d| d.symbol.as_deref() == Some("axiom")));
}

#[test]
fn callsite_phase_handles_disabled_missing_inputs_and_eval_violations() {
    let dir = tempdir().unwrap();
    fs::create_dir_all(dir.path().join("proofs")).unwrap();
    fs::write(
        dir.path().join("proofs/S.lean"),
        "theorem t : True := trivial\n",
    )
    .unwrap();
    let cpath = dir.path().join("proofs/c.toml");
    fs::write(
        &cpath,
        r#"version = 1
mode = "critical"
[lean]
specs = ["proofs/S.lean"]
[callsite_policy]
enabled = false
[[theorems]]
name = "t"
statement = "theorem t : True"
"#,
    )
    .unwrap();
    let mut contract = crate::contract::load_formal_contract(&cpath).unwrap();
    let empty_proved = std::collections::BTreeSet::new();

    // Disabled -> empty output.
    let disabled = run_callsite_phase(&CallsitePhaseInput {
        isolated_crate_dir: dir.path(),
        crate_ns: "demo",
        crate_rel_dir: "",
        contract: &contract,
        translation_json: None,
        extracted_decls: &[],
        proved_theorems: &empty_proved,
        runtime_profile: RuntimeProfile::AeneasCore,
    });
    assert!(disabled.inventory.is_none() && disabled.errors.is_empty());

    // Enabled without translation.json -> fail closed.
    contract.callsite_policy.enabled = true;
    let no_tj = run_callsite_phase(&CallsitePhaseInput {
        isolated_crate_dir: dir.path(),
        crate_ns: "demo",
        crate_rel_dir: "",
        contract: &contract,
        translation_json: None,
        extracted_decls: &[],
        proved_theorems: &empty_proved,
        runtime_profile: RuntimeProfile::AeneasCore,
    });
    assert!(no_tj.errors[0].contains("translation.json is missing"));

    // Valid translation.json but missing LLBC -> fail closed.
    let tj = crate::callsite::parse_translation_json(
        br#"{"aeneas_version":"build-cfd79c8","charon_version":"0.1.333","crate":"demo","functions":[{"def_id":0,"lean_name":"demo.f","extract_name":"demo.f","lean_file":"F.lean","rust_name":"demo::f","is_local":true,"is_opaque":false,"can_fail":false,"can_diverge":false,"is_rec":false}],"types":[],"globals":[],"trait_decls":[],"trait_impls":[]}"#,
        "demo",
        "",
    )
    .unwrap();
    let no_llbc = run_callsite_phase(&CallsitePhaseInput {
        isolated_crate_dir: dir.path(),
        crate_ns: "demo",
        crate_rel_dir: "",
        contract: &contract,
        translation_json: Some(&tj),
        extracted_decls: &[],
        proved_theorems: &empty_proved,
        runtime_profile: RuntimeProfile::AeneasCore,
    });
    assert!(no_llbc.errors[0].contains("LLBC discovery failed"));

    // Malformed LLBC -> walk failed.
    let llbc_dir = dir.path().join("proofs/lean/llbc");
    fs::create_dir_all(&llbc_dir).unwrap();
    fs::write(llbc_dir.join("demo.llbc"), b"{bad").unwrap();
    let bad_llbc = run_callsite_phase(&CallsitePhaseInput {
        isolated_crate_dir: dir.path(),
        crate_ns: "demo",
        crate_rel_dir: "",
        contract: &contract,
        translation_json: Some(&tj),
        extracted_decls: &[],
        proved_theorems: &empty_proved,
        runtime_profile: RuntimeProfile::AeneasCore,
    });
    assert!(bad_llbc.errors[0].contains("LLBC walk failed"));

    // Valid LLBC with unregistered callsite & missing spec -> produces diagnostics.
    fs::write(
        llbc_dir.join("demo.llbc"),
        r#"{"charon_version":"0.1.333","has_errors":false,"translated":{"crate_name":"demo","files":[],"type_decls":[],"fun_decls":[{"item_meta":{"is_local":true,"name":[{"Ident":["demo",0]},{"Ident":["f",0]}]},"body":{"Structured":{"locals":{"arg_count":0,"locals":[]},"body":{"statements":[{"id":1,"kind":{"Call":{"call":{"func":{"Dynamic":[]},"args":[]}}}},{"kind":"Return"}]}}}}]}}"#,
    )
    .unwrap();
    let evaluated = run_callsite_phase(&CallsitePhaseInput {
        isolated_crate_dir: dir.path(),
        crate_ns: "demo",
        crate_rel_dir: "",
        contract: &contract,
        translation_json: Some(&tj),
        extracted_decls: &[],
        proved_theorems: &empty_proved,
        runtime_profile: RuntimeProfile::AeneasCore,
    });
    assert!(evaluated.inventory.is_some());
    assert!(!evaluated.errors.is_empty());

    // Digest attachment and receipt creation.
    let tc = discover_toolchain(&ToolchainArgs::default());
    let (doctor, rt_insp) =
        run_doctor_with_inspection(&tc, VerificationMode::Critical, &contract.runtime);
    let mut cfg = ResolvedVerifyConfig {
        mode: VerificationMode::Critical,
        base_dir: dir.path().to_path_buf(),
        manifest: dir.path().join("Cargo.toml"),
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
        required_theorems: vec!["t".to_string()],
        allowed_axioms: contract.allowed_axioms.clone(),
        keep_trait_impls: false,
        extract_defs: Vec::new(),
        hax_timeout_secs: 60,
        lean_timeout_secs: 60,
        runtime: contract.runtime.clone(),
        contract: Some(contract.clone()),
        baseline_contract: None,
        require_baseline: false,
        candidate_config_error: None,
        incremental: false,
    };
    let mut inputs = safe_input_digests(&cfg, &doctor, &rt_insp.report);
    attach_translation_digests(&mut inputs, Some(&tj), evaluated.inventory.as_ref());
    assert_eq!(
        inputs.translation_json_sha256.as_deref(),
        Some(tj.sha256.as_str())
    );
    assert!(inputs.callsite_inventory_sha256.is_some());
    let receipt = build_verification_receipt(
        VerificationMode::Critical,
        RuntimeProfile::AeneasCore,
        true,
        &inputs,
    );
    assert!(!receipt.report_digest_sha256.is_empty());
    cfg.mode = VerificationMode::Strict;
    assert_eq!(cfg.mode, VerificationMode::Strict);
}

#[cfg(unix)]
#[test]
fn offline_incremental_submodules_reuse_fallback_and_equivalence_end_to_end() {
    let dir = tempdir().unwrap();
    let tools = dir.path().join("tools");
    let proj = dir.path().join("proj");
    let cache = dir.path().join("cache");
    fs::create_dir_all(proj.join("src")).unwrap();
    fs::create_dir_all(proj.join("proofs")).unwrap();

    fs::write(
        proj.join("Cargo.toml"),
        "[package]\nname = \"inc_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        proj.join("src/lib.rs"),
        "pub fn leaf(x: u32) -> u32 { x }\npub fn entry(x: u32) -> u32 { leaf(x) }\n",
    )
    .unwrap();
    fs::write(
        proj.join("proofs/Leaf.lean"),
        "open inc_demo\ntheorem leaf_spec (x : Std.U32) : inc_demo.leaf x = ok x := rfl\n#print axioms leaf_spec\n",
    )
    .unwrap();
    fs::write(
        proj.join("proofs/Entry.lean"),
        "open inc_demo\ntheorem entry_spec (x : Std.U32) : inc_demo.entry x = ok x := rfl\n#print axioms entry_spec\n",
    )
    .unwrap();
    let contract_path = proj.join("proofs/formal-contract.toml");
    fs::write(
        &contract_path,
        r#"version = 1
mode = "critical"
[crate]
manifest = "Cargo.toml"
[runtime]
profile = "minimal_prelude"
aeneas_version = "build-cfd79c8"
[axioms]
allowed = ["propext", "Classical.choice", "Quot.sound"]
[coverage]
enabled = false
[callsite_policy]
enabled = true
submodule_layout = true
entries = ["inc_demo::entry"]
[[spec_modules]]
name = "Leaf"
file = "proofs/Leaf.lean"
imports = []
functions = ["inc_demo::leaf"]
theorems = ["leaf_spec"]
[[spec_modules]]
name = "Entry"
file = "proofs/Entry.lean"
imports = ["Leaf"]
functions = ["inc_demo::entry"]
theorems = ["entry_spec"]
[[theorems]]
name = "leaf_spec"
open_namespaces = ["inc_demo"]
statement = "theorem leaf_spec (x : Std.U32) : inc_demo.leaf x = ok x"
[[theorems]]
name = "entry_spec"
open_namespaces = ["inc_demo"]
statement = "theorem entry_spec (x : Std.U32) : inc_demo.entry x = ok x"
[[obligations]]
function = "inc_demo::leaf"
theorems = ["leaf_spec"]
[[obligations]]
function = "inc_demo::entry"
theorems = ["entry_spec"]
[[callsites]]
obligation_id = "entry_leaf_0"
entry = "inc_demo::entry"
caller = "inc_demo::entry"
callee = "inc_demo::leaf"
branch_path_signature = "root"
ordinal_in_branch = 0
theorem = "entry_spec"
callee_theorem = "leaf_spec"
"#,
    )
    .unwrap();

    // Stub toolchain supporting -emit-json, submodule .olean compile, leanexport, and comparator+nanoda.
    write_exec(
        &tools.join("cargo-hax"),
        r#"#!/bin/sh
if [ "$1" = "--version" ]; then echo "cargo-hax 0.5.1"; exit 0; fi
mkdir -p proofs/lean/inc_demo/Extraction proofs/lean/llbc
cat <<'EOF' > proofs/lean/inc_demo/Extraction/IncDemo.lean
namespace inc_demo
def leaf (x : Std.U32) : RustM Std.U32 := ok x
def entry (x : Std.U32) : RustM Std.U32 := leaf x
end inc_demo
EOF
cat <<'EOF' > proofs/lean/llbc/inc_demo.llbc
{"charon_version":"0.1.333","has_errors":false,"translated":{"crate_name":"inc_demo","files":[],"type_decls":[],"fun_decls":[{"def_id":0,"item_meta":{"is_local":true,"name":[{"Ident":["inc_demo",0]},{"Ident":["leaf",0]}]},"body":{"Structured":{"locals":{"arg_count":1,"locals":[{"index":0,"name":"x"}]},"body":{"statements":[{"kind":"Return"}]}}}},{"def_id":1,"item_meta":{"is_local":true,"name":[{"Ident":["inc_demo",0]},{"Ident":["entry",0]}]},"body":{"Structured":{"locals":{"arg_count":1,"locals":[{"index":0,"name":"x"}]},"body":{"statements":[{"id":1,"kind":{"Call":{"call":{"func":{"Regular":{"kind":{"Fun":0}}},"args":[]}}}},{"kind":"Return"}]}}}}]}}
EOF
cat <<'EOF' > proofs/lean/inc_demo/translation.json
{"aeneas_version":"build-cfd79c8","charon_version":"0.1.333","crate":"inc_demo","types":[],"globals":[],"trait_decls":[],"trait_impls":[],"functions":[{"def_id":0,"rust_name":"inc_demo::leaf","rust_pattern":"inc_demo::leaf","extract_name":"leaf","lean_name":"inc_demo.leaf","lean_file":"IncDemo.lean","is_local":true,"is_opaque":false,"can_fail":false,"can_diverge":false,"is_rec":false,"reducible":false},{"def_id":1,"rust_name":"inc_demo::entry","rust_pattern":"inc_demo::entry","extract_name":"entry","lean_name":"inc_demo.entry","lean_file":"IncDemo.lean","is_local":true,"is_opaque":false,"can_fail":false,"can_diverge":false,"is_rec":false,"reducible":false}]}
EOF
exit 0
"#,
    );
    write_exec(
        &tools.join("lean-4.36.0/bin/lean"),
        r#"#!/bin/sh
if [ "$1" = "--version" ]; then echo "Lean (version 4.36.0)"; exit 0; fi
OUT=""
SRC=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    -o) OUT="$2"; shift 2 ;;
    -R) shift 2 ;;
    *) SRC="$1"; shift ;;
  esac
done
if [ -n "$SRC" ] && grep -q "FAIL_NOW" "$SRC" 2>/dev/null; then
  echo "$SRC:1:1: error: deliberate compile failure" >&2
  exit 1
fi
if [ -n "$OUT" ]; then
  mkdir -p "$(dirname "$OUT")"
  echo "olean:$SRC" > "$OUT"
fi
if [ "$SRC" = "Challenge.lean" ]; then
  echo "Challenge.lean:1:0: info: GATE_TYPE_CONSTS leaf_spec [inc_demo.leaf]"
  echo "Challenge.lean:2:0: info: GATE_TYPE_CONSTS entry_spec [inc_demo.entry]"
fi
exit 0
"#,
    );
    write_exec(
        &tools.join("lean-4.36.0/bin/leanexport"),
        "#!/bin/sh\necho export_ok\nexit 0\n",
    );
    write_exec(
        &tools.join("lean-4.36.0/bin/lake"),
        r#"#!/bin/sh
if [ "$1" = "--version" ]; then echo "Lake version 5.0.0"; exit 0; fi
echo "Running Lean default kernel on solution"
echo "Lean default kernel accepts the solution"
echo "Running nanoda kernel on solution"
echo "nanoda kernel accepts the solution"
echo "Your solution is okay!"
echo "'leaf_spec' depends on axioms: [propext]"
echo "'entry_spec' depends on axioms: [propext]"
exit 0
"#,
    );
    write_exec(
        &tools.join("lean-4.36.0/bin/nanoda_bin"),
        "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo 'nanoda 0.4.17'; fi\nexit 0\n",
    );
    write_exec(&tools.join("bwrap"), FAKE_BWRAP_SH);
    write_exec(
        &tools.join("cache/hax/tools/charon/v1/charon"),
        "#!/bin/sh\necho charon 0.1.333\n",
    );
    write_exec(
        &tools.join("cache/hax/tools/aeneas/v1/aeneas"),
        "#!/bin/sh\necho aeneas build-cfd79c8\n",
    );

    let tc_args = ToolchainArgs {
        tools_dir: Some(tools.clone()),
        hax_cache_dir: Some(tools.join("cache")),
        cache_dir: Some(cache.clone()),
        bwrap: Some(tools.join("bwrap")),
        ..ToolchainArgs::default()
    };

    // 1. Cold incremental run -> no baseline graph yet, falls back to full-group & seeds cache.
    let mut args = empty_verify_args();
    args.contract = Some(contract_path.clone());
    args.incremental = true;
    let cold = run_verify(&args, &tc_args).unwrap();
    assert!(cold.passed, "cold run failed: {:?}", cold.errors);
    let cold_inc = cold.incremental.as_ref().unwrap();
    assert_eq!(
        cold_inc.effective_mode,
        crate::incremental::IncrementalExecutionMode::FullGroup
    );
    assert!(!cold_inc.verdicts_cached);
    assert!(cold_inc.full_callsite_inventory_regenerated);
    assert!(cold_inc.receipt.as_ref().unwrap().passed);

    // 2. Warm caller-only proof edit in Entry.lean -> reuses Leaf.olean and recompiles ONLY Entry!
    fs::write(
        proj.join("proofs/Entry.lean"),
        "-- caller-only edit\nopen inc_demo\ntheorem entry_spec (x : Std.U32) : inc_demo.entry x = ok x := rfl\n#print axioms entry_spec\n",
    )
    .unwrap();
    let warm_inc_rep = run_verify(&args, &tc_args).unwrap();
    assert!(
        warm_inc_rep.passed,
        "warm inc failed: {:?}",
        warm_inc_rep.errors
    );
    let wi = warm_inc_rep.incremental.as_ref().unwrap();
    assert_eq!(
        wi.effective_mode,
        crate::incremental::IncrementalExecutionMode::Incremental
    );
    assert!(wi.reused_modules.contains("Solution.Leaf"));
    assert!(wi.reverified_modules.contains("Solution.Entry"));
    assert!(!wi.verdicts_cached);

    // 3. Compare forced-full vs warm incremental via EquivalenceSnapshot -> strictly equivalent!
    let mut full_args = args.clone();
    full_args.incremental = false;
    let forced_full = run_verify(&full_args, &tc_args).unwrap();
    assert!(forced_full.passed);
    let snap_full = crate::incremental::equivalence_snapshot_from_verify_report(
        "caller_edit",
        &forced_full,
        None,
    );
    let snap_inc = crate::incremental::equivalence_snapshot_from_verify_report(
        "caller_edit",
        &warm_inc_rep,
        cold_inc.receipt.as_ref().map(|r| r.receipt_sha256.clone()),
    );
    let eq = crate::incremental::compare_full_vs_incremental(&snap_full, &snap_inc);
    assert!(eq.equivalent, "mismatches: {:?}", eq.mismatches);

    // 4. Failing build when Leaf.olean was reused triggers fail-closed full-group retry & blocks!
    fs::write(
        proj.join("proofs/Entry.lean"),
        "-- FAIL_NOW\nopen inc_demo\ntheorem entry_spec (x : Std.U32) : inc_demo.entry x = ok x := rfl\n",
    )
    .unwrap();
    let fail_inc = run_verify(&args, &tc_args).unwrap();
    assert!(!fail_inc.passed);
    let fi = fail_inc.incremental.as_ref().unwrap();
    assert_eq!(
        fi.effective_mode,
        crate::incremental::IncrementalExecutionMode::FullGroup
    );
    assert!(fi
        .fallback_events
        .iter()
        .any(|e| e.reason == crate::incremental::FallbackReason::CacheCorrupted));
    assert!(!fi.receipt.as_ref().unwrap().passed);
    // Equivalence check on failure case too!
    let fail_full = run_verify(&full_args, &tc_args).unwrap();
    assert!(!fail_full.passed);
    let eq_fail = crate::incremental::compare_full_vs_incremental(
        &crate::incremental::equivalence_snapshot_from_verify_report(
            "fail_entry",
            &fail_full,
            None,
        ),
        &crate::incremental::equivalence_snapshot_from_verify_report("fail_entry", &fail_inc, None),
    );
    assert!(
        eq_fail.equivalent,
        "fail mismatches: {:?}",
        eq_fail.mismatches
    );

    // 5. Baseline contract migration (B1 -> B2) triggers BaselineMigration fallback & publishes B2 snapshot.
    fs::write(
        proj.join("proofs/Entry.lean"),
        "-- restored valid entry\nopen inc_demo\ntheorem entry_spec (x : Std.U32) : inc_demo.entry x = ok x := rfl\n#print axioms entry_spec\n",
    )
    .unwrap();
    let baseline_b1 = proj.join("baseline-b1.toml");
    let baseline_b2 = proj.join("baseline-b2.toml");
    let contract_toml = fs::read_to_string(&contract_path).unwrap();
    fs::write(&baseline_b1, format!("# baseline b1\n{contract_toml}")).unwrap();
    fs::write(&baseline_b2, format!("# baseline b2\n{contract_toml}")).unwrap();

    let mut b1_args = args.clone();
    b1_args.baseline_contract = Some(baseline_b1);
    let b1_cold = run_verify(&b1_args, &tc_args).unwrap();
    assert!(b1_cold.passed, "b1 cold failed: {:?}", b1_cold.errors);
    let b1_inc = b1_cold.incremental.as_ref().unwrap();
    assert_eq!(
        b1_inc.effective_mode,
        crate::incremental::IncrementalExecutionMode::FullGroup
    );
    assert!(b1_inc
        .fallback_events
        .iter()
        .any(|e| e.reason == crate::incremental::FallbackReason::BaselineMigration));

    // Migrate --baseline-contract from B1 to B2 on the same cache root -> must miss B1 and emit BaselineMigration.
    let mut b2_args = args.clone();
    b2_args.baseline_contract = Some(baseline_b2);
    let b2_migrated = run_verify(&b2_args, &tc_args).unwrap();
    assert!(
        b2_migrated.passed,
        "b2 migration failed: {:?}",
        b2_migrated.errors
    );
    let b2_inc = b2_migrated.incremental.as_ref().unwrap();
    assert_eq!(
        b2_inc.effective_mode,
        crate::incremental::IncrementalExecutionMode::FullGroup
    );
    assert!(b2_inc
        .fallback_events
        .iter()
        .any(|e| e.reason == crate::incremental::FallbackReason::BaselineMigration));

    // Subsequent caller-only edit under B2 must hit the newly published B2 baseline snapshot (no deadlock!).
    fs::write(
        proj.join("proofs/Entry.lean"),
        "-- b2 caller edit\nopen inc_demo\ntheorem entry_spec (x : Std.U32) : inc_demo.entry x = ok x := rfl\n#print axioms entry_spec\n",
    )
    .unwrap();
    let b2_warm = run_verify(&b2_args, &tc_args).unwrap();
    assert!(b2_warm.passed, "b2 warm failed: {:?}", b2_warm.errors);
    let b2_warm_inc = b2_warm.incremental.as_ref().unwrap();
    assert_eq!(
        b2_warm_inc.effective_mode,
        crate::incremental::IncrementalExecutionMode::Incremental
    );
    assert!(b2_warm_inc.reused_modules.contains("Solution.Leaf"));
    assert!(b2_warm_inc.reverified_modules.contains("Solution.Entry"));
}
