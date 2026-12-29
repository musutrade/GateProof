#!/usr/bin/env python3
"""Run GateHouse Core + rust-source-risk v0.4.0 (rust-treesitter-line-crap-v1) CRAP gate.

Supports:
  - Diff-scoped PR gate (`--diff-base origin/main`): enforces exact Core policy
    (`risk.crap <= 10` from `.harness-gate/crap-policy.json`) on every added or
    modified production function under `src/`.
  - Full repository audit (`--full`): enforces exact Core policy
    (`risk.crap <= 10`) across every production function measured by unit +
    contract tests, executes signed `harness-gate quality compile/collect/evaluate`,
    and prints CRAP / coverage hotspots.

All policy evaluation authority remains strictly in `harness-gate` Core.
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import urllib.request
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
POLICY_PATH = ROOT / ".harness-gate" / "crap-policy.json"

CORE_VERSION = "0.15.2"
CORE_URL = (
    f"https://github.com/musutrade/GateHouse/releases/download/"
    f"v{CORE_VERSION}/harness-gate-linux-amd64"
)
CORE_SHA256 = "29957030c0172376e97aee549ee65c4359f9864bcb8cb77f3382ca79215148ad"

PLUGIN_VERSION = "0.4.0"
PLUGIN_TAG = f"rust-source-risk-v{PLUGIN_VERSION}"
PLUGIN_ARCHIVE_NAME = f"harness-gate-rust-source-risk-{PLUGIN_VERSION}-linux-amd64.tar.gz"
PLUGIN_URL = (
    f"https://github.com/musutrade/GateProbes/releases/download/"
    f"{PLUGIN_TAG}/{PLUGIN_ARCHIVE_NAME}"
)
PLUGIN_ARCHIVE_SHA256 = "18ed436efee726eb085a252e28f83521c470cf15576817b8f714ca84c1fff341"

DEFAULT_CACHE_ROOT = Path.home() / ".cache" / "gateproof-tools"
HUNK_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def canonical_json(obj: object) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def download_verified(url: str, dest: Path, expected_sha256: str) -> Path:
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.is_file():
        if sha256_file(dest) == expected_sha256:
            return dest
        dest.unlink()
    tmp = dest.with_suffix(dest.suffix + ".tmp")
    req = urllib.request.Request(url, headers={"User-Agent": "gateproof-crap-gate/1"})
    with urllib.request.urlopen(req, timeout=120) as resp, tmp.open("wb") as out:
        shutil.copyfileobj(resp, out)
    actual = sha256_file(tmp)
    if actual != expected_sha256:
        tmp.unlink(missing_ok=True)
        raise SystemExit(
            f"SHA-256 verification failed for {url}: expected {expected_sha256}, got {actual}"
        )
    os.replace(tmp, dest)
    return dest


def resolve_core_binary(explicit: Path | None, cache_root: Path) -> Path:
    if explicit is not None:
        resolved = explicit.resolve(strict=True)
        probe = subprocess.run([str(resolved), "--version"], capture_output=True, text=True)
        if probe.returncode != 0 or f"harness-gate {CORE_VERSION}" not in probe.stdout:
            raise SystemExit(
                f"Expected harness-gate {CORE_VERSION} at {resolved}, got: {probe.stdout.strip()} {probe.stderr.strip()}"
            )
        return resolved

    found = shutil.which("harness-gate")
    if found:
        cand = Path(found).resolve()
        probe = subprocess.run([str(cand), "--version"], capture_output=True, text=True)
        if probe.returncode == 0 and f"harness-gate {CORE_VERSION}" in probe.stdout:
            return cand

    dest = cache_root / f"harness-gate-{CORE_VERSION}" / "harness-gate-linux-amd64"
    download_verified(CORE_URL, dest, CORE_SHA256)
    dest.chmod(0o755)
    return dest


def resolve_plugin_dir(explicit: Path | None, cache_root: Path) -> Path:
    if explicit is not None:
        resolved = explicit.resolve(strict=True)
        if not (resolved / "capture.py").is_file() or not (resolved / "plugin.py").is_file():
            raise SystemExit(f"Invalid rust-source-risk plugin directory: {resolved}")
        return resolved

    plugin_cache = cache_root / f"rust-source-risk-{PLUGIN_VERSION}"
    archive = download_verified(
        PLUGIN_URL, plugin_cache / PLUGIN_ARCHIVE_NAME, PLUGIN_ARCHIVE_SHA256
    )
    unpacked = plugin_cache / "unpacked"
    nested = unpacked / f"harness-gate-rust-source-risk-{PLUGIN_VERSION}-linux-amd64"
    if (nested / "capture.py").is_file() and (nested / "inventory").is_file():
        return nested
    if unpacked.exists():
        shutil.rmtree(unpacked)
    unpacked.mkdir(parents=True, exist_ok=True)
    with tarfile.open(archive, "r:gz") as tf:
        tf.extractall(unpacked, filter="data")
    if (nested / "capture.py").is_file():
        return nested
    if (unpacked / "capture.py").is_file():
        return unpacked
    raise SystemExit(f"Extracted archive did not contain capture.py under {unpacked}")


def is_production_rs(rel_path: str) -> bool:
    if not rel_path.startswith("src/") or not rel_path.endswith(".rs"):
        return False
    p = Path(rel_path)
    if p.name == "tests.rs" or p.name.endswith("_tests.rs"):
        return False
    return "tests" not in p.parts


def compute_changed_spans(repo: Path, diff_base: str) -> dict[str, list[list[int]]]:
    cmd = [
        "git",
        "-C",
        str(repo),
        "diff",
        "-U0",
        "--diff-filter=AM",
        f"{diff_base}...HEAD",
        "--",
        "src",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise SystemExit(f"git diff against {diff_base} failed:\n{res.stderr}")

    spans: dict[str, list[list[int]]] = {}
    current_file: str | None = None
    for line in res.stdout.splitlines():
        if line.startswith("+++ b/"):
            rel = line[len("+++ b/") :].strip()
            current_file = rel if is_production_rs(rel) else None
        elif line.startswith("+++ "):
            current_file = None
        elif current_file is not None and line.startswith("@@ "):
            m = HUNK_RE.match(line)
            if not m:
                continue
            start = int(m.group(1))
            count = int(m.group(2)) if m.group(2) is not None else 1
            if count == 0:
                continue
            end = start + count - 1
            spans.setdefault(current_file, []).append([start, end])

    # Also include unstaged / untracked local modifications in working tree if running locally
    wt_cmd = [
        "git",
        "-C",
        str(repo),
        "diff",
        "-U0",
        "--diff-filter=AM",
        "HEAD",
        "--",
        "src",
    ]
    wt = subprocess.run(wt_cmd, capture_output=True, text=True)
    if wt.returncode == 0 and wt.stdout.strip():
        cur = None
        for line in wt.stdout.splitlines():
            if line.startswith("+++ b/"):
                rel = line[len("+++ b/") :].strip()
                cur = rel if is_production_rs(rel) else None
            elif line.startswith("+++ "):
                cur = None
            elif cur is not None and line.startswith("@@ "):
                m = HUNK_RE.match(line)
                if not m:
                    continue
                start = int(m.group(1))
                count = int(m.group(2)) if m.group(2) is not None else 1
                if count == 0:
                    continue
                spans.setdefault(cur, []).append([start, start + count - 1])

    return spans


def build_clean_cargo_env(tmp_dir: Path) -> dict[str, str]:
    """Create a clean CARGO_HOME without rustflags/[env] overrides while reusing crate cache."""
    clean_home = tmp_dir / "cargo-home"
    clean_home.mkdir(mode=0o700)
    host_cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    for sub in ("registry", "git"):
        src = host_cargo_home / sub
        if src.exists():
            os.symlink(src, clean_home / sub)

    env = dict(os.environ)
    for forbidden in (
        "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS",
        "RUSTDOCFLAGS",
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
        "SCCACHE_DIR",
        "SCCACHE_CACHE_SIZE",
    ):
        env.pop(forbidden, None)
    env["CARGO_HOME"] = str(clean_home)
    return env


def run_signed_core_cycle(
    core: Path,
    plugin_dir: Path,
    bundle: dict,
    policy_doc: dict,
    host_dir: Path,
) -> tuple[int, dict, dict]:
    measurement = bundle["request"]
    series_obj = bundle["series"]
    root = Path(measurement["workspace_root"]).resolve(strict=True)
    root.chmod(0o700)

    config = root / ".harness-gate"
    config.mkdir(exist_ok=True, mode=0o700)
    config.chmod(0o700)
    (config / "flow.toml").write_text(
        'version = 2\n'
        '[project]\nname = "gateproof"\ndefault_profile = "full"\nhook_profile = "hook"\n'
        '[paths]\nreports = ".harness-gate/reports"\n'
        'audit_config = ".harness-gate/audit.toml"\nsecrets_config = ".harness-gate/secrets.toml"\n'
        '[paths.aliases.gateproof]\npath = "."\n'
        '[policy]\nrequired_steps = ["noop"]\n'
        '[scope]\nunmatched = "all"\n'
        '[[scope.rules]]\npatterns = ["src/**"]\ncomponents = ["gateproof"]\n'
        '[[steps]]\nid = "noop"\nlabel = "Noop"\ncomponent = "gateproof"\n'
        'profiles = ["full", "hook"]\nprogram = "true"\nargs = []\ncwd = "{root}"\n'
        'log = "noop.log"\ntimeout_secs = 10\n',
        encoding="utf-8",
    )
    request_path = config / "crap-request.json"
    request_path.write_text("{}\n", encoding="utf-8")

    subjects = measurement["parameters"]["subjects"]
    rules = policy_doc["rules"]
    declared = (
        'version = 1\n[project]\nid = '
        + json.dumps(measurement["project"])
        + '\nname = "gateproof"\n[components.gateproof]\nflow_components = ["gateproof"]\n'
        + "source_roots = "
        + json.dumps(measurement["parameters"]["source_roots"])
        + '\nartifact_root = "evidence"\n'
        + '[subjects.functions]\ncomponent = "gateproof"\nkind = "functions"\n'
        + 'selection = {kind = "explicit", paths = '
        + json.dumps(sorted({s["path"] for s in subjects}))
        + "}\n"
        + '[collectors.gateproof]\nprotocol = "harness-collector-request/v1"\n'
        + 'request = ".harness-gate/crap-request.json"\n'
    )
    for metric in measurement["requested_capabilities"]:
        declared += (
            "[[collectors.gateproof.produces]]\n"
            'target = {kind = "subject", id = "functions"}\n'
            f'capability = "{metric}"\nseries = "{series_obj["id"]}"\n'
        )
    for rule in rules:
        declared += (
            f'[policies."{rule["id"]}"]\n'
            'policy_file = ".harness-gate/crap-policy.json"\n'
            f'rule = "{rule["id"]}"\n'
            f'expectation = {{target = {{kind = "subject", id = "functions"}}, '
            f'capability = "{rule["metric"]}", series = "{series_obj["id"]}"}}\n'
        )
    declared += (
        '[profiles.full]\nassurance = "complete"\ncollectors = ["gateproof"]\n'
        + "policies = "
        + json.dumps([r["id"] for r in rules])
        + "\n"
        + '[profiles.hook]\nassurance = "partial"\ncollectors = []\npolicies = []\n'
        + '[baseline]\nrequired = false\nprovider = {kind = "none"}\n'
        + '[reporting]\noutput = "target/quality"\nformats = ["human", "json"]\n'
    )
    (config / "quality.toml").write_text(declared, encoding="utf-8")
    (config / "crap-policy.json").write_text(
        json.dumps(policy_doc, indent=2) + "\n", encoding="utf-8"
    )

    component = {
        "id": "gateproof",
        "path": measurement["parameters"]["source_roots"][0],
        "metadata": {},
        "targets": [
            {
                "id": measurement["context"]["target"],
                "boundaries": ["production"],
                "metadata": {},
            }
        ],
        "source_boundaries": [
            {
                "id": "production",
                "path": measurement["parameters"]["source_roots"][0],
                "role": "production",
                "metadata": {},
            }
        ],
    }
    state = {
        "schema": "quality-trusted-state/v1",
        "profile": "full",
        "expected": measurement["context"],
        "components": {"gateproof": component},
        "subjects": {"functions": subjects},
        "subject_kinds": {"functions": "function/v1"},
        "relationship_kinds": {},
        "series": {"gateproof": series_obj},
        "artifact_root": "evidence",
        "artifacts": {},
        "selection": {"changed_subject": ["functions"], "critical_subject": []},
        "mappings": None,
        "exceptions": [],
    }
    state_path = host_dir / "state.json"

    def write_pinned_state() -> None:
        state["config_files"] = {
            ".harness-gate/" + name: sha256_bytes((config / name).read_bytes())
            for name in ("flow.toml", "quality.toml", "crap-policy.json", "crap-request.json")
        }
        state_path.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")

    write_pinned_state()
    compiled_path = host_dir / "compiled.json"
    c_res = subprocess.run(
        [
            str(core),
            "quality",
            "compile",
            "--repository-root",
            str(root),
            "--state",
            str(state_path),
            "--output",
            str(compiled_path),
        ],
        capture_output=True,
        text=True,
    )
    if c_res.returncode != 0:
        raise SystemExit(f"harness-gate quality compile failed:\n{c_res.stderr}")
    compiled = json.loads(compiled_path.read_text(encoding="utf-8"))

    payload = {
        "schema": "quality-collector-binding/v1",
        "config_files": {
            p: d
            for p, d in state["config_files"].items()
            if p != ".harness-gate/crap-request.json"
        },
        "series": state["series"],
        "profile": "full",
    }
    payload.update(
        {
            k: compiled[k]
            for k in ("project", "policy", "expected", "selection", "mappings", "exceptions")
        }
    )
    config_digest = sha256_bytes(canonical_json(payload).encode("utf-8"))
    claims = sorted(
        [
            {"subject": s["id"], "capability": m, "series": series_obj["id"]}
            for m in measurement["requested_capabilities"]
            for s in subjects
        ],
        key=lambda v: (v["subject"], v["capability"], v["series"]),
    )
    inner = {
        "schema": "harness-project-collector-request/v1",
        "project": measurement["project"],
        "collector": measurement["collector"],
        "context": measurement["context"],
        "workspace_root": str(root),
        "output_root": measurement["output_root"],
        "selection": compiled["selection"],
        "bindings": claims,
    }
    binding_path = host_dir / "binding.json"
    binding_path.write_text(
        json.dumps(
            {
                "schema": "rust-source-project-binding/v1",
                "input": inner,
                "config_digest": config_digest,
                "request": measurement,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    inventory_bin = plugin_dir / "inventory"
    plugin_py = plugin_dir / "plugin.py"
    launcher = host_dir / "collector"
    launcher.write_text(
        f"#!/usr/bin/env python3\nimport os, sys\n"
        f"os.environ['RUST_SOURCE_INVENTORY'] = {str(inventory_bin)!r}\n"
        f"os.environ['PYTHONDONTWRITEBYTECODE'] = '1'\n"
        f"os.execv({sys.executable!r}, [{sys.executable!r}, {str(plugin_py)!r}, *sys.argv[1:]])\n",
        encoding="utf-8",
    )
    launcher.chmod(0o700)

    key = host_dir / "private.pem"
    pub = host_dir / "public.der"
    subprocess.run(
        ["openssl", "genpkey", "-algorithm", "ED25519", "-out", str(key)],
        check=True,
        capture_output=True,
    )
    subprocess.run(
        ["openssl", "pkey", "-in", str(key), "-pubout", "-outform", "DER", "-out", str(pub)],
        check=True,
        capture_output=True,
    )
    keys_path = host_dir / "trusted-keys.json"
    keys_path.write_text(
        json.dumps(
            [
                {
                    "key_id": "gateproof-ephemeral",
                    "public_key": base64.b64encode(pub.read_bytes()[12:]).decode("ascii"),
                }
            ]
        ),
        encoding="utf-8",
    )

    now_ms = int(time.time() * 1000)
    req_env = {
        "protocol_version": 2,
        "result_schema_version": "1",
        "adapter": measurement["collector"]
        | {
            "executable": str(launcher),
            "source_digest": sha256_bytes(launcher.read_bytes()),
            "signature": {
                "algorithm": "ed25519",
                "key_id": "gateproof-ephemeral",
                "value": "",
            },
        },
        "invocation_id": measurement["context"]["run"],
        "step_id": "gateproof",
        "timeout_ms": 300000,
        "config_digest": config_digest,
        "artifact_root": inner["output_root"],
        "nonce": os.urandom(16).hex(),
        "issued_at_ms": now_ms,
        "expires_at_ms": now_ms + 300000,
        "args": [
            "project",
            "--binding",
            str(binding_path),
            "--binding-sha256",
            sha256_bytes(binding_path.read_bytes()),
        ],
        "environment": {},
        "capabilities": {"network": [], "resources": [], "environment": []},
        "input": inner,
    }
    signed = {
        "domain": "harness-gate/adapter-request/v2",
        "protocol_version": 2,
        "result_schema_version": "1",
        "adapter": {
            k: req_env["adapter"][k] for k in ("name", "version", "executable", "source_digest")
        }
        | {"signature": {"algorithm": "ed25519", "key_id": "gateproof-ephemeral"}},
    }
    for field in (
        "invocation_id",
        "step_id",
        "timeout_ms",
        "config_digest",
        "artifact_root",
        "nonce",
        "issued_at_ms",
        "expires_at_ms",
        "args",
        "environment",
        "capabilities",
        "input",
    ):
        signed[field] = (
            json.loads(canonical_json(req_env[field]))
            if field in ("environment", "input")
            else req_env[field]
        )
    sign_in = host_dir / "sign-in.json"
    sign_in.write_text(
        json.dumps(signed, separators=(",", ":"), ensure_ascii=False), encoding="utf-8"
    )
    sig_bin = host_dir / "sig.bin"
    subprocess.run(
        [
            "openssl",
            "pkeyutl",
            "-sign",
            "-rawin",
            "-inkey",
            str(key),
            "-in",
            str(sign_in),
            "-out",
            str(sig_bin),
        ],
        check=True,
        capture_output=True,
    )
    req_env["adapter"]["signature"]["value"] = base64.b64encode(sig_bin.read_bytes()).decode(
        "ascii"
    )
    key.unlink()

    request_path.write_text(json.dumps(req_env, indent=2) + "\n", encoding="utf-8")
    write_pinned_state()

    replay_dir = host_dir / "replay-state"
    col_out = host_dir / "collection.json"
    col = subprocess.run(
        [
            str(core),
            "--replay-state-dir",
            str(replay_dir),
            "quality",
            "collect",
            "--repository-root",
            str(root),
            "--state",
            str(state_path),
            "--trusted-keys",
            str(keys_path),
            "--output",
            str(col_out),
        ],
        capture_output=True,
        text=True,
    )
    if col.returncode != 0:
        raise SystemExit(f"harness-gate quality collect failed:\n{col.stderr}")
    collection = json.loads(col_out.read_text(encoding="utf-8"))

    (host_dir / "evidence.json").write_text(
        json.dumps(collection["evidence"], indent=2) + "\n", encoding="utf-8"
    )
    for name in ("project", "policy", "expected"):
        (host_dir / f"{name}.json").write_text(
            json.dumps(compiled[name], indent=2) + "\n", encoding="utf-8"
        )

    report_path = host_dir / "report.json"
    ev = subprocess.run(
        [
            str(core),
            "quality",
            "evaluate",
            "--source-root",
            str(root),
            "--artifact-root",
            inner["output_root"],
            "--output",
            str(report_path),
            "--project",
            str(host_dir / "project.json"),
            "--policy",
            str(host_dir / "policy.json"),
            "--expected",
            str(host_dir / "expected.json"),
            "--evidence",
            str(host_dir / "evidence.json"),
        ],
        capture_output=True,
        text=True,
    )
    if not report_path.is_file():
        raise SystemExit(f"harness-gate quality evaluate produced no report:\n{ev.stderr}")
    return ev.returncode, json.loads(report_path.read_text(encoding="utf-8")), collection


def summarize_collection(collection: dict, top_n: int = 15) -> dict:
    rows = []
    tot_cov = 0
    tot_lines = 0
    na_count = 0
    for ev in collection.get("evidence", []):
        mmap = {m["name"]: m["value"] for m in ev.get("metrics", [])}
        cc = mmap.get("complexity.cyclomatic", {}).get("value", 0)
        cov = mmap.get("coverage.line")
        if cov and cov.get("type") == "ratio":
            c, t = cov["covered"], cov["total"]
            tot_cov += c
            tot_lines += t
            cov_pct = (100.0 * c / t) if t else 0.0
        else:
            c, t, cov_pct = 0, 0, -1.0
        crap_v = mmap.get("risk.crap")
        if crap_v and crap_v.get("type") == "rational":
            crap_exact = Fraction(crap_v["numerator"], crap_v["denominator"])
            crap_f = float(crap_exact)
            rows.append(
                {
                    "crap": round(crap_f, 2),
                    "exceeds_10": crap_exact > 10,
                    "exceeds_8": crap_exact > 8,
                    "exceeds_5": crap_exact > 5,
                    "cc": cc,
                    "cov_pct": round(cov_pct, 1),
                    "covered_lines": c,
                    "total_lines": t,
                    "path": ev["subject"]["path"],
                    "line": ev["subject"]["span"]["start_line"],
                    "function": ev["subject"]["metadata"]["qualified_name"],
                }
            )
        else:
            na_count += 1
    rows.sort(key=lambda r: (r["crap"], r["cc"]), reverse=True)
    crap_gt_10 = sum(1 for r in rows if r["exceeds_10"])
    crap_gt_8 = sum(1 for r in rows if r["exceeds_8"])
    crap_gt_5 = sum(1 for r in rows if r["exceeds_5"])
    for r in rows:
        r.pop("exceeds_10", None)
        r.pop("exceeds_8", None)
        r.pop("exceeds_5", None)
    return {
        "total_functions": len(collection.get("evidence", [])),
        "measured_crap_functions": len(rows),
        "not_applicable_crap_functions": na_count,
        "covered_lines": tot_cov,
        "total_lines": tot_lines,
        "line_coverage_pct": round(100.0 * tot_cov / tot_lines, 2) if tot_lines else 0.0,
        "crap_gt_10": crap_gt_10,
        "crap_gt_8": crap_gt_8,
        "crap_gt_5": crap_gt_5,
        "top_hotspots": rows[:top_n],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--diff-base",
        help="Git base ref for diff-scoped PR CRAP enforcement (e.g. origin/main).",
    )
    mode.add_argument(
        "--full",
        action="store_true",
        help="Measure all production functions across unit and contract tests.",
    )
    parser.add_argument(
        "--enforce",
        action="store_true",
        help="Exit non-zero if Core policy evaluation fails (default for both --diff-base and --full).",
    )
    parser.add_argument(
        "--report-only",
        action="store_true",
        help="Advisory mode: do not fail on CRAP policy violations (still fails on capture/collect/integrity errors).",
    )
    parser.add_argument("--core", type=Path, help="Explicit harness-gate binary path.")
    parser.add_argument("--plugin-dir", type=Path, help="Explicit unpacked rust-source-risk 0.4.0 dir.")
    parser.add_argument(
        "--cache-root",
        type=Path,
        default=DEFAULT_CACHE_ROOT,
        help="Cache directory for pinned Core/plugin downloads and targeted capture cache.",
    )
    parser.add_argument("--output", type=Path, help="Optional path to write summary + Core report JSON.")
    args = parser.parse_args()

    enforce = not args.report_only

    changed_spans: dict[str, list[list[int]]] | None = None
    if args.diff_base:
        changed_spans = compute_changed_spans(ROOT, args.diff_base)
        if not changed_spans:
            summary = {
                "schema": "gateproof-crap-gate-summary/v1",
                "mode": "diff-scoped",
                "diff_base": args.diff_base,
                "status": "skipped_no_changed_production_rs",
                "changed_files": 0,
            }
            print(json.dumps(summary, indent=2))
            if args.output:
                args.output.parent.mkdir(parents=True, exist_ok=True)
                args.output.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
            return 0

    policy_doc = json.loads(POLICY_PATH.read_text(encoding="utf-8"))
    core = resolve_core_binary(args.core, args.cache_root)
    plugin_dir = resolve_plugin_dir(args.plugin_dir, args.cache_root)

    target_dir = args.cache_root / "targeted-build-target"
    capture_cache = args.cache_root / "targeted-capture-cache"
    target_dir.mkdir(parents=True, exist_ok=True)
    capture_cache.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="gateproof-crap-") as tmp:
        tmp_path = Path(tmp)
        tmp_path.chmod(0o700)
        capture_out = tmp_path / "capture"
        host_dir = tmp_path / "host"
        host_dir.mkdir(mode=0o700)
        clean_env = build_clean_cargo_env(tmp_path)

        cmd = [
            sys.executable,
            str(plugin_dir / "capture.py"),
            "--repository",
            str(ROOT),
            "--output",
            str(capture_out),
            "--target-dir",
            str(target_dir),
            "--cache-dir",
            str(capture_cache),
            "--manifest",
            "Cargo.toml",
            "--source-root",
            "src",
            "--input",
            "Cargo.toml",
            "--input",
            "Cargo.lock",
            "--input",
            "src",
            "--input",
            "tests",
            "--package",
            "gateprobes-rust-lean",
            "--lib-package",
            "gateprobes-rust-lean",
            "--mode",
            "targeted",
            "--project",
            "gateproof",
            "--component",
            "gateproof",
            "--artifact-subdir",
            "rust-source-risk",
        ]
        if changed_spans is not None:
            spans_file = tmp_path / "changed-spans.json"
            spans_file.write_text(json.dumps(changed_spans), encoding="utf-8")
            cmd += ["--changed-spans", str(spans_file)]

        cap = subprocess.run(cmd, env=clean_env, capture_output=True, text=True)
        if cap.returncode != 0:
            raise SystemExit(f"rust-source-risk capture.py failed:\n{cap.stdout}\n{cap.stderr}")

        bundle = json.loads((capture_out / "bundle.json").read_text(encoding="utf-8"))
        subjects = bundle["request"]["parameters"]["subjects"]
        if not subjects:
            summary = {
                "schema": "gateproof-crap-gate-summary/v1",
                "mode": "diff-scoped" if changed_spans is not None else "full",
                "diff_base": args.diff_base,
                "status": "skipped_no_changed_production_functions",
                "changed_files": len(changed_spans or {}),
            }
            print(json.dumps(summary, indent=2))
            if args.output:
                args.output.parent.mkdir(parents=True, exist_ok=True)
                args.output.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
            return 0

        eval_rc, core_report, collection = run_signed_core_cycle(
            core, plugin_dir, bundle, policy_doc, host_dir
        )
        metrics_summary = summarize_collection(collection)
        decision = (
            core_report.get("aggregate", {}).get("state")
            or core_report.get("decision")
            or core_report.get("status")
        )
        summary = {
            "schema": "gateproof-crap-gate-summary/v1",
            "mode": "diff-scoped" if changed_spans is not None else "full",
            "diff_base": args.diff_base,
            "enforce": enforce,
            "core_version": CORE_VERSION,
            "collector_version": PLUGIN_VERSION,
            "series_id": bundle["series"]["id"],
            "core_exit_code": eval_rc,
            "core_decision": decision,
            "metrics": metrics_summary,
        }

        print(
            f"GateProof CRAP Gate ({summary['mode']}): "
            f"functions={metrics_summary['total_functions']}, "
            f"line_cov={metrics_summary['line_coverage_pct']}% "
            f"({metrics_summary['covered_lines']}/{metrics_summary['total_lines']}), "
            f"CRAP>10={metrics_summary['crap_gt_10']}, "
            f"CRAP>8={metrics_summary['crap_gt_8']}, "
            f"CRAP>5={metrics_summary['crap_gt_5']}, "
            f"core_exit={eval_rc}"
        )
        for row in metrics_summary["top_hotspots"]:
            marker = "!!" if row["crap"] > 10 else "  "
            print(
                f"  {marker} CRAP={row['crap']:>6.2f} | CC={row['cc']:>2} | "
                f"cov={row['cov_pct']:>5.1f}% ({row['covered_lines']:>3}/{row['total_lines']:<3}) | "
                f"{row['path']}:{row['line']} {row['function']}"
            )

        if args.output:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(
                json.dumps({"summary": summary, "core_report": core_report}, indent=2) + "\n",
                encoding="utf-8",
            )

        if enforce and eval_rc != 0:
            print(
                f"ERROR: harness-gate Core rejected CRAP <= 10 policy (exit={eval_rc}, "
                f"CRAP>10={metrics_summary['crap_gt_10']}).",
                file=sys.stderr,
            )
            return eval_rc
        return 0


if __name__ == "__main__":
    sys.exit(main())
