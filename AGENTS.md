# GateProof (`gateprobes-rust-lean`) — Agent Guide

`GateProof` is the standalone Rust -> Lean 4 formal verification engine for **GateHouse** (`musutrade/GateHouse`).

## Codebase Layout

- `src/workspace/` — Offline Cargo workspace closure, manifest inheritance, symlink/path prechecks, and feature graph resolution (`mod.rs`, `manifest.rs`, `precheck.rs`, `mod_scan.rs`, `path_walker.rs`, `path_attrs.rs`, `metadata.rs`, `features.rs`, `copy.rs`, `paths.rs`).
- `src/coverage/` — `syn` AST scan, derive separation, Charon `.llbc` parsing, Lean elaborated constant alignment, obligation evaluation, and `native_clamp_adapter` verification (`mod.rs`, `derive.rs`, `syn_scan.rs`, `llbc.rs`, `lean_const.rs`, `evaluate.rs`, `clamp.rs`, `clamp_verify.rs`, `tests.rs`).
- `src/extract/` — `cargo-hax` / Aeneas extraction, structural Lean module parsing, and topological module assembly (`mod.rs`, `hax.rs`, `lean_parse.rs`, `assemble.rs`, `tests.rs`).
- `src/runtime/` — Runtime profiles (`minimal_prelude`, `aeneas_core`), frozen v1 bundle verification, `bwrap` sandboxing, and `gateprobes-tool-lock/v1` checks (`mod.rs`, `bundle.rs`, `manifest.rs`, `sandbox.rs`, `tests.rs`).
- `src/verify/` — Top-level `verify` orchestration across `lightweight`, `strict`, and `critical` modes (`mod.rs`, `strict.rs`, `lightweight.rs`, `helpers.rs`).
- `src/comparator/` — Ephemeral `Challenge.lean` / `Solution.lean` rendering, `lake comparator` + `nanoda_bin` execution, and verdict parsing (`mod.rs`, `compile.rs`, `render.rs`, `tests.rs`).
- `src/diagnostics/` — Stage breakdown, error classification, compat-alias injection guard, and external-template axiom checks (`mod.rs`, `compat_guard.rs`, `external_templates.rs`, `tests.rs`).
- `src/cache/` — Content-addressed offline extract & `Model.olean` cache with atomic staging and tamper rejection (`mod.rs`, `fs_guard.rs`, `verify_entry.rs`).
- `src/contract/` — `formal-contract.toml` schema, sorry-free statement checks, waiver validation, and host-pinned baseline anti-downgrade verification (`mod.rs`, `baseline.rs`, `tests.rs`).
- `src/toolchain/` — Isolated Cargo env, tool discovery, and `doctor` checks (`mod.rs`, `probe.rs`, `tests.rs`).
- `src/axioms.rs`, `src/cli.rs`, `src/config.rs`, `src/process.rs`, `src/scaffold.rs` — Standalone focused modules.
- `tests/` — Contract and live end-to-end tests (`tests/contract.rs`, `tests/common/corpus.rs`).

## Module Hygiene & Engineering Red Lines

- **Fail-closed formal verification**: Never count `not_run`/`not_applicable` as passed, never weaken mode/axioms/baselines, and never reuse cached verdicts (`cache.verdicts_cached = false`).
- **Keep production files small**: Every production `src/**/*.rs` file must stay **<= 850 lines** (enforced by `python3 scripts/check_module_hygiene.py`). Put unit tests in sibling `tests.rs` files rather than appending hundreds of test lines to production files.
- **Zero lint suppressions**: `#[allow(...)]`, `#![allow(...)]`, and `#[expect(...)]` are forbidden across both `src/` and `tests/` (`0` allowed, enforced by `scripts/check_module_hygiene.py`); use explicit context/request structs instead.
- **Cognitive complexity**: `Cargo.toml` enforces `[lints.clippy] cognitive_complexity = "deny"` with `clippy.toml` (`cognitive-complexity-threshold = 10`) under `cargo clippy --locked --all-targets -- -D warnings`.
- **CRAP Gate (active, `rust-source-risk 0.4.0` + `harness-gate 0.15.2`)**: Every production function across the repository must satisfy exact **CRAP `<= 10`** under `.harness-gate/crap-policy.json` (enforced by default in both `scripts/run_crap_gate.py --diff-base origin/main --enforce` on PRs and `scripts/run_crap_gate.py --full --enforce` on `main`).

## Standard Validation Commands

```bash
cargo fmt -- --check
cargo clippy --locked --all-targets -- -D warnings
python3 scripts/check_module_hygiene.py
cargo test --locked
cargo build --locked --release

# GateHouse flow & CRAP gate (strict CRAP <= 10 default enforcement)
harness-gate config check
python3 scripts/run_crap_gate.py --diff-base origin/main --enforce
python3 scripts/run_crap_gate.py --full --enforce
```
