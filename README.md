# GateProof (`gateprobes-rust-lean` v0.1.0)

Pure-Rust formal verification engine for **GateHouse** (`Cargo.toml` / `plugin.json` `0.1.0`) that integrates
**Rust -> Lean 4** extraction, obligation coverage, and dual-kernel proof
verification into Harness-Gate Schema v2 workflows (`#![forbid(unsafe_code)]`,
zero Python runtime dependency).

> Migrated with full history from `musutrade/GateProbes` (`plugins/rust-lean-formal`).
> The CLI binary name remains `gateprobes-rust-lean` for full downstream compatibility.

## Verification modes

| Mode | Engine | Guarantees |
| --- | --- | --- |
| `lightweight` | `cargo --offline hax` + `lean` (`#print axioms`) | Diagnostic-only onboarding & fast axiom check (`diagnostic_only = true`, `verified_theorems = 0`, `lean_kernel = not_applicable`; uses frozen read-only `bwrap` `LEAN_PATH` under `aeneas_core`). |
| `strict` | `cargo-hax` + `lake comparator` (`bwrap` sandbox) + `syn`/`.llbc` coverage | Exact theorem statement matching against sorry-free protected contract, shared `Prelude`/`helpers` protection, `starter_identity` ban, function obligation coverage + structured `pending_obligations`. |
| `critical` | Everything in `strict` + `nanoda_bin` external kernel | Independent dual-kernel acceptance (`Lean default kernel` + `nanoda_bin`) inside `bwrap`. |

## Commands

```sh
# Check toolchain & runtime profile readiness (`minimal_prelude` or `aeneas_core`)
gateprobes-rust-lean doctor --mode critical --runtime-profile minimal_prelude --format json
gateprobes-rust-lean doctor --mode critical --runtime-profile aeneas_core --runtime-bundle /path/to/frozen-bundle --format json

# Initialize starter files (lightweight onboarding template)
gateprobes-rust-lean scaffold --project-root /path/to/rust-project

# Verify in strict/critical mode against a host-pinned baseline contract
gateprobes-rust-lean verify \
  --contract proofs/formal-contract.toml \
  --baseline-contract /trusted/base/proofs/formal-contract.toml \
  --require-baseline

# Opt-in incremental Lean sub-module `.olean` reuse (default remains `full_group`)
gateprobes-rust-lean verify \
  --contract proofs/formal-contract.toml \
  --baseline-contract /trusted/base/proofs/formal-contract.toml \
  --require-baseline \
  --cache-dir /path/to/cache \
  --incremental
```

## Runtime Profiles & Staged Diagnostics (G0–G1)

- **Explicit runtime profile (`minimal_prelude` | `aeneas_core`)**: Defaults to
  `minimal_prelude` (100% compatible with existing contracts) and binds a
  deterministic SHA-256 digest even for the built-in prelude. `aeneas_core`
  enforces mandatory core modules (`Aeneas`, `CoreModels`) and package closure
  (`aeneas`, `hax-lean`, `mathlib`, `batteries`, `aesop`, `Qq`, append-only),
  verifies the frozen `gateprobes-lean-runtime/v1` offline bundle format
  (`runtime-manifest.json` + byte-sorted `files.sha256` covering `lib/lean` and
  `manifests` with `bundle_sha256 == sha256(files.sha256)`, path-traversal/symlink/extra-file/tamper
  rejection, host Lean/Lake version checks), mounts the frozen runtime strictly
  read-only via `bwrap --ro-bind` + `--unshare-all` (zero hardlinks/copies into
  writable build dirs) for both `doctor` probes and `verify` compilation/export,
  enforces offline extraction (`cargo --offline hax` + `CARGO_NET_OFFLINE=true`),
  and verifies `gateprobes-tool-lock/v1` versions and SHA-256 digests against
  live discovered `cargo-hax`, `charon`, `aeneas`, `lean`, `lake`, and
  `nanoda_bin` binaries.
- **Independent stage breakdown (`stages` & `structured_diagnostics`)**: Splits
  `extract`, `assemble`, `lean`, `lean_kernel`, `nanoda_kernel`, and `unmapped`
  statuses/counts (never counting `not_run`/`not_applicable` as passed, recording
  `lean_kernel`/`nanoda_kernel` strictly from real kernel start/accept/reject
  signals rather than pre-kernel `compareAt`/`checkAxioms` failures, separating
  mapping gaps from `mapped_unproved_functions`, and zeroing `verified_theorems`
  on overall failure or `lightweight` `diagnostic_only` runs). Preserves Rust
  source spans and root-cause categories (`unsupported_float_expr` scoped to the
  actual error span, `aeneas_extract_error`, `missing_external_def`,
  `missing_runtime_symbol`, `runtime_bundle_incomplete`, `runtime_digest_mismatch`,
  `forbidden_construct`, etc.).
- **Static & external-template red lines**: Rejects `FunsExternal*` /
  `TypesExternal*` template `axiom`/`opaque` stubs during `assemble` and rejects
  `sorry`/`admit`/`axiom`/`opaque`/`native_decide` in candidate `Model.lean`,
  `Solution.lean`, and unbaselined helpers (distinct from comparator's
  ephemeral TempDir `Challenge.lean`).

## Robust Module Assembly & Trait Impl Coverage (G2)

- **Dependency-ordered multi-module assembly**: Replaces blind first-`Extraction/`
  selection and blank-line block splitting with a structural Lean module parser
  and topological dependency assembler across `Types.lean`, `Funs.lean`,
  `FunsExternal.lean`, `Assumptions/**/*.lean`, and multi-module outputs.
  Preserves real `import`, `open`, `set_option`, `noncomputable section`,
  `namespace` scopes, inline `@[...]`/indented declarations, and internal blank
  lines inside declarations. Fails closed at `stages.assemble` on multiple
  candidate `Extraction/` directories, missing imported modules, cyclic module
  dependencies, ambiguous duplicate FQNs, unconsumed dangling attributes/content,
  filesystem read failures, or any single-/multi-line unproved
  `axiom`/`opaque`/`sorry`/`admit` stub anywhere under `Extraction/**/*.lean`
  (including nested `*_Template.lean`) or `Assumptions/**/*.lean`.
- **Business trait impl vs derive separation & 3-way alignment**: Scans both
  inherent `impl`s and explicit business `trait impl`s (`crate::mod::<Self as Trait>::method`,
  preserving qualified `Self` paths, generics, and non-path types such as `&T`,
  and rejecting duplicate normalized `syn` keys) in `syn` and Charon `.llbc`
  without blind `Impl::Trait` or prefix-based `*.Insts.*` skipping. Excludes
  only compiler-generated closure impls and `#[derive(...)]` helper impls
  verified by exact `(file, span, target_type, derived_traits)` provenance
  (reported in both `coverage.summary.skipped_derived_helper_impls` and the
  itemized `coverage.skipped_derived_helper_impls` array). Aligns every business
  trait impl 1-to-1 across `syn`, `.llbc`, and exact Lean elaborated type
  constants (`*.Insts.<Trait>.<method>`, stored in `coverage.functions[].lean_const`)
  with mandatory Rust doc identity verification, reverse uniqueness, and
  `Challenge.lean`-only isolated `GATE_TYPE_CONSTS` parsing. Hardens
  `baseline_approved` so baseline-registered functions always require direct
  elaborated type constant binding (never relaxing to `transitive_llbc_call`
  when extra theorems are appended). Known `syn` normalization limitation:
  `const` generic arguments and array lengths (`[T; N]`) normalize to `_`
  (any resulting key collision fails closed at `syn` scan time).

## Workspace Dependency Closure & Controlled Cache (G3–G4)

- **Offline workspace dependency closure (G3)**: Resolves and isolates the target
  crate's full internal `path` dependency closure (including transitive sibling
  crates, root `[workspace.dependencies]` / `[workspace.package]` inheritance
  with Edition 2021 vs 2024 `default-features = false` semantics, `build.rs` and
  internal `build-dependencies`, `features` / `no_default_features` / `--cfg`
  propagation, and `Cargo.lock` binding) via offline `cargo metadata --offline`.
  Prechecks every reachable manifest, `#[path]` / nested `#[cfg_attr(..., path = ...)]`
  (with raw-identifier `r#` normalization and `TokenStream` unverified-`mod`
  guard), symlink, and `[target.<cfg>]` dependency boundary before first read
  and before extraction, failing closed on any workspace escape, cycle,
  divergent normal vs build feature set on shared packages, or external
  registry/git dependency.
- **Controlled, concurrency-safe offline cache (G4)**: Opt-in via `--cache-dir <DIR>`
  or `RUST_LEAN_CACHE_DIR=<DIR>` (disabled by default for full backward
  compatibility). Caches **only** raw `cargo --offline hax into lean` artifacts
  (`extract/v1/<key>/`: per-crate `proofs/lean/**` + `.llbc`) and compiled
  `Model.olean` (`model/v1/<key>/`) using content-addressed deterministic keys
  binding plugin version, `tool_lock_sha256`, `toolchain_digest_sha256`, full
  `manifest_sha256` + `rust_sources_closure_sha256` + `cargo_lock_sha256`,
  workspace dependency closure, `features`/`no_default_features`/`cfg`/extraction
  flags, `runtime_profile` + `runtime_manifest_sha256` + `runtime_bundle_sha256`
  + `native_clamp_adapter` state/SHA, and `Model.lean` (`prelude`/`helpers`)
  digests.
- **Hard red lines & concurrency isolation**:
  - **Zero verdict/receipt reuse (`cache.verdicts_cached = false`)**: Warm hits
    always restore verified files into a fresh per-invocation `TempDir` and
    re-run assembly, external-template checks, `native_clamp_adapter` LLBC audit,
    static forbidden/compat-injection scans, `baseline_audit`, `coverage`,
    `Challenge.lean` & `Solution.lean` compilation/export inside `bwrap --ro-bind`,
    Lean default kernel verification, and (`critical` mode) `nanoda_bin`
    verification from scratch.
  - **Atomic staging & Fail-Closed tamper checks**: Every entry is written to a
    unique `.staging/` directory with `entry.json` (per-file SHA-256 manifest) +
    `entry.json.sha256` sidecar and published via atomic POSIX `rename` (with
    idempotent concurrent-winner verification). Reads reject any symlink,
    path traversal, unexpected extra file, missing file, digest mismatch, or
    overlap with a read-only frozen runtime bundle Fail-Closed
    (`cache_integrity_error`, `verified_theorems = 0`, exit 1).

## Callsite Anchors, Lean Sub-Modules & Failure Attribution (#2)

- **Fail-closed `translation.json` & G4 cache binding**: Extraction passes
  `--aeneas-args=... -emit-json` and validates `translation.json` against
  `aeneas-translation-json/v1` (pinned Aeneas version, crate match, unique
  `def_id` and local `lean_name`, valid source spans). G4 extract caching binds
  `emit_translation_json`, `translation_json_schema_version`, and
  `locked_aeneas_version` into the cache key and verifies
  `translation_json_sha256` on restore.
- **Per-callsite inventory & `branch_path_signature` anchors**: Builds a full
  `gateproof-callsite-inventory/v1` anchoring every project-local callsite by
  `(caller_def_path, callee_def_path, branch_path_signature, ordinal_in_branch)`
  with normalized `branch-path-sig/v1` paths (`bool:true`/`bool:false`,
  `variant:<adt>#<idx>`, `int:<type>:<val>`, `otherwise`, `root`) paired with
  host-pinned `obligation_id` entries in `[[callsites]]` (see
  `docs/callsite-branch-signature.md`). Enforces argument-role constraints
  (`ArgRoleSpec`) to catch argument-order swaps even when result theorems prove.
- **Compositional Lean sub-module `.olean` layout**: Explicit `[[spec_modules]]`
  (or `[callsite_policy].submodule_layout = true`, `lean-submodule-layout/v1`)
  renders leaf-to-entry `Solution/<ModuleName>.lean` units compiled in
  topological `layer_depth` order to `out/Solution/<ModuleName>.olean`, while
  `Challenge.lean` imports only `Model` and root `Solution` is verified
  identically across `strict` and `critical` modes.
- **Per-callsite failure attribution & safe whole-group re-verification**:
  Emits `gateproof-callsite-diagnostics/v1` classifying theorems and callsites
  as `passed`, `primary_failure`, `blocked_by_dependency`, `not_run`, or
  `unknown`, isolating Lean error-recovery synthetic `sorry`/`sorryAx` lines
  from real kernel verdicts. Safe whole-group re-verification checks baseline
  callsite policy and binds reports via `gateproof-verification-receipt/v1`.

## Dependency-Driven Incremental Re-Verification (#3)

- **Opt-in `--incremental` CLI flag (default `full_group`)**: Incremental Lean
  sub-module `.olean` reuse is strictly opt-in via `verify --incremental`;
  default execution remains `full_group` per the benefit stability gate
  (`BenefitGateConfig` / `evaluate_incremental_benefit`).
- **Bidirectional dependency reverse-closure**: Computes the affected set over
  the union of baseline and candidate dependency graphs (`gateprobes-dep-graph/v1`),
  propagating reverse dependencies across Rust functions, callsites, explicit
  theorems, helper lemmas, Lean sub-modules, `Model`, runtime, and contract
  groups. Any unknown dependency, version mismatch, baseline migration, or cache
  corruption fails closed to `full_group` with explicit `fallback_events`.
- **Version-bound artifact keys & fresh candidate receipts**: Binds plugin
  version, `translation_json_schema_version`, `locked_aeneas_version`,
  `branch_path_signature_version`, `module_layout_version`, toolchain/runtime
  digests, contract/model digests, and exact imported `.olean` SHA-256s into
  `gateprobes-incremental-key/v1` and `gateprobes-solution-module-cache/v1`.
  Enforces `verdicts_cached = false`, regenerates the full callsite inventory
  every run, executes live Lean (and `nanoda_bin` in `critical`) kernels, and
  mints a fresh `gateprobes-incremental-receipt/v1` (`CandidateReceipt`) per
  candidate.
- **6-stage profiling & equivalence verification**: Records `SixStageTimings`
  (`charon`, `aeneas`, `Model.olean`, `Solution` sub-modules, `comparator`,
  `nanoda`) separating fixed tool/kernel startup from saveable proof compile
  cost, plus module hit rate (`hit_rate_bps`) and RSS snapshots. Full-vs-incremental
  equivalence verification enforces identical pass/fail verdicts, theorem sets,
  and kernel states before any incremental path is eligible.

## Trust boundaries & anti-downgrade policy

- **Zero-`sorry` committed files**: `formal-contract.toml` stores theorem signatures
  without `:= by sorry`; `Challenge.lean` is synthesized exclusively inside an
  ephemeral `TempDir` for `lake comparator`, preserving `audit.toml`'s blanket ban
  on `sorry`, `admit`, `axiom`, and `native_decide` in `proofs/**/*.lean`.
- **Host-pinned baseline**: Passing `--baseline-contract` (pointing into a
  complete host-controlled read-only base-SHA tree containing the baseline
  contract together with its sibling `Prelude` and `helpers`, never copying only
  a single TOML) with `--require-baseline` rejects mode downgrades
  (`critical -> strict -> lightweight` or deleted config), `Prelude`/helper
  tampering, extraction or coverage scope narrowing, axiom widening, theorem
  deletion/modification, obligation removal, and PR self-approved new waivers.
- **Function obligation coverage (`syn` + Charon `.llbc` + Lean-elaborated types)**:
  Cross-checks module-qualified Rust functions from `syn` (excluding
  `#[cfg(test)]`) against Charon `.llbc` local `fun_decls` (with span-based
  disambiguation of same-name inherent `impl` methods such as `ByDay::ready` vs
  `ByMonth::ready`). Rejects `has_errors = true`, mismatched `crate_name`,
  missing/malformed `.llbc`, `syn`-only unextracted functions (`#[cfg(not(hax))]`),
  and new/unbaselined mappings lacking exact Lean-elaborated theorem-type
  constant references (`info.type.getUsedConstants`, immune to comments,
  strings, and local binder names) or transitive `.llbc` call-graph reachability.
  Obligation coverage checks **structural contract registration & linkage only**;
  Lean/`nanoda_bin` kernels verify the **declared theorem statements** (not
  unstated business semantics).

### Formal vs. non-formal verification boundary

Not everything in Rust belongs in Lean 4. GateProof targets pure, deterministic,
zero-I/O, `#![forbid(unsafe_code)]` decision kernels inside an offline
workspace-internal closure. Functions or crates blocked by heavy external
registry/Git dependencies, `dyn Trait` dispatch, opaque stdlib stubs,
`build.rs`/proc-macros, or OS/DB/I/O boundaries should be **explicitly excluded**
from mandatory Lean 4 verification rather than forced through fragile extraction
workarounds or unverified axioms:

- **Honest exclusion, never fake `PASS`**: Excluded code is recorded as non-formal
  (never counted as Lean `PASS`, never hidden via empty `pending_obligations` or
  synthetic `sorryAx`) and scope changes require independent baseline re-approval.
- **Alternative assurance + pure kernel extraction**: Production workspaces with
  heavy runtime dependencies should extract core decision logic into a
  zero-external-dependency workspace kernel crate called directly by production
  targets, while governing excluded I/O shells with integration, concurrency/DB,
  OS fault-injection, fuzz/property tests, mutant wiring checks, and CRAP `<= 10`.
- See [docs/verification-boundaries.md](docs/verification-boundaries.md) for the
  full normative stop boundary, exclusion taxonomy, 4-layer call-chain binding
  pattern, and quick decision checklist.

## Self-Governance & CRAP Gate

`GateProof` dogfoods **GateHouse (`harness-gate 0.15.2`)** together with
**`rust-source-risk 0.4.0`** (`rust-treesitter-line-crap-v1`):

- **Module & lint hygiene**: `scripts/check_module_hygiene.py` enforces `<= 850`
  lines per production `.rs` file and `0` `#[allow(...)]` / `#![allow(...)]` /
  `#[expect(...)]` suppressions across `src/` and `tests/`, alongside
  `[lints.clippy] cognitive_complexity = "deny"` (`clippy.toml`:
  `cognitive-complexity-threshold = 10`).
- **Fail-closed CRAP enforcement**: Both PR diff-scoped runs and full `main`
  runs execute signed `harness-gate quality collect` + `quality evaluate`
  against `.harness-gate/crap-policy.json` (**`risk.crap <= 10`** fail-closed,
  `--enforce` by default).
- **Local commands**:
  ```sh
  harness-gate config check
  python3 scripts/check_module_hygiene.py
  python3 scripts/run_crap_gate.py --diff-base origin/main --enforce
  python3 scripts/run_crap_gate.py --full --enforce
  ```
