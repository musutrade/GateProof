# Callsite Anchor, `branch_path_signature`, `translation.json`, and Lean Sub-Module Layout Specification

This document defines the normative contract implemented for **GateProof #2** (`musutrade/GateProof#2`) and consumed by **GateProof #3** (`musutrade/GateProof#3`).

## 1. Cross-Version Stable Callsite Anchor

Every project-local callsite is uniquely anchored by:

```text
(caller_def_path, callee_def_path, branch_path_signature, ordinal_in_branch)
```

paired with a host-pinned `obligation_id` in the trusted baseline contract (`[[callsites]]`).

- LLBC statement IDs (`llbc_stmt_id`), CFG basic-block IDs, temporary local indices, and source line/column numbers are **per-extraction metadata only** and MUST NEVER be used as cross-version callsite identity keys.
- Function-level coverage (`src/coverage/`) remains intact and read-only; per-callsite verification NEVER substitutes `baseline_approved` or `transitive_llbc_call`.

## 2. `branch_path_signature` Normalization (`branch-path-sig/v1`)

Algorithm constant: `BRANCH_PATH_SIGNATURE_VERSION = "branch-path-sig/v1"`.

A `branch_path_signature` is the `/`-joined sequence of canonical `BranchDecision` segments from function entry to the callsite (`"root"` when empty):

| Decision Kind | Canonical Segment | Meaning |
| --- | --- | --- |
| Boolean branch | `bool:true` / `bool:false` | Canonical boolean condition branch (including Charon's `[Bool(false), 1]` + `fallback: 0` representation) |
| Enum / ADT variant | `variant:<adt_path>#<variant_idx>` | Discriminant match arm keyed by canonical ADT path and variant index |
| Integer literal arm | `int:<type>:<value>` | SwitchInt arm keyed by scalar type and value |
| Default / wildcard arm | `otherwise` | Non-boolean fallback arm |

### Semantics-Preserving Rewrites Guaranteed to Keep Anchor Stable (Positive Corpus)

1. **Formatting, comments, and blank lines**: shifting line/column numbers never alters the anchor.
2. **Local `let` extraction**: binding intermediates (`let x = available; within(end, x, cutoff)`) preserves both `branch_path_signature` and resolved `ArgOrigin` via copy/move chain resolution.
3. **`if cond { A } else { B }` ↔ `match cond { true => A, false => B }`**: both normalize to `bool:true` and `bool:false`.
4. **Early-return fallthrough collapsing**: when one branch of a `Switch` unconditionally terminates (`Return` / `Abort`) and exactly one sibling branch falls through to post-switch continuation statements, the continuation inherits the falling-through branch's canonical `BranchDecision`.
5. **Reordering `match` arms** (e.g., `Some(v) => .., None => ..` ↔ `None => .., Some(v) => ..`): arms are tagged by `(adt_path, variant_idx)`, not textual order.
6. **Join-point reset**: when multiple branches fall through and rejoin before a subsequent call, the join continuation returns to the pre-switch path.

### Structural Changes Guaranteed to Trigger Anchor Diff / Blocking (Negative Corpus)

1. **Adding an unregistered call** in any branch (increases `ordinal_in_branch` or introduces a new anchor).
2. **Deleting a call or inlining a callee** (removes a registered anchor).
3. **Moving a call across branches** (e.g., `bool:true` ↔ `bool:false`).
4. **Wrapping/unwrapping a call in an additional conditional guard** (changes path depth, e.g., `root` ↔ `bool:false`).
5. **Swapping argument roles** (e.g., `within(end, cutoff, available)`): anchor stays the same, and `ArgRoleSpec` origin checking catches the swap even when `Pre_f = True` and result theorems still prove.

## 3. Fail-Closed `translation.json` Schema & G4 Cache Binding

- Schema constant: `TRANSLATION_JSON_SCHEMA_VERSION = "aeneas-translation-json/v1"`.
- Supported Aeneas versions: `SUPPORTED_AENEAS_VERSIONS = &["build-cfd79c8"]` (further pinned via `gateprobes-tool-lock/v1` and `[runtime].aeneas_version`).
- `cargo hax into lean` always passes `--aeneas-args=... -emit-json`.
- `src/callsite/translation.rs` enforces required top-level fields (`aeneas_version`, `charon_version`, `crate`, `functions`, `types`, `globals`, `trait_decls`, `trait_impls`), crate match, unique `def_id`, unique local `lean_name`, valid source spans, and locked Aeneas version. Missing, malformed, ambiguous, or incompatible outputs fail closed.
- G4 extract cache (`src/cache/`) binds `emit_translation_json`, `translation_json_schema_version`, and `locked_aeneas_version` into `ExtractCacheKeyInput`, includes `translation.json` in atomic payload staging/verification, and verifies `translation_json_sha256` against the payload on restore.

## 4. Lean Sub-Module `.olean` Layout (`lean-submodule-layout/v1`)

To enable module-level incremental `.olean` reuse in **GateProof #3** (`Lean 4` caches at `.olean` module granularity):

- Explicit `[[spec_modules]]` (or `[callsite_policy].submodule_layout = true`) renders leaf-to-entry modules under `Solution/<ModuleName>.lean`, compiled in ascending topological `layer_depth` order to `out/Solution/<ModuleName>.olean`:
  - Depth 0 (leaves): e.g. `Solution.LeafWithin` -> `out/Solution/LeafWithin.olean` (imports `Model`)
  - Depth 1 (mid layer): e.g. `Solution.Guarded` -> `out/Solution/Guarded.olean` (imports `Model`, `Solution.LeafWithin`)
  - Depth 2 (entry layer): e.g. `Solution.Entry` -> `out/Solution/Entry.olean` (imports `Model`, `Solution.Guarded`)
- Root `Solution.lean` imports `Model` and all `Solution.<ModuleName>` modules and compiles to `out/Solution.olean`.
- `Challenge.lean` imports ONLY `Model` and `Lean.Elab.Command` (never `Solution` or `Solution.*`).
- `leanexport Solution -- <targets>` and `lake comparator` (+ `nanoda_bin` in `critical` mode) verify the root `Solution` environment identically across `strict` and `critical` modes.
