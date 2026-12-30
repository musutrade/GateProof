# Formal Verification Boundaries & Explicit Non-Formal Exclusion Guide

This document defines the normative engineering boundary between Rust code that **should** be formally verified with **GateProof** (Rust -> Lean 4) and Rust code that **must be explicitly excluded** from Lean 4 extraction and verified through rigorous alternative assurance instead.

## 1. Formal Verification Sweet Spot (What GateProof Targets)

GateProof delivers the highest assurance-per-engineering-hour on **pure decision kernels and state-transition logic** that govern allow/block, safety, accounting, scheduling, or policy invariants.

Target crates and modules in the formal verification sweet spot share these properties:

- **Deterministic & pure**: Output depends solely on explicit inputs (no wall-clock reads, randomness, global mutable state, or ambient environment queries).
- **Dependency-free or workspace-internal pure Rust**: Zero external registry or Git dependencies; any dependencies are local workspace pure-Rust crates within GateProof's offline G3 closure.
- **Zero I/O**: No filesystem, network, database, IPC, or subprocess operations.
- **Memory-safe & static dispatch**: `#![forbid(unsafe_code)]`, no raw pointer FFI, and no `dyn Trait` dynamic dispatch.
- **Concise, auditable proof surface**: Algebraic data types (`enum` / `struct`), bounded arithmetic, threshold/ratchet comparisons, state machines, and explicit verdict combinators that map cleanly through `cargo-hax` / Charon / Aeneas to Lean 4 and dual-kernel verification (`Lean` default kernel + `nanoda_bin`).

### Reference Architecture: GateHouse `verified-kernels`

GateHouse exemplifies this boundary with its `gatehouse-verified-kernels` crate: a standalone, zero-external-dependency, zero-I/O, `#![forbid(unsafe_code)]` crate compiling on 100% stable Rust that houses focused decision modules (`comparison`, `policy`, `ratchet`, `verdict`, `lease`, `scheduler`, `evidence`, `plan`, `adapter`). Production CLI, process, and I/O layers invoke these kernels directly, while GateProof extracts and verifies the kernel crate directly in Lean 4 without stubs or shadow models.

## 2. Explicit Stop Boundary (What Must NOT Be Forced Into Lean 4)

Not every Rust crate or function belongs in Lean 4. Real-world Rust systems carry language and ecosystem constructs that lie outside high-ROI Charon/Aeneas extraction. Attempting to push these layers through Lean 4 produces brittle maintenance debt, opaque axioms, or weakened trust boundaries.

### Constructs & Layers Outside the Formal Stop Boundary

| Boundary Category | Examples in Production Rust | Why It Stops Outside Lean 4 |
| --- | --- | --- |
| **External Git/registry runtime deps** | Async runtimes (`tokio`), HTTP/gRPC servers & clients, TLS stacks, DB drivers/ORMs, cloud/queue SDKs | Pulls massive transitive dependency trees outside offline workspace-internal extraction; runtime semantics live outside pure functional models. |
| **`build.rs` C/ASM & proc-macros** | Native C/C++/ASM compilation in `build.rs`, FFI bindings, complex code-generating proc-macros | Non-Rust build artifacts and opaque macro expansions cannot be trusted or soundly modeled by offline pure-Rust extraction. |
| **Dynamic dispatch** | `Box<dyn Error>`, `Arc<dyn Store>`, `&dyn Trait`, type-erased closures | Open-world vtable dispatch breaks closed static call-graph extraction and requires unbounded behavioral specs over arbitrary implementations. |
| **Opaque stdlib & runtime stubs** | `std::io::Error`, `String::trim` / allocator & formatting internals, OS-backed time/env/collections | Modeling low-level stdlib/alloc internals forces unverified `FunsExternal*`/`TypesExternal*` stubs or constant runtime drift. |
| **Platform-conditional OS hooks** | `#[cfg(windows)]` / `#[cfg(target_os = "linux")]` adapters, syscalls, signal/process/filesystem/IPC glue | Behavior depends on kernel ABI and host OS state rather than platform-independent pure computation. |
| **SQL/DB transactions & locking** | SQL query execution, connection pools, isolation levels, distributed locks, mutex/condvar orchestration | Correctness depends on database engine semantics, crash recovery, and concurrent interleavings rather than single-threaded pure functions. |
| **Cryptographic primitives** | Constant-time ciphers, hash compression functions, elliptic-curve arithmetic, CSPRNGs | Requires specialized cryptographic verification (e.g., side-channel/constant-time tooling) and audited libraries rather than general application Aeneas extraction. |
| **UI, CLI & network shells** | Terminal/web UI rendering, argument parsing, serialization/deserialization boilerplate, transport framing | High churn, heavy external dependencies, and I/O-bound behavior; better governed by contract tests, fuzzing, and strict complexity bounds. |

### Normative Design Principle

1. **NEVER weaken GateProof's offline workspace-internal trust boundary**: Do not permit network access during extraction, bypass G3 dependency closure checks, or pull unverified external registry/Git crates into the proof workspace.
2. **NEVER inject unverified opaque axioms**: Do not add `axiom`, `opaque`, `sorry`, `admit`, `native_decide`, or unproved `FunsExternal*` / `TypesExternal*` template stubs to force an unextractable function to compile in Lean 4.
3. **NEVER force heavy runtime crates through fragile extraction workarounds**: Do not rewrite production runtime plumbing into brittle extraction hacks or maintain disconnected parallel "toy models".
4. **Explicitly exclude instead**: Functions or crates that cannot be proved in Lean 4 due to Rust language or ecosystem limitations **MUST be explicitly excluded from mandatory Lean 4 verification** and governed under Section 3.

## 3. Explicit Exclusion ≠ Zero Verification (Honest Classification & Alternative Assurance)

Excluding a crate or function from Lean 4 means shifting it to an explicit, auditable non-formal verification track — **never** dropping assurance or misreporting it as formally proved.

### Normative Exclusion Taxonomy

Every excluded boundary MUST carry an explicit, machine-auditable classification from the following taxonomy:

| Exclusion Tag | Scope & Trigger | Concrete Rust Examples | Required Alternative Assurance |
| --- | --- | --- | --- |
| `external_runtime_dep` | Depends on external registry/Git runtime, networking, async, DB, or SDK crates | `tokio` task loops, HTTP/gRPC handlers, SQLx/Diesel clients, cloud SDK wrappers | End-to-end integration tests, contract tests, wire-protocol fixtures, CRAP `<= 10` |
| `dyn_trait` | Uses dynamic dispatch or type-erased trait objects across an open boundary | `Box<dyn Error>`, `Arc<dyn Repository>`, plugin trait objects | Trait-contract test suites across all concrete implementations, negative/error-path tests, CRAP `<= 10` |
| `opaque_std_stub` | Relies on opaque `std`/alloc/formatting/error internals lacking verified Aeneas models | `std::io::Error` kind mapping, complex `String::trim`/UTF-8/regex/formatting pipelines | Property-based & fuzz tests (edge/malformed inputs), exhaustive unit tests, CRAP `<= 10` |
| `os_io_boundary` | Performs filesystem, process, network, IPC, clock, or database I/O and locking | Atomic file staging, SQL transactions, file locks, subprocess supervision | Isolated DB/concurrency tests, I/O fault-injection tests (ENOSPC/EACCES/partial writes), crash-recovery tests, CRAP `<= 10` |
| `target_cfg_platform` | Uses OS/architecture-conditional compilation hooks | `#[cfg(windows)]` vs `#[cfg(target_os = "linux")]` permission, path, or signal hooks | Native per-OS CI matrix tests, platform-specific fault-injection tests, CRAP `<= 10` |
| `build_script_or_proc_macro` | Involves `build.rs`, native C/ASM compilation, FFI, or proc-macro code generation | `cc`/`bindgen` FFI wrappers, custom derive/attribute proc-macros | Compile-fail (`trybuild`) & expansion tests, sanitizer/Miri/FFI boundary tests, reproducible build checks, CRAP `<= 10` |

### Hard Fail-Closed Rules

1. **Honest non-formal status (NEVER fake Lean `PASS`)**:
   - Excluded code MUST be recorded honestly as **not formally verified by Lean 4**.
   - It MUST NEVER be counted toward `verified_theorems` or reported as Lean `PASS`.
   - It MUST NEVER be concealed via empty `pending_obligations`, silent `#[cfg(not(hax))]` hiding inside a formally verified crate, or synthetic `sorryAx` / `axiom` / `opaque` placeholders.
2. **Mandatory Alternative Assurance pairing**:
   - Every excluded boundary MUST be paired with concrete, automated **Alternative Assurance** appropriate to its failure modes:
     - **Integration tests** exercising real component boundaries (HTTP, CLI, storage, adapters).
     - **Isolated DB & concurrency tests** validating transactions, lock contention, and rollback/idempotency invariants.
     - **Native OS fault-injection tests** exercising permission failures, missing paths, interrupted processes, and platform-specific edge cases.
     - **Property-based / fuzz tests** for parsers, decoders, normalizers, and untrusted input boundaries.
     - **Complexity & coverage risk gate**: Every production function in the excluded shell remains under strict **CRAP `<= 10`** enforcement alongside test coverage and code review.
3. **Independent baseline re-approval (no self-approval)**:
   - Any change that narrows formal verification scope, moves code across the formal/excluded boundary, or modifies the baseline contract MUST undergo explicit independent baseline re-approval (updating the host-pinned `--baseline-contract` reviewed outside the candidate PR).
   - Candidate PRs running against `--baseline-contract` + `--require-baseline` MUST NEVER self-approve new exclusions, scope reductions, or waivers.

## 4. Recommended Adoption Pattern for Heavy-Dependency Rust Workspaces

Production Rust repositories with heavy Git/registry/platform dependencies can adopt GateProof cleanly **without modifying GateProof** by separating pure decision logic from I/O shells and binding the two with a **4-layer call-chain assurance model**.

```text
+-------------------------------------------------------------------+
| Production Shell (`bin` / `lib`, excluded from Lean 4)            |
|  - Async/HTTP/CLI/DB/OS adapters (external_runtime_dep,           |
|    os_io_boundary, target_cfg_platform, ...)                      |
|  - Governed by: code review, coverage, CRAP <= 10,                |
|    thin I/O adapter contract tests, static wiring checks          |
|                                                                   |
|     1. Parse/load external state -> plain kernel input structs    |
|     2. Call verified kernel directly                              |
|     3. Execute returned decision/action against I/O or OS         |
+-------------------------------+-----------------------------------+
                                | direct Rust crate dependency
                                v
+-------------------------------------------------------------------+
| Pure Decision Kernel Crate (`crates/<name>-kernels`)              |
|  - Zero external deps, zero I/O, #![forbid(unsafe_code)]          |
|  - Extracted & verified by GateProof (Lean 4 + nanoda_bin)        |
|  - Callsite anchors (`[[callsites]]` + `ArgRoleSpec`)             |
+-------------------------------------------------------------------+
```

### Layer 1: Zero-External-Dependency Pure Decision Kernel Crate (Direct Production Calls)

- Extract core allow/block, state-transition, threshold, and invariant logic into a dedicated workspace-internal crate (for example, `crates/<project>-kernels/`) with:
  - zero external registry/Git dependencies,
  - `#![forbid(unsafe_code)]`,
  - plain data-in / decision-out signatures (enums, structs, primitives, slices).
- Production `lib` and `bin` crates depend on this workspace crate directly and call its functions on every live decision path.
- **Zero parallel toy models**: Never maintain a hand-translated or duplicated "model crate" alongside separate production decision code; the exact Rust functions proved by GateProof MUST be the functions compiled into the production binary.

### Layer 2: Full Production Shell Governance (Code Review, Coverage, CRAP `<= 10`)

- Moving decision logic into a verified kernel crate does **not** relax standards on the surrounding shell.
- All original production shell files (routing, persistence, CLI, OS hooks, error mapping) remain inside:
  - mandatory peer code review,
  - automated test coverage tracking,
  - strict **CRAP `<= 10`** complexity/risk enforcement (keeping shell adapters small, linear, and thoroughly exercised so bugs cannot hide in untestable glue).

### Layer 3: Static Callsite & Wiring Verification

Ensure the verified kernel is genuinely wired into production call chains and cannot be silently bypassed or called with swapped arguments:

- **Inside the verified kernel closure**: Use GateProof #2 `[[callsites]]` anchors (`branch_path_signature` + `ArgRoleSpec`; see [docs/callsite-branch-signature.md](callsite-branch-signature.md)) to lock internal caller-to-callee call paths and argument roles against silent reordering, deletion, or branch drift.
- **Across the shell-to-kernel boundary**: Because the shell itself is explicitly excluded from Lean extraction, enforce static wiring checks in CI (such as AST/grep/architecture-audit rules verifying production entrypoints import and invoke the kernel functions, paired with distinct domain newtypes so shell callers cannot transpose same-typed arguments).

### Layer 4: End-to-End Mutant Wiring Verification & Thin I/O Adapter Contract Tests

Static imports alone do not prove that a production entrypoint honors a kernel's verdict at runtime. Close the loop with two runtime checks:

1. **Mutant wiring verification**: Periodically (or in release/architecture-change validation) inject targeted semantic mutants into verified kernel functions (for example, inverting an allow/block branch or relaxing a boundary check) and verify that each mutant fails **BOTH**:
   - the **Lean 4 theorems** (proving the formal contract actually constrains the mutated behavior), **AND**
   - the **production entrypoint integration tests** (proving the live shell invokes the kernel, passes real inputs, and enforces the returned decision rather than ignoring or short-circuiting it).
2. **Thin I/O adapter contract tests**: Write explicit contract tests for the thin shell boundary immediately before and after each kernel call:
   - **Input mapping**: External/OS/DB inputs (including malformed, missing, stale, and error states) map accurately and fail-closed into kernel input types.
   - **Output execution**: Every kernel verdict/action variant triggers the exact expected side effect (commit, reject, retry, abort, audit log) and never silently turns a kernel block into a runtime pass.

## 5. Quick Decision Checklist

Use this checklist during design review, onboarding, and baseline audits to decide whether a component belongs in a **Pure Lean 4 Kernel** or under **Explicit Exclusion + Alternative Assurance**:

| Question / Signal | Pure Lean 4 Kernel (GateProof) | Explicit Exclusion + Alternative Assurance |
| --- | --- | --- |
| **Does this logic decide allow/block, safety, policy, ratchet, scheduling, or state-transition invariants?** | **Yes** — prime candidate; extract pure core if currently mixed with I/O. | **No** (pure transport, UI, formatting, logging, or plumbing) — keep excluded; enforce CRAP `<= 10` + tests. |
| **Can it run with zero external crates, zero I/O, `#![forbid(unsafe_code)]`, and no `dyn Trait`?** | **Yes** — place in pure workspace kernel crate and verify under `strict`/`critical` mode. | **No** — separate pure decision logic from the I/O/runtime shell; exclude only the shell with the matching taxonomy tag. |
| **Does it directly invoke async/HTTP/TLS/DB SDKs or external Git/registry crates?** | **No** — external deps are outside GateProof's offline G3 boundary. | **Yes** — tag `external_runtime_dep`; verify with integration/contract tests + CRAP `<= 10`. |
| **Does it require `Box<dyn Error>`, `dyn Trait`, or open-world plugin dispatch?** | **No** — replace with closed `enum` inside the kernel if it is core decision logic. | **Yes** — tag `dyn_trait`; verify with concrete impl contract suites + CRAP `<= 10`. |
| **Does it depend on opaque stdlib internals (`std::io::Error`, complex string/alloc helpers)?** | **No** — map to explicit domain types at the adapter boundary instead of adding Lean stubs. | **Yes** — tag `opaque_std_stub`; verify with property/fuzz & unit tests + CRAP `<= 10`. |
| **Does it perform filesystem, DB transaction, lock, network, or OS-conditional (`#[cfg(...)]`) operations?** | **No** — keep side effects in thin adapters calling a pure kernel. | **Yes** — tag `os_io_boundary` or `target_cfg_platform`; verify with isolated DB/concurrency & native OS fault-injection tests + CRAP `<= 10`. |
| **Does it rely on `build.rs` C/ASM, FFI, or proc-macros?** | **No** — never force through Aeneas or add opaque axioms. | **Yes** — tag `build_script_or_proc_macro`; verify with compile-fail, FFI/sanitizer, and reproducible build checks + CRAP `<= 10`. |
| **Can an excluded item ever be reported as Lean `PASS` or self-approved in a candidate PR?** | **Never.** | **Never** — record honestly as non-formal, require independent baseline re-approval for scope changes, and pair with 4-layer wiring & alternative assurance. |
