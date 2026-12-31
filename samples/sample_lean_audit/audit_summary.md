# Lean 4 Kernel Specification & Axiom Audit — `PASS`

> **Isolation Notice:** Lean.importModules(loadExts := true) memory-maps .olean files and executes @[init] initializers. Non-stdlib .olean imports are refused by default before initializer execution unless --isolated-container-ack (operator attestation only; NOT an enforced OS/container sandbox) or --allow-unisolated-trusted-local is passed. Never load pre-supplied untrusted .olean binaries: delete all .olean* files and cold-build from source inside an actual disposable, network-disabled, secret-free container or VM.
> **Scope & Digest Notice:** Pre/post transitive .olean SHA-256 checks bound observed on-disk start and end bytes only; they do not prove absence of transient mid-run file replacement and restoration or alternate execution paths. Unsigned deterministic SHA-256 content digest over canonical sorted JSON audit fields (excludes volatile host filesystem paths and wall-clock timings); not a cryptographic PKI signature and not a proof of semantic specification completeness.

- **Verdict:** `PASS` (exit code `0`)
- **Isolation Mode:** `operator_attested_isolated_container` (Operator attestation only; CLI does not enforce OS sandboxing.)
- **Toolchain:** `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`
- **Audited Modules (1):** `SampleProtocolSpec`
- **Transitive `.olean` Closure:** `650` modules (`1948` files hashed pre/post; TOCTOU verified: `True`)
- **Owned Declarations / Theorems:** `2` declarations (`1` theorems)
- **Audit Roots / Reachable Kernel Cone:** `2` roots -> `68` reachable kernel declarations
- **Reachable Axioms:** _none (purely constructive)_
- **Unsigned Deterministic Content Digest (`certificate_content_sha256`):** `a4ed5c5fc98a518b8b52d02e7ff3371cf7dca6b7bdd7d2efa82b5f8b29e48939`

## Trust & Soundness Gate Matrix

| Check | Status | Count / Detail |
| :--- | :---: | :--- |
| Module, Root, & Constant Resolution | `PASS` | missing modules: `0`, missing roots: `0`, unresolved in cone: `0` |
| `Lean.collectAxioms` vs. Constant-DAG Cross-Check | `PASS` | discrepancies: `0` |
| Pre/Post `.olean` Closure TOCTOU Check | `PASS` | closure SHA-256: `923a9e18f663ee89` |
| Incomplete Proofs (`sorryAx`) | `PASS` | `0` roots reaching `sorryAx` |
| Custom / Non-Standard Axioms | `PASS` | `0` (within allowed set) |
| Compiler-Trust Bypass (`native_decide`) | `PASS` | `0` (`Lean.ofReduceBool` / `Lean.trustCompiler` absent) |
| `unsafe` / `opaque` / `@[implemented_by]` / `@[extern]` | `PASS` | unsafe=`0`, opaque=`0`, implemented_by=`0`, extern=`0` |
| Signature Lock (`--verify-signatures`) | `PASS` | pinned=`1`, mismatches=`0` |
| External Kernel Replay (`leanchecker --fresh`) | `PASS` | checked=`1`, failed=`0` |

## Constructive Mathematics Budget

| Constructive Dependency | Count | Cap | Status |
| :--- | :---: | :---: | :---: |
| `Classical.choice` roots | `0` | `0` | `PASS` |
| `Ultrafilter` declarations | `0` | `0` | `PASS` |
| `AlgebraicClosure` declarations | `0` | `0` | `PASS` |
| `zorn` declarations | `0` | `0` | `PASS` |
