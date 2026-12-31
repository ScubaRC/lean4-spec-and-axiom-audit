# `lean4-spec-and-axiom-audit` (`v1.0.0`)

- **Author:** **Timothy Herbin** (*Scuba Research Collective* · ORCID: [`https://orcid.org/0009-0003-3707-1216`](https://orcid.org/0009-0003-3707-1216))
- **Technical & Research Contact:** [`research@scubaresearchcollective.com`](mailto:research@scubaresearchcollective.com) · **Commercial Audits:** [`information@scubaresearchcollective.com`](mailto:information@scubaresearchcollective.com) / [`https://scubaresearchcollective.com/services`](https://scubaresearchcollective.com/services)
- **Release & License Metadata:** `v1.0.0` · [`CITATION.cff`](CITATION.cff) · [MIT License](LICENSE)

> [!IMPORTANT]
> **Runtime Prerequisites & Toolchain Resolution (`Lean 4.34.1` + Sibling `leanchecker`):**
> - **Pinned Lean Toolchain (Required for Full `.olean` Audits & `selftest`):** **Lean `4.34.1`** (`leanprover/lean4:v4.34.1`, exact commit `5045d0056413266e57c625dcd7c365b10e377c52`) with a **sibling `leanchecker` executable in the exact same toolchain `bin/` directory**, plus Python `3.10+` (standard library only; zero third-party Python packages).
> - **Operator-First Toolchain Resolution Order:** `1.` `--lean-bin <path>` (strict fail-closed, zero fallback) $\to$ `2.` `LEAN_BIN` environment variable (strict fail-closed, zero fallback) $\to$ `3.` `lean` on `PATH` $\to$ `4.` `$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean` $\to$ `$HOME/.elan/bin/lean` (all filesystem probes wrapped in `OSError`-safe guards for unprivileged container/VM users).
> - **Bare-Machine Smoke & Environment Check (Works Without Lean Installed):**
>   - `python3 lean4_audit.py --smoke-no-lean`: Runs pure-Python self-checks (`.olean` v2 header/import parser, pre-initializer isolation-flag mutual exclusion, output-path collision guard, dummy `--lean-bin` stub rejection, `Path.cwd()` default output anchoring, and `verify_release_hygiene.py` exact manifest-bijection, positive email-allowlist, & zero-`.olean` hygiene gate) and exits `0` on a bare Python `3.10+` host with no Lean installed.
>   - `python3 lean4_audit.py check-env`: Probes `lean` and sibling `leanchecker` safely (`rc = 0` when ready; clean `rc = 1` `TOOLCHAIN_RESOLUTION_FAILURE` with actionable setup instructions and zero tracebacks when absent).
> - **Operational Note on Upstream `leanchecker`:** Upstream `leanchecker` requires an explicit `<ModuleName>` argument (e.g., `leanchecker --fresh MyModule`). **Do not invoke `leanchecker --help` or `leanchecker` with zero arguments**, as upstream `leanchecker` treats empty/`--help` invocations as an environment replay request and blocks rather than printing usage text.

**Machine-checked `.olean` kernel axiom cross-checker, compiler-trust and runtime-override detector, pre/post `.olean` closure SHA-256 verifier, and read-only pinned-statement AST regression CI gate for Lean 4.**

`lean4-spec-and-axiom-audit` inspects compiled Lean 4 `.olean` environments through Lean's checked kernel constant table (`(env.setExporting false).checked.get` / `Environment.constants`), cross-checking per-root `Lean.collectAxioms` fail-closed against an independent transitive `ConstantInfo` + `@[implemented_by]` DAG traversal, pre/post transitive `.olean` file-closure SHA-256 checks, optional sibling `leanchecker --fresh` replay, and read-only pinned-statement AST regression checks.

> [!CAUTION]
> **Default Refusal of Unattested Non-Stdlib `.olean` Imports & Honest Runner Attestation Boundary:**
> `Lean.importModules (... loadExts := true)` memory-maps `.olean` binaries and executes Lean `@[init]` module initializers (`Lean.enableInitializersExecution`). By default, **`lean4_audit.py`, `LeanEnvAuditor.lean`, and `action.yml` (`isolated-container-ack: "false"`, `allow-unisolated-trusted-local: "false"`) refuse to load any non-stdlib `.olean` file (`exit 1`, `UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED`) strictly BEFORE executing Lean initializers** unless an explicit isolation mode is supplied:
> - `--isolated-container-ack` (`LEAN4_AUDIT_ISOLATED_ACK=1` / `isolated-container-ack: "true"`): **Operator attestation only — this flag does NOT create or enforce an OS, container, or VM sandbox.** Pass it **only** after deleting all pre-supplied `.olean*` / `.ilean` / native artifacts (`find . -name '*.olean*' -delete`) and performing a clean cold build from `.lean` source inside an **actually network-disabled, secret-free isolated container or namespace** (e.g., `docker run --network=none`, GitHub Actions `container:` with `options: --network=none`, or Linux `unshare -rn`). **Never set `--isolated-container-ack` / `isolated-container-ack: "true"` on an ordinary network-enabled GitHub-hosted runner (such as bare `runs-on: ubuntu-latest`).**
> - `--allow-unisolated-trusted-local` (`allow-unisolated-trusted-local: "true"` with `isolated-container-ack: "false"`): Explicit opt-out for self-compiled trusted first-party `.lean` project code on a developer workstation **or on a standard network-enabled GitHub-hosted CI runner** (`runs-on: ubuntu-latest`). Recorded as `unisolated_trusted_local_opt_out` with a warning in the emitted JSON/Markdown report, and **rejected** whenever `--require-isolated-ack` (`require-isolated-ack: "true"`) is active. **Never load pre-supplied untrusted `.olean` binaries under any flag.**

---

## Why `lake build` + `leanchecker` Exiting `0` Alone Does Not Catch Specification or Trust Drift

A zero exit code from `lean` (`lake build`) and `leanchecker --fresh` checks kernel type-validity relative to *whatever axioms, runtime overrides, and theorem statements exist in the compiled environment*:

| Specific Failure Mode | `lean` (`lake build`) | `leanchecker --fresh` | `lean4-spec-and-axiom-audit` |
| :--- | :---: | :---: | :---: |
| Hidden `sorry` inside a private helper lemma (without `-DwarningAsError=true`) | `exit 0` | `exit 0` (`sorryAx` is a kernel axiom) | **`FAIL` (`exit 1`)** — `SORRY_AXIOM` |
| Undisclosed custom `axiom` declaration (`axiom bound : ...`) | `exit 0` (even with `-DwarningAsError=true`) | `exit 0` | **`FAIL` (`exit 1`)** — `CUSTOM_AXIOM` |
| `by native_decide` compiler-trust bypass (`Lean.ofReduceBool` / `Lean.trustCompiler` / `._native.native_decide.*`) | `exit 0` | `exit 0` | **`FAIL` (`exit 1`)** — `COMPILER_TRUST_BYPASS` |
| `unsafe`, `opaque`, `@[implemented_by]`, or `@[extern]` override in reachable cone | `exit 0` | `exit 0` | **`FAIL` (`exit 1`)** — `*_IN_CONE` |
| Root theorem statement weakened (`∀ n, P n` rewritten to `True → True` under the same declaration name) | `exit 0` | `exit 0` | **`FAIL` (`exit 1`)** — `SIGNATURE_MUTATION_OR_SPEC_GAMING` |
| Imported helper definition weakened in `SpecDefs.lean` while `Main.lean` source text remains byte-identical | `exit 0` | `exit 0` | **`FAIL` (`exit 1`)** — `SIGNATURE_MUTATION_OR_SPEC_GAMING` |

---

## Scoped Capabilities

- **Zero External Python Dependencies & Lean-Free Bare-Machine Smoke Mode:** Pure Python 3.10+ standard library CLI (`lean4_audit.py` + `verify_release_hygiene.py`) paired with a single Lean 4 metaprogram (`LeanEnvAuditor.lean`, importing only `Lean`). Includes `--smoke-no-lean` (pure-Python parser/guard/hygiene self-test requiring zero Lean binary) and `check-env` (actionable non-root toolchain diagnostic).
- **Default Pre-Initializer Isolation Gate:**
  Evaluates the transitive `.olean` closure in pure Python (and re-checks target module names and search paths inside `LeanEnvAuditor.lean`) *before* calling `Lean.enableInitializersExecution` or `Lean.importModules`, failing closed with `UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED` if any non-stdlib `.olean` is present without `--isolated-container-ack` or `--allow-unisolated-trusted-local` (with `--require-isolated-ack` blocking `--allow-unisolated-trusted-local`).
- **Fail-Closed `collectAxioms` vs. `ConstantInfo` DAG Cross-Check:**
  Computes both `Lean.collectAxioms` and an independent per-root transitive `ConstantInfo` + `@[implemented_by]` reachability walk. Fails closed (`exit 1`) on any unresolved/unchecked constant in the cone (`UNRESOLVED_CONSTANT_IN_CONE`) or any discrepancy between the two passes (`AXIOM_COLLECTION_DISCREPANCY`).
- **Transitive Non-Core Statement Dependency AST Hashing:**
  Traverses all transitive constants referenced in each target statement's type (and inside the types, values, constructors, and recursors of those constants) outside core Lean stdlib (`Init.*`, `Std.*`, `Lean.*`), hashing declaration module, kind (`thm` / `defn` / `opaque` / `axiom` / `induct` / `ctor` / `quot` / `rec`), universe parameters, type AST, and value/constructor AST.
- **Immutable `--verify-signatures` & Exact Manifest Schema Validation:**
  `--pin-signatures` and `--verify-signatures` are mutually exclusive (`exit 2`). `--verify-signatures` opens the baseline manifest strictly read-only and rejects (`INVALID_SIGNATURE_MANIFEST`, `exit 1`) empty expected-root sets, malformed schemas, tampered `content_sha256` digests, missing expected roots, unexpected extra audited roots (unless `--allow-extra-roots`), and module or Lean toolchain mismatches (unless `--allow-toolchain-override`).
- **Operator-First Toolchain Sibling Resolution, Pre-Publication Hygiene Gate, & Observed Start/End `.olean` Closure Hash Check:**
  Resolves `lean` strictly operator-first (`--lean-bin` $\to$ `LEAN_BIN` $\to$ `PATH` $\to$ `$HOME/.elan`) with `OSError`-safe probing, fails closed (`TOOLCHAIN_COMPILATION_OUTPUT_MISSING`, `rc = 1`, zero tracebacks) if `--lean-bin` points to a stub executable that produces no valid `.olean` output, defaults `--output-json` and `--output-md` to the caller's `Path.cwd()` rather than the tool install directory, verifies `lean` and `leanchecker` reside in the exact same toolchain `bin/` directory (no silent cross-toolchain fallback; fails closed with `LEANCHECKER_REQUIRED_FAILURE` if `--leanchecker` is requested and missing or non-zero), and enforces `verify_release_hygiene.py --manifest SHA256SUMS.txt` (exact file-set bijection + SHA-256 verification across all tracked files, `0` pre-supplied `.olean*`/`.ilean` binaries, positive organization-email allowlist enforcement, optional `--extra-denylist-file` support, and `0` host-path leaks). Parses `.olean` v2 compacted-region import headers in pure Python to SHA-256 hash the entire transitive `.olean` (+ `.olean.server` / `.olean.private`) closure *before* and *after* execution (`ARTIFACT_TOCTOU_MUTATION` on observed start-vs-end byte divergence).
- **Unsigned Deterministic Content Digests:**
  `certificate_content_sha256` (in `audit_certificate.json`) and `content_sha256` (in `pinned_signatures.json`) are **unsigned deterministic SHA-256 content digests** computed over canonical sorted JSON excluding volatile host paths and wall-clock timings—they are **not** cryptographic PKI signatures and **not** proofs of semantic specification completeness.

---

## Quick Start

### 0. Bare-Machine Pure-Python Smoke Check & Toolchain Readiness Probe

On any Python `3.10+` machine (even before installing Lean `4.34.1`):

```bash
# Pure-Python smoke test (succeeds with rc=0 even when no Lean toolchain is installed)
python3 lean4_audit.py --smoke-no-lean

# Diagnose active Lean 4.34.1 + sibling leanchecker installation (rc=0 when ready, actionable rc=1 if missing)
python3 lean4_audit.py check-env --require-lean-version 4.34.1
```

### 1. Run the 9-Fixture Single-Fault Lean 4 Regression Suite (`selftest`)

Inside a disposable, network-disabled, secret-free sandbox with Lean `4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`) and sibling `leanchecker` available, compiles and audits 9 isolated single-fault Lean 4 fixtures plus release-hygiene self-checks:

```bash
python3 lean4_audit.py selftest --output /tmp/selftest_report.json
```

### 2. Pin Theorem & Transitive Helper AST Signatures Inside an Isolated Cold-Build Container

After deleting pre-existing `.olean*` binaries (`find . -name '*.olean*' -delete`) and running a clean `lake build` from reviewed source inside an isolated, network-disabled, secret-free container:

```bash
python3 lean4_audit.py audit \
  --module MyProject.CryptoSpec,MyProject.MainTheorem \
  --root MyProject.MainTheorem.ind_cca2_security_bound \
  --require-lean-version 4.34.1 \
  --isolated-container-ack \
  --pin-signatures ci/pinned_signatures.json \
  --leanchecker \
  --constructive-budget \
  --output-json artifacts/audit_certificate.json \
  --output-md artifacts/audit_summary.md
```

*(For self-compiled trusted first-party builds on a developer workstation or a standard network-enabled GitHub-hosted CI runner where `--require-isolated-ack` is not set, use `--allow-unisolated-trusted-local` instead of `--isolated-container-ack`; never use `--allow-unisolated-trusted-local` on untrusted or third-party code.)*

### 3. Enforce Read-Only Axiom, Override, & Signature Regression Checks in Network-Disabled Isolated CI (`--network=none` / `unshare -rn`)

When executing the audit step inside an actually network-disabled container or namespace (`docker run --network=none` or `unshare -rn`):

```bash
python3 lean4_audit.py audit \
  --module MyProject.CryptoSpec,MyProject.MainTheorem \
  --root MyProject.MainTheorem.ind_cca2_security_bound \
  --require-lean-version 4.34.1 \
  --require-isolated-ack \
  --isolated-container-ack \
  --verify-signatures ci/pinned_signatures.json \
  --leanchecker \
  --constructive-budget \
  --output-json artifacts/audit_certificate.json \
  --output-md artifacts/audit_summary.md
```

---

## GitHub Action Usage (`action.yml`)

By default (`isolated-container-ack: "false"`, `allow-unisolated-trusted-local: "false"`), `action.yml` fails closed (`exit 1`, `UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED`) before loading any non-stdlib `.olean` file.

### A. Standard Network-Enabled GitHub-Hosted Runner Auditing Self-Compiled Trusted Project Code

Standard GitHub-hosted runners (`runs-on: ubuntu-latest` without a `--network=none` container) have outbound network access. When auditing self-compiled first-party `.lean` code in your own repository on a standard hosted runner, purge any pre-supplied `.olean*` files, build from source, and set **`allow-unisolated-trusted-local: "true"`** with **`isolated-container-ack: "false"`** (never set `isolated-container-ack: "true"` on a network-enabled runner):

```yaml
name: Lean 4 Kernel Axiom & Spec Regression Gate

on:
  pull_request:
  push:
    branches: [main]

jobs:
  lean4-kernel-audit:
    runs-on: ubuntu-latest
    permissions:
      contents: read
    steps:
      - uses: actions/checkout@v4

      - uses: leanprover/lean-action@v1
        with:
          test: false

      - name: Delete Any Pre-Supplied .olean Binaries & Cold Build From Source
        run: |
          find . -name '*.olean*' -delete
          lake build

      - name: Kernel Axiom, Override, & Pinned-Signature Audit (Trusted Self-Compiled Repo on Hosted Runner)
        uses: ./lean4-spec-and-axiom-audit
        with:
          modules: "MyProject.Spec,MyProject.Proofs"
          roots: "MyProject.Proofs.main_theorem"
          verify-signatures: "ci/pinned_signatures.json"
          allow-unisolated-trusted-local: "true"
          isolated-container-ack: "false"
          constructive-budget: "true"
          leanchecker: "true"
          output-json: "audit_certificate.json"
          output-md: "audit_summary.md"

      - name: Upload Deterministic Audit Certificate
        if: always()
        uses: actions/upload-artifact@v4
        with:
          name: lean4-audit-certificate
          path: |
            audit_certificate.json
            audit_summary.md
```

### B. Truly Network-Disabled Container / `unshare -rn` Isolation (Untrusted Intake)

Set `isolated-container-ack: "true"` (and `require-isolated-ack: "true"`) **only** when the cold build and audit execute inside an actually network-disabled, secret-free container or namespace (for example, `container:` with `options: --network=none` over a pre-baked Lean `4.34.1` image, `docker run --network=none`, or `unshare -rn`).

---

## Scope & Explicit Non-Claims

`lean4-spec-and-axiom-audit` is a scoped static/kernel regression gate for compiled Lean 4 `.olean` environments. Specifically:
1. **Operator Attestation Is Not an OS Sandbox:** `--isolated-container-ack` (`isolated-container-ack: "true"`) records an operator attestation and does **not** enforce OS, container, or network sandboxing. Because `Lean.importModules (... loadExts := true)` executes module initializers, pre-supplied untrusted `.olean` binaries must never be loaded; isolation must be enforced externally by deleting `.olean*` files and cold-building from source inside a disposable, network-disabled, secret-free container or VM.
2. **Pre/Post `.olean` SHA-256 Bounds Observed Start/End Bytes Only:** Pre-execution and post-execution transitive `.olean` SHA-256 hashing detects persistent on-disk changes between pre-hash and post-hash (`ARTIFACT_TOCTOU_MUTATION`), but does **not** prove absence of transient mid-run file replacement and restoration or alternate execution paths.
3. **Unsigned Content Digest & Non-Completeness:** `certificate_content_sha256` and `content_sha256` are unsigned deterministic SHA-256 content digests for reproducibility checking—not cryptographic PKI signatures, not warranties of system security, and not proofs that an initial unpinned Lean formalization faithfully or completely captures prose specifications in a manuscript, RFC, or hardware standard.

---

## AI-Assistance & Human Accountability Declaration

*Gemini 4 Carbon and additional commercial large language models assisted with code development, analysis, review, and manuscript drafting under the direction of the human researcher. No artificial intelligence system is listed as an author. Timothy Herbin directed the audit design, verified all theorem-implication bridges and scope boundaries, and bears sole responsibility for validation, conclusions, and the final engineering note.*

---

## Authorship, Citation, & Commercial Specification Audits

- **Author:** **Timothy Herbin** — *Scuba Research Collective* (ORCID: [`https://orcid.org/0009-0003-3707-1216`](https://orcid.org/0009-0003-3707-1216)) · [`CITATION.cff`](CITATION.cff) · [MIT License](./LICENSE)
- **Technical & Research Contact:** [`research@scubaresearchcollective.com`](mailto:research@scubaresearchcollective.com)
- **Commercial Audits & Services:** [`information@scubaresearchcollective.com`](mailto:information@scubaresearchcollective.com) · **[https://scubaresearchcollective.com/services](https://scubaresearchcollective.com/services)**

For engineering organizations seeking scoped fixed-price engagements covering:
- **Lean 4 Specification-to-Document Correspondence & Kernel Hygiene Reviews** (line-by-line review of formal definitions, model hypotheses, transitive axiom/override footprints, and CI regression pinning),
- **Post-Quantum Cryptography (PQC) Concrete Reduction & Tail-Bound Accounting** (auditing concrete `(epsilon, t, q_H, q_D)` ROM/QROM reduction terms and parameter-validation scripts), or
- **Precision Hardware Systematics & Offline Telemetry Provenance FMEA** (sensor-pedestal/residual decomposition and hash-locked telemetry verification pipelines),

inquiries may be directed to [`information@scubaresearchcollective.com`](mailto:information@scubaresearchcollective.com) or **[https://scubaresearchcollective.com/services](https://scubaresearchcollective.com/services)**.
