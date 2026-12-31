#!/usr/bin/env python3
"""
lean4-spec-and-axiom-audit (`lean4_audit.py`)
=============================================
Zero-dependency Python 3.10+ CLI and CI gate for Lean 4 `.olean` kernel axiom
inventory (`Lean.collectAxioms` cross-checked against an independent transitive
`ConstantInfo` DAG walk), compiler-trust (`native_decide`), FFI/override
(`unsafe`, `opaque`, `@[implemented_by]`, `@[extern]`), constructive-budget,
pre/post transitive `.olean` artifact closure TOCTOU verification, and
read-only pinned-statement AST regression auditing.

ISOLATION WARNING:
`Lean.importModules (... loadExts := true)` memory-maps `.olean` binaries and
executes Lean `@[init]` initializers. Never run on untrusted third-party
`.olean` artifacts outside an isolated, network-disabled, secret-free container
after deleting pre-supplied `.olean` files and performing a clean cold build
from `.lean` source.

Copyright (c) 2026 Scuba Research Collective (https://scubaresearchcollective.com)
Released under the MIT License.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

TOOL_VERSION = "1.0.0"
CERT_SCHEMA_VERSION = "1.1.0"
MANIFEST_SCHEMA_VERSION = "1.1.0"
SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_OUTPUT_JSON_NAME = "audit_certificate.json"
DEFAULT_OUTPUT_MD_NAME = "audit_summary.md"
DEFAULT_ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
DEFAULT_TRUSTED_RUNTIME_PREFIXES = ["Init", "Std", "Lean"]
RECOMMENDED_LEAN_SEMVER = "4.34.1"
RECOMMENDED_LEAN_COMMIT = "5045d0056413266e57c625dcd7c365b10e377c52"
ELAN_TOOLCHAIN_DIR_4341 = "leanprover--lean4---v4.34.1"

DIGEST_NOTICE = (
    "Unsigned deterministic SHA-256 content digest over canonical sorted JSON audit fields "
    "(excludes volatile host filesystem paths and wall-clock timings); not a cryptographic PKI "
    "signature and not a proof of semantic specification completeness."
)
ISOLATION_SECURITY_NOTICE = (
    "Lean.importModules(loadExts := true) memory-maps .olean files and executes @[init] initializers. "
    "Non-stdlib .olean imports are refused by default before initializer execution unless "
    "--isolated-container-ack (operator attestation only; NOT an enforced OS/container sandbox) or "
    "--allow-unisolated-trusted-local is passed. Never load pre-supplied untrusted .olean binaries: "
    "delete all .olean* files and cold-build from source inside an actual disposable, network-disabled, "
    "secret-free container or VM."
)
TOCTOU_SCOPE_NOTICE = (
    "Pre/post transitive .olean SHA-256 checks bound observed on-disk start and end bytes only; "
    "they do not prove absence of transient mid-run file replacement and restoration or alternate "
    "execution paths."
)
FORBIDDEN_OUTPUT_SUFFIXES = (
    ".lean",
    ".olean",
    ".server",
    ".private",
    ".ilean",
    ".ir",
    ".c",
    ".py",
)


class AuditToolError(Exception):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code
        self.message = message



def _safe_is_file(p: Path) -> bool:
    try:
        return p.is_file()
    except OSError:
        return False


def _safe_is_dir(p: Path) -> bool:
    try:
        return p.is_dir()
    except OSError:
        return False


def _safe_is_executable_file(p: Path) -> bool:
    try:
        return p.is_file() and os.access(p, os.X_OK)
    except OSError:
        return False


def _usable_home_dir() -> str:
    raw_home = os.environ.get("HOME", "").strip()
    if raw_home:
        try:
            if os.path.isdir(raw_home) and os.access(raw_home, os.R_OK | os.X_OK):
                return raw_home
        except OSError:
            pass
    return tempfile.gettempdir()


def sanitize_reported_path(raw_path: str | Path) -> str:
    s = str(raw_path).strip()
    if not s:
        return ""
    try:
        rp = Path(s).resolve()
        cwd = Path.cwd().resolve()
        try:
            rel = rp.relative_to(cwd).as_posix()
            return rel if rel else "."
        except ValueError:
            return rp.name
    except OSError:
        return Path(s).name


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_str(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(65536):
            h.update(chunk)
    return h.hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def query_lean_sysroot(lean_bin: Path) -> Path:
    try:
        res = subprocess.run(
            [str(lean_bin), "--print-prefix"],
            capture_output=True,
            text=True,
            env={
                "PATH": f"{lean_bin.parent}{os.pathsep}/usr/bin{os.pathsep}/bin",
                "HOME": _usable_home_dir(),
                "LANG": os.environ.get("LANG", "C.UTF-8"),
            },
        )
    except OSError as exc:
        raise AuditToolError(
            "TOOLCHAIN_RESOLUTION_FAILURE",
            f"Failed to execute `{lean_bin.name} --print-prefix`: {exc.strerror or exc.__class__.__name__}",
        ) from exc
    if res.returncode != 0 or not res.stdout.strip():
        raise AuditToolError(
            "TOOLCHAIN_RESOLUTION_FAILURE",
            f"Failed to query `--print-prefix` from `{lean_bin.name}`: {(res.stderr or res.stdout).strip()}",
        )
    try:
        return Path(res.stdout.strip()).resolve()
    except OSError as exc:
        raise AuditToolError(
            "TOOLCHAIN_RESOLUTION_FAILURE",
            f"Unable to resolve Lean sysroot reported by `{lean_bin.name}`: {exc.strerror or exc.__class__.__name__}",
        ) from exc


def query_lean_version(lean_bin: Path) -> str:
    try:
        res = subprocess.run(
            [str(lean_bin), "--version"],
            capture_output=True,
            text=True,
            env={
                "PATH": f"{lean_bin.parent}{os.pathsep}/usr/bin{os.pathsep}/bin",
                "HOME": _usable_home_dir(),
                "LANG": os.environ.get("LANG", "C.UTF-8"),
            },
        )
    except OSError as exc:
        raise AuditToolError(
            "TOOLCHAIN_RESOLUTION_FAILURE",
            f"Failed to execute `{lean_bin.name} --version`: {exc.strerror or exc.__class__.__name__}",
        ) from exc
    if res.returncode != 0 or not res.stdout.strip():
        raise AuditToolError(
            "TOOLCHAIN_RESOLUTION_FAILURE",
            f"Failed to query `--version` from `{lean_bin.name}`: {(res.stderr or res.stdout).strip()}",
        )
    return res.stdout.strip().splitlines()[0]


def _validate_candidate_lean_path(cand: Path) -> tuple[Path, Path, str]:
    if not _safe_is_executable_file(cand):
        raise AuditToolError(
            "TOOLCHAIN_RESOLUTION_FAILURE",
            f"Candidate Lean binary `{cand.name or str(cand)}` does not exist, is unreadable, or is not executable.",
        )
    try:
        resolved = cand.resolve()
    except OSError as exc:
        raise AuditToolError(
            "TOOLCHAIN_RESOLUTION_FAILURE",
            f"Unable to resolve Lean binary path `{cand.name}`: {exc.strerror or exc.__class__.__name__}",
        ) from exc
    sysroot = query_lean_sysroot(resolved)
    sysroot_lean = sysroot / "bin" / "lean"
    try:
        if ".elan" in resolved.parts and resolved.parent.name == "bin" and _safe_is_executable_file(sysroot_lean):
            resolved = sysroot_lean.resolve()
    except OSError:
        pass
    return resolved, sysroot, query_lean_version(resolved)


def resolve_pinned_lean_bin(explicit: str | None = None) -> tuple[Path, Path, str, bool, str]:
    # 1. Explicit --lean-bin CLI argument: strict fail-closed, NEVER fall back
    if explicit is not None:
        raw_exp = explicit.strip()
        if not raw_exp:
            raise AuditToolError(
                "TOOLCHAIN_RESOLUTION_FAILURE",
                "Explicit --lean-bin cannot be empty.",
            )
        p = Path(raw_exp)
        if not _safe_is_executable_file(p):
            raise AuditToolError(
                "TOOLCHAIN_RESOLUTION_FAILURE",
                f"Explicit --lean-bin `{sanitize_reported_path(raw_exp) or raw_exp}` does not exist, is unreadable, or is not executable.",
            )
        resolved, sysroot, ver = _validate_candidate_lean_path(p)
        return resolved, sysroot, ver, True, "--lean-bin"

    # 2. Explicit LEAN_BIN environment variable: strict fail-closed, NEVER fall back
    env_lean_raw = os.environ.get("LEAN_BIN")
    if env_lean_raw is not None and env_lean_raw.strip() != "":
        raw_env = env_lean_raw.strip()
        p = Path(raw_env)
        if not _safe_is_executable_file(p):
            raise AuditToolError(
                "TOOLCHAIN_RESOLUTION_FAILURE",
                f"Explicit LEAN_BIN `{sanitize_reported_path(raw_env) or raw_env}` does not exist, is unreadable, or is not executable.",
            )
        resolved, sysroot, ver = _validate_candidate_lean_path(p)
        return resolved, sysroot, ver, True, "LEAN_BIN"

    # 3. Operator PATH (`shutil.which("lean")`)
    try:
        which_lean = shutil.which("lean")
    except OSError:
        which_lean = None
    if which_lean:
        try:
            resolved, sysroot, ver = _validate_candidate_lean_path(Path(which_lean))
            return resolved, sysroot, ver, False, "PATH"
        except (AuditToolError, OSError):
            pass

    # 4. Documented user-home elan fallback (only when HOME is set; OSError-safe)
    if os.environ.get("HOME", "").strip():
        try:
            home_dir: Path | None = Path.home()
        except (RuntimeError, OSError):
            home_dir = None
        if home_dir is not None:
            home_candidates = (
                home_dir / ".elan" / "toolchains" / ELAN_TOOLCHAIN_DIR_4341 / "bin" / "lean",
                home_dir / ".elan" / "bin" / "lean",
            )
            for cand in home_candidates:
                try:
                    if not _safe_is_executable_file(cand):
                        continue
                    resolved, sysroot, ver = _validate_candidate_lean_path(cand)
                    return resolved, sysroot, ver, False, "HOME_ELAN"
                except (AuditToolError, OSError):
                    continue

    raise AuditToolError(
        "TOOLCHAIN_RESOLUTION_FAILURE",
        (
            "Unable to locate an executable `lean` binary via `--lean-bin`, `LEAN_BIN`, `PATH`, or `$HOME/.elan`. "
            f"Install Lean {RECOMMENDED_LEAN_SEMVER} (commit {RECOMMENDED_LEAN_COMMIT}) with sibling `leanchecker`, "
            "pass `--lean-bin /path/to/lean` (or set `LEAN_BIN`), or run `python3 lean4_audit.py --smoke-no-lean` "
            "for a Lean-free pure-Python smoke check."
        ),
    )


def resolve_pinned_leanchecker_bin(
    lean_bin: Path,
    explicit: str | None,
    *,
    lean_was_explicit: bool,
    version_was_pinned: bool,
) -> Path:
    try:
        lean_parent = lean_bin.resolve().parent
    except OSError as exc:
        raise AuditToolError(
            "LEANCHECKER_REQUIRED_FAILURE",
            f"Unable to resolve active `lean` toolchain directory: {exc.strerror or exc.__class__.__name__}",
        ) from exc
    expected_sibling = lean_parent / "leanchecker"
    env_lc = os.environ.get("LEANCHECKER_BIN")
    chosen_raw: str | None = (
        explicit
        if explicit is not None
        else (env_lc.strip() if env_lc and env_lc.strip() else None)
    )
    if chosen_raw is not None:
        raw_lc = chosen_raw.strip()
        if not raw_lc:
            raise AuditToolError("LEANCHECKER_REQUIRED_FAILURE", "Explicit --leanchecker-bin cannot be empty.")
        p = Path(raw_lc)
        if not _safe_is_executable_file(p):
            raise AuditToolError(
                "LEANCHECKER_REQUIRED_FAILURE",
                f"Requested `leanchecker` binary `{sanitize_reported_path(raw_lc) or p.name}` does not exist, is unreadable, or is not executable.",
            )
        try:
            resolved = p.resolve()
        except OSError as exc:
            raise AuditToolError(
                "LEANCHECKER_REQUIRED_FAILURE",
                f"Unable to resolve `leanchecker` binary: {exc.strerror or exc.__class__.__name__}",
            ) from exc
        if resolved.parent != lean_parent:
            if not (lean_was_explicit and explicit is not None and version_was_pinned):
                raise AuditToolError(
                    "LEANCHECKER_REQUIRED_FAILURE",
                    "`leanchecker` directory does not match active `lean` toolchain `bin/` directory (cross-toolchain fallback forbidden).",
                )
        return resolved

    if _safe_is_executable_file(expected_sibling):
        try:
            return expected_sibling.resolve()
        except OSError:
            pass

    raise AuditToolError(
        "LEANCHECKER_REQUIRED_FAILURE",
        "`--leanchecker` requested, but sibling `leanchecker` executable is missing or not executable in the active `lean` toolchain `bin/` directory.",
    )


def check_required_lean_version(lean_ver: str, required: str) -> None:
    req = required.strip()
    if not req:
        return
    m_ver = re.search(r"version\s+([0-9A-Za-z._-]+)", lean_ver)
    actual_semver = m_ver.group(1) if m_ver else ""
    m_sha = re.search(r"commit\s+([0-9a-f]{7,40})", lean_ver)
    actual_sha = m_sha.group(1) if m_sha else ""
    if req not in (lean_ver, actual_semver, actual_sha):
        raise AuditToolError(
            "TOOLCHAIN_VERSION_MISMATCH",
            f"Active Lean toolchain `{lean_ver}` does not match `--require-lean-version {req}`.",
        )


def parse_olean_header_and_imports(path: Path) -> tuple[str, str, list[str], bytes]:
    try:
        raw = path.read_bytes()
    except OSError as exc:
        raise AuditToolError(
            "INVALID_OLEAN_ARTIFACT",
            f"Unable to read `.olean` artifact `{path.name}`: {exc.strerror or exc.__class__.__name__}",
        ) from exc
    if len(raw) < 96 or raw[:5] != b"olean" or raw[5] != 2:
        raise AuditToolError(
            "INVALID_OLEAN_ARTIFACT",
            f"File `{path}` does not have a valid Lean 4 `.olean` v2 header.",
        )
    olean_ver = raw[7:40].split(b"\x00", 1)[0].decode("ascii", errors="replace")
    olean_sha = raw[40:80].split(b"\x00", 1)[0].decode("ascii", errors="replace")
    base_addr = struct.unpack_from("<Q", raw, 80)[0]
    root_ptr = struct.unpack_from("<Q", raw, 88)[0]

    def ptr_to_off(ptr: int) -> int:
        off = ptr - base_addr
        if off < 88 or off >= len(raw):
            raise AuditToolError(
                "INVALID_OLEAN_ARTIFACT",
                f"Corrupt compacted-region pointer {hex(ptr)} in `{path}`.",
            )
        return off

    def read_lean_str(ptr: int) -> str:
        off = ptr_to_off(ptr)
        if off + 32 > len(raw):
            raise AuditToolError("INVALID_OLEAN_ARTIFACT", f"Truncated string header in `{path}`.")
        byte_sz = struct.unpack_from("<Q", raw, off + 8)[0]
        end = off + 32 + max(0, byte_sz - 1)
        if end > len(raw):
            raise AuditToolError("INVALID_OLEAN_ARTIFACT", f"Truncated string payload in `{path}`.")
        return raw[off + 32 : end].decode("utf-8", errors="strict")

    def read_lean_name(ptr: int) -> str:
        segs: list[str] = []
        cur = ptr
        steps = 0
        while (cur & 1) == 0:
            steps += 1
            if steps > 512:
                raise AuditToolError("INVALID_OLEAN_ARTIFACT", f"Cyclic Name chain in `{path}`.")
            off = ptr_to_off(cur)
            if off + 24 > len(raw):
                raise AuditToolError("INVALID_OLEAN_ARTIFACT", f"Truncated Name node in `{path}`.")
            tag = raw[off + 7]
            prefix_ptr = struct.unpack_from("<Q", raw, off + 8)[0]
            field_val = struct.unpack_from("<Q", raw, off + 16)[0]
            if tag == 1:
                segs.append(read_lean_str(field_val))
            elif tag == 2:
                if (field_val & 1) == 1:
                    segs.append(str(field_val >> 1))
                else:
                    raise AuditToolError("INVALID_OLEAN_ARTIFACT", f"Unsupported bignum Name segment in `{path}`.")
            else:
                raise AuditToolError("INVALID_OLEAN_ARTIFACT", f"Invalid Name constructor tag {tag} in `{path}`.")
            cur = prefix_ptr
        segs.reverse()
        return ".".join(segs)

    root_off = ptr_to_off(root_ptr)
    if root_off + 16 > len(raw):
        raise AuditToolError("INVALID_OLEAN_ARTIFACT", f"Truncated ModuleData root in `{path}`.")
    imports_arr_ptr = struct.unpack_from("<Q", raw, root_off + 8)[0]
    arr_off = ptr_to_off(imports_arr_ptr)
    if arr_off + 24 > len(raw):
        raise AuditToolError("INVALID_OLEAN_ARTIFACT", f"Truncated imports Array header in `{path}`.")
    arr_sz = struct.unpack_from("<Q", raw, arr_off + 8)[0]
    if arr_off + 24 + 8 * arr_sz > len(raw):
        raise AuditToolError("INVALID_OLEAN_ARTIFACT", f"Truncated imports Array elements in `{path}`.")

    imports: list[str] = []
    for idx in range(arr_sz):
        imp_ptr = struct.unpack_from("<Q", raw, arr_off + 24 + 8 * idx)[0]
        imp_off = ptr_to_off(imp_ptr)
        if imp_off + 16 > len(raw):
            raise AuditToolError("INVALID_OLEAN_ARTIFACT", f"Truncated Import struct in `{path}`.")
        mod_name_ptr = struct.unpack_from("<Q", raw, imp_off + 8)[0]
        mod_name = read_lean_name(mod_name_ptr)
        if mod_name and mod_name not in imports:
            imports.append(mod_name)

    return olean_ver, olean_sha, imports, raw


def resolve_and_hash_olean_closure(
    *,
    root_modules: list[str],
    search_paths: list[str],
    sysroot: Path,
    lean_ver: str,
) -> dict[str, Any]:
    try:
        stdlib_dir = (sysroot / "lib" / "lean").resolve()
    except OSError as exc:
        raise AuditToolError(
            "TOOLCHAIN_RESOLUTION_FAILURE",
            f"Unable to access Lean stdlib directory under sysroot: {exc.strerror or exc.__class__.__name__}",
        ) from exc
    effective_dirs: list[Path] = []
    for p in search_paths:
        try:
            rp = Path(p).resolve()
            if rp not in effective_dirs:
                effective_dirs.append(rp)
        except OSError:
            continue
    if stdlib_dir not in effective_dirs:
        effective_dirs.append(stdlib_dir)

    m_ver = re.search(r"version\s+([0-9A-Za-z._-]+)", lean_ver)
    expected_semver = m_ver.group(1) if m_ver else ""
    m_sha = re.search(r"commit\s+([0-9a-f]{40})", lean_ver)
    expected_sha = m_sha.group(1) if m_sha else ""

    visited_modules: dict[str, dict[str, Any]] = {}
    file_records: dict[str, dict[str, Any]] = {}
    queue: list[tuple[str, bool]] = [(m, True) for m in root_modules]

    while queue:
        mod, is_target_root = queue.pop(0)
        if mod in visited_modules:
            continue

        rel_olean = Path(*mod.split(".")).with_suffix(".olean")
        found_path: Path | None = None
        found_root: Path | None = None
        for sp_dir in effective_dirs:
            cand = sp_dir / rel_olean
            if _safe_is_file(cand):
                try:
                    found_path = cand.resolve()
                    found_root = sp_dir
                    break
                except OSError:
                    continue

        if found_path is None or found_root is None:
            if is_target_root:
                raise AuditToolError(
                    "MISSING_MODULE",
                    f"Target module `{mod}` (`.olean`) not found on search paths.",
                )
            raise AuditToolError(
                "MISSING_IMPORTED_OLEAN_IN_CLOSURE",
                f"Transitively imported module `{mod}` (`.olean`) missing from search paths.",
            )

        olean_ver, olean_sha, imports, raw_bytes = parse_olean_header_and_imports(found_path)
        if expected_semver and olean_ver != expected_semver:
            raise AuditToolError(
                "OLEAN_TOOLCHAIN_MISMATCH",
                f"Artifact `{mod}` compiled with Lean `{olean_ver}`, active binary is `{expected_semver}`.",
            )
        if expected_sha and re.fullmatch(r"[0-9a-f]{40}", olean_sha) and olean_sha != expected_sha:
            raise AuditToolError(
                "OLEAN_TOOLCHAIN_MISMATCH",
                f"Artifact `{mod}` compiled at commit `{olean_sha}`, active binary is `{expected_sha}`.",
            )

        is_stdlib = (found_root == stdlib_dir)
        main_digest = sha256_bytes(raw_bytes)
        parts: dict[str, dict[str, Any]] = {
            "olean": {
                "bytes": len(raw_bytes),
                "sha256": main_digest,
            }
        }
        file_records[str(found_path)] = {
            "module": mod,
            "part": "olean",
            "is_stdlib": is_stdlib,
            "bytes": len(raw_bytes),
            "sha256": main_digest,
        }

        for part_ext, part_key in ((".olean.server", "olean_server"), (".olean.private", "olean_private")):
            comp = found_path.parent / (found_path.stem + part_ext)
            if _safe_is_file(comp):
                try:
                    comp_resolved = comp.resolve()
                    c_bytes = comp_resolved.stat().st_size
                    c_sha = sha256_file(comp_resolved)
                except OSError as exc:
                    raise AuditToolError(
                        "INVALID_OLEAN_ARTIFACT",
                        f"Unable to read companion artifact `{comp.name}`: {exc.strerror or exc.__class__.__name__}",
                    ) from exc
                parts[part_key] = {"bytes": c_bytes, "sha256": c_sha}
                file_records[str(comp_resolved)] = {
                    "module": mod,
                    "part": part_key,
                    "is_stdlib": is_stdlib,
                    "bytes": c_bytes,
                    "sha256": c_sha,
                }

        visited_modules[mod] = {
            "is_stdlib": is_stdlib,
            "olean_version": olean_ver,
            "olean_commit": olean_sha,
            "direct_imports": imports,
            "parts": parts,
            "resolved_path": str(found_path),
        }

        for imp in imports:
            if imp not in visited_modules:
                queue.append((imp, False))

    canonical_closure_entries = [
        {
            "module": mod,
            "is_stdlib": info["is_stdlib"],
            "parts": info["parts"],
        }
        for mod, info in sorted(visited_modules.items())
    ]
    closure_manifest_sha256 = sha256_bytes(canonical_json_bytes(canonical_closure_entries))
    non_stdlib_artifacts = {
        mod: info["parts"]
        for mod, info in sorted(visited_modules.items())
        if not info["is_stdlib"]
    }
    non_stdlib_paths = {
        mod: info["resolved_path"]
        for mod, info in sorted(visited_modules.items())
        if not info["is_stdlib"]
    }
    return {
        "modules": visited_modules,
        "files": file_records,
        "closure_manifest_sha256": closure_manifest_sha256,
        "non_stdlib_artifacts": non_stdlib_artifacts,
        "non_stdlib_paths": non_stdlib_paths,
    }


def verify_post_execution_closure(pre_files: dict[str, dict[str, Any]]) -> list[str]:
    mutations: list[str] = []
    for fpath_str, expected in sorted(pre_files.items()):
        p = Path(fpath_str)
        if not _safe_is_file(p):
            mutations.append(f"{expected['module']} ({expected['part']}): disappeared during audit")
            continue
        try:
            post_size = p.stat().st_size
            post_sha = sha256_file(p)
        except OSError as exc:
            mutations.append(
                f"{expected['module']} ({expected['part']}): unreadable post-execution ({exc.strerror or exc.__class__.__name__})"
            )
            continue
        if post_size != expected["bytes"] or post_sha != expected["sha256"]:
            mutations.append(
                f"{expected['module']} ({expected['part']}): pre_sha256={expected['sha256'][:16]}... "
                f"!= post_sha256={post_sha[:16]}..."
            )
    return mutations


def sanitize_output_paths(
    *,
    output_json_path: Path | None,
    output_md_path: Path | None,
    pin_signatures_path: Path | None,
    verify_signatures_path: Path | None,
    protected_paths: set[Path],
) -> None:
    try:
        verify_resolved = verify_signatures_path.resolve() if verify_signatures_path is not None else None
    except OSError:
        verify_resolved = verify_signatures_path
    seen_outputs: dict[Path, str] = {}
    for label, p in (
        ("--output-json", output_json_path),
        ("--output-md", output_md_path),
        ("--pin-signatures", pin_signatures_path),
    ):
        if p is None:
            continue
        if not str(p).strip():
            raise AuditToolError("UNSAFE_OUTPUT_PATH", f"{label} cannot be empty.")
        try:
            resolved = p.resolve()
            is_existing_dir = resolved.exists() and resolved.is_dir()
        except OSError as exc:
            raise AuditToolError(
                "UNSAFE_OUTPUT_PATH",
                f"{label} `{p.name or str(p)}` cannot be accessed: {exc.strerror or exc.__class__.__name__}",
            ) from exc
        if is_existing_dir:
            raise AuditToolError("UNSAFE_OUTPUT_PATH", f"{label} `{p}` points to a directory.")
        lower_name = resolved.name.lower()
        if any(lower_name.endswith(suf) for suf in FORBIDDEN_OUTPUT_SUFFIXES):
            raise AuditToolError(
                "UNSAFE_OUTPUT_PATH",
                f"{label} `{p}` uses a protected source/artifact suffix ({FORBIDDEN_OUTPUT_SUFFIXES}).",
            )
        if resolved in protected_paths:
            raise AuditToolError(
                "UNSAFE_OUTPUT_PATH",
                f"{label} `{p}` collides with a protected tool or `.olean` artifact file.",
            )
        if verify_resolved is not None and resolved == verify_resolved:
            raise AuditToolError(
                "UNSAFE_OUTPUT_PATH",
                f"{label} `{p}` must not overwrite read-only `--verify-signatures` input.",
            )
        if resolved in seen_outputs:
            raise AuditToolError(
                "UNSAFE_OUTPUT_PATH",
                f"{label} `{p}` collides with `{seen_outputs[resolved]}`.",
            )
        seen_outputs[resolved] = label


def parse_csv_or_repeated(values: list[str] | None) -> list[str]:
    if not values:
        return []
    out: list[str] = []
    for raw in values:
        for item in raw.split(","):
            s = item.strip()
            if s and s not in out:
                out.append(s)
    return out


def resolve_search_paths(cli_lean_path: str | None) -> list[str]:
    raw_parts: list[str] = []
    if cli_lean_path:
        raw_parts.extend(cli_lean_path.split(os.pathsep))
    elif os.environ.get("LEAN_PATH"):
        raw_parts.extend(os.environ["LEAN_PATH"].split(os.pathsep))
    else:
        try:
            cwd = Path.cwd()
            default_lake = cwd / ".lake" / "build" / "lib" / "lean"
            if _safe_is_dir(default_lake):
                raw_parts.append(str(default_lake))
                pkgs_dir = cwd / ".lake" / "packages"
                if _safe_is_dir(pkgs_dir):
                    for pkg_lib in sorted(pkgs_dir.glob("*/.lake/build/lib/lean")):
                        if _safe_is_dir(pkg_lib):
                            raw_parts.append(str(pkg_lib))
        except OSError:
            pass
    seen: list[str] = []
    for p in raw_parts:
        s = p.strip()
        if s:
            try:
                abs_s = str(Path(s).resolve())
            except OSError:
                continue
            if abs_s not in seen:
                seen.append(abs_s)
    return seen


def parse_constructive_limits(raw: str | None) -> dict[str, int]:
    if not raw:
        return {}
    valid_keys = {
        "classical_choice_roots",
        "ultrafilter",
        "algebraic_closure",
        "zorn",
    }
    limits: dict[str, int] = {}
    for entry in raw.split(","):
        entry = entry.strip()
        if not entry:
            continue
        if "=" not in entry:
            raise ValueError(
                f"Invalid --constructive-max token '{entry}'. Expected key=integer "
                f"(valid keys: {sorted(valid_keys)})."
            )
        k, v = entry.split("=", 1)
        k = k.strip()
        if k not in valid_keys:
            raise ValueError(
                f"Unknown --constructive-max key '{k}'. Valid keys: {sorted(valid_keys)}."
            )
        limits[k] = int(v.strip())
    return limits


def build_signature_record(sig: dict[str, Any]) -> dict[str, Any]:
    pp_display = sig["pp_display"]
    pp_canonical = sig["pp_canonical"]
    alpha_type = sig["alpha_invariant_type"]
    raw_spec_deps = sig.get("spec_deps", [])
    kind = sig["kind"]
    is_unsafe = bool(sig.get("is_unsafe", False))
    level_params = sig.get("level_params", [])

    normalized_spec_deps: list[dict[str, Any]] = []
    for d in raw_spec_deps:
        normalized_spec_deps.append(
            {
                "name": d["name"],
                "module": d["module"],
                "kind": d["kind"],
                "is_unsafe": bool(d.get("is_unsafe", False)),
                "implemented_by": d.get("implemented_by", ""),
                "is_extern": bool(d.get("is_extern", False)),
                "level_params": d.get("level_params", []),
                "type_ast_sha256": sha256_str(d.get("alpha_type", "")),
                "value_ast_sha256": sha256_str(d.get("alpha_value", "")),
            }
        )

    pp_display_sha256 = sha256_str(pp_display)
    pp_canonical_sha256 = sha256_str(pp_canonical)
    alpha_type_sha256 = sha256_str(alpha_type)
    spec_deps_sha256 = sha256_bytes(canonical_json_bytes(normalized_spec_deps))

    combined_payload = {
        "name": sig["name"],
        "module": sig["module"],
        "kind": kind,
        "is_unsafe": is_unsafe,
        "level_params": level_params,
        "pp_canonical_sha256": pp_canonical_sha256,
        "alpha_type_sha256": alpha_type_sha256,
        "spec_deps_sha256": spec_deps_sha256,
    }
    combined_sha256 = sha256_bytes(canonical_json_bytes(combined_payload))

    return {
        "name": sig["name"],
        "module": sig["module"],
        "kind": kind,
        "is_unsafe": is_unsafe,
        "level_params": level_params,
        "pp_display": pp_display,
        "pp_canonical": pp_canonical,
        "pp_display_sha256": pp_display_sha256,
        "pp_canonical_sha256": pp_canonical_sha256,
        "alpha_type_sha256": alpha_type_sha256,
        "spec_deps_count": len(normalized_spec_deps),
        "spec_deps_sha256": spec_deps_sha256,
        "spec_deps": normalized_spec_deps,
        "signature_lock_sha256": combined_sha256,
    }


def compute_signature_manifest_digest(doc: dict[str, Any]) -> str:
    payload = {
        "schema_version": doc["schema_version"],
        "tool": doc["tool"],
        "lean_version": doc["lean_version"],
        "lean_internal_version": doc["lean_internal_version"],
        "audited_modules": doc["audited_modules"],
        "explicit_roots": doc["explicit_roots"],
        "signature_count": doc["signature_count"],
        "signatures": doc["signatures"],
    }
    return sha256_bytes(canonical_json_bytes(payload))


def build_signature_manifest(
    *,
    lean_ver: str,
    lean_internal_ver: str,
    modules: list[str],
    roots: list[str],
    signature_records: list[dict[str, Any]],
) -> dict[str, Any]:
    doc: dict[str, Any] = {
        "schema_version": MANIFEST_SCHEMA_VERSION,
        "tool": "lean4-spec-and-axiom-audit",
        "tool_version": TOOL_VERSION,
        "digest_notice": DIGEST_NOTICE,
        "lean_version": lean_ver,
        "lean_internal_version": lean_internal_ver,
        "audited_modules": list(modules),
        "explicit_roots": list(roots),
        "signature_count": len(signature_records),
        "signatures": signature_records,
    }
    doc["content_sha256"] = compute_signature_manifest_digest(doc)
    return doc


def diff_spec_deps(
    expected_deps: list[dict[str, Any]],
    actual_deps: list[dict[str, Any]],
) -> list[str]:
    exp_map = {d["name"]: d for d in expected_deps}
    act_map = {d["name"]: d for d in actual_deps}
    notes: list[str] = []
    for name in sorted(set(exp_map) - set(act_map)):
        notes.append(f"removed_dep:{name}")
    for name in sorted(set(act_map) - set(exp_map)):
        notes.append(f"added_dep:{name}")
    for name in sorted(set(exp_map) & set(act_map)):
        e = exp_map[name]
        a = act_map[name]
        changes: list[str] = []
        for field in (
            "module",
            "kind",
            "is_unsafe",
            "implemented_by",
            "is_extern",
            "level_params",
            "type_ast_sha256",
            "value_ast_sha256",
        ):
            if e.get(field) != a.get(field):
                changes.append(field)
        if changes:
            notes.append(f"mutated_dep:{name}({a['module']})[{','.join(changes)}]")
    return notes


def validate_and_verify_signatures(
    *,
    pinned_doc: Any,
    live_records: list[dict[str, Any]],
    modules: list[str],
    lean_ver: str,
    lean_internal_ver: str,
    allow_extra_roots: bool,
    allow_toolchain_override: bool,
) -> tuple[list[str], list[dict[str, Any]], list[str]]:
    manifest_errors: list[str] = []
    warnings: list[str] = []

    if not isinstance(pinned_doc, dict):
        return ["Pinned signature manifest root must be a JSON object."], [], []

    required_top = (
        "schema_version",
        "tool",
        "lean_version",
        "lean_internal_version",
        "audited_modules",
        "explicit_roots",
        "signature_count",
        "signatures",
        "content_sha256",
    )
    missing_top = [k for k in required_top if k not in pinned_doc]
    if missing_top:
        return [f"Missing required manifest fields: {missing_top}"], [], []

    if pinned_doc.get("schema_version") != MANIFEST_SCHEMA_VERSION:
        manifest_errors.append(
            f"Unsupported manifest schema_version `{pinned_doc.get('schema_version')}` "
            f"(expected `{MANIFEST_SCHEMA_VERSION}`)."
        )
    if pinned_doc.get("tool") != "lean4-spec-and-axiom-audit":
        manifest_errors.append(f"Invalid manifest tool identifier `{pinned_doc.get('tool')}`.")

    sigs = pinned_doc.get("signatures")
    sig_count = pinned_doc.get("signature_count")
    if not isinstance(sigs, list) or isinstance(sig_count, bool) or not isinstance(sig_count, int):
        return ["Manifest `signatures` must be a list and `signature_count` an integer."], [], []
    if sig_count <= 0 or len(sigs) == 0:
        manifest_errors.append("Manifest expected-root `signatures` list must be non-empty.")
    if sig_count != len(sigs):
        manifest_errors.append(
            f"Manifest `signature_count` ({sig_count}) does not match `len(signatures)` ({len(sigs)})."
        )

    aud_mods = pinned_doc.get("audited_modules")
    exp_roots = pinned_doc.get("explicit_roots")
    if not isinstance(aud_mods, list) or not aud_mods or not all(isinstance(x, str) and x for x in aud_mods):
        manifest_errors.append("Manifest `audited_modules` must be a non-empty list of strings.")
    if not isinstance(exp_roots, list) or not all(isinstance(x, str) for x in exp_roots):
        manifest_errors.append("Manifest `explicit_roots` must be a list of strings.")

    content_sha = pinned_doc.get("content_sha256")
    if not isinstance(content_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", content_sha):
        manifest_errors.append("Manifest `content_sha256` must be a 64-character lowercase hex SHA-256.")
    elif not manifest_errors:
        recomputed = compute_signature_manifest_digest(pinned_doc)
        if content_sha != recomputed:
            manifest_errors.append(
                f"Manifest `content_sha256` mismatch (recorded {content_sha[:16]}... != computed {recomputed[:16]}...)."
            )

    req_sig_keys = (
        "name",
        "module",
        "kind",
        "is_unsafe",
        "level_params",
        "pp_display",
        "pp_canonical",
        "pp_canonical_sha256",
        "alpha_type_sha256",
        "spec_deps_count",
        "spec_deps_sha256",
        "spec_deps",
        "signature_lock_sha256",
    )
    pinned_map: dict[str, dict[str, Any]] = {}
    for idx, entry in enumerate(sigs):
        if not isinstance(entry, dict):
            manifest_errors.append(f"signatures[{idx}] is not a JSON object.")
            continue
        missing_ek = [k for k in req_sig_keys if k not in entry]
        if missing_ek:
            manifest_errors.append(f"signatures[{idx}] missing required keys: {missing_ek}")
            continue
        ename = entry["name"]
        if not isinstance(ename, str) or not ename:
            manifest_errors.append(f"signatures[{idx}].name must be a non-empty string.")
            continue
        if ename in pinned_map:
            manifest_errors.append(f"Duplicate signature entry `{ename}` in manifest.")
            continue
        pinned_map[ename] = entry

    if isinstance(aud_mods, list) and sorted(aud_mods) != sorted(modules):
        manifest_errors.append(
            f"Audited modules {sorted(modules)} do not match manifest `audited_modules` {sorted(aud_mods)}."
        )

    pin_lv = pinned_doc.get("lean_version")
    pin_liv = pinned_doc.get("lean_internal_version")
    if pin_lv != lean_ver or pin_liv != lean_internal_ver:
        msg = (
            f"Active toolchain (`{lean_ver}` / `{lean_internal_ver}`) differs from pinned manifest "
            f"(`{pin_lv}` / `{pin_liv}`)."
        )
        if allow_toolchain_override:
            warnings.append(f"UNPINNED_TOOLCHAIN_OVERRIDE: {msg}")
        else:
            manifest_errors.append(msg + " Pass --allow-toolchain-override to permit an unpinned check.")

    live_map: dict[str, dict[str, Any]] = {entry["name"]: entry for entry in live_records}
    missing_expected = sorted(set(pinned_map.keys()) - set(live_map.keys()))
    if missing_expected:
        manifest_errors.append(f"Missing expected pinned root declaration(s): {missing_expected}")

    extra_live = sorted(set(live_map.keys()) - set(pinned_map.keys()))
    if extra_live and not allow_extra_roots:
        manifest_errors.append(
            f"Unexpected extra audited root declaration(s) not present in manifest: {extra_live} "
            "(pass --allow-extra-roots to permit)."
        )

    if manifest_errors:
        return manifest_errors, [], warnings

    mismatches: list[dict[str, Any]] = []
    for name, expected in sorted(pinned_map.items()):
        actual = live_map[name]
        reasons: list[str] = []
        if actual["module"] != expected["module"]:
            reasons.append(f"OWNER_MODULE_CHANGED({expected['module']}->{actual['module']})")
        if actual["kind"] != expected["kind"]:
            reasons.append(f"KIND_CHANGED({expected['kind']}->{actual['kind']})")
        if bool(actual["is_unsafe"]) != bool(expected["is_unsafe"]):
            reasons.append("UNSAFE_FLAG_CHANGED")
        if actual["level_params"] != expected.get("level_params", []):
            reasons.append("UNIVERSE_PARAMS_CHANGED")
        if actual["pp_canonical_sha256"] != expected["pp_canonical_sha256"]:
            if actual["alpha_type_sha256"] == expected["alpha_type_sha256"]:
                reasons.append("BINDER_OR_CANONICAL_PP_CHANGED")
            else:
                reasons.append("STATEMENT_TYPE_MUTATED")
        elif actual["alpha_type_sha256"] != expected["alpha_type_sha256"]:
            reasons.append("KERNEL_AST_TYPE_MUTATED")

        dep_diffs: list[str] = []
        if actual["spec_deps_sha256"] != expected["spec_deps_sha256"]:
            dep_diffs = diff_spec_deps(expected.get("spec_deps", []), actual.get("spec_deps", []))
            reasons.append(
                "TRANSITIVE_SPEC_DEPENDENCY_MUTATED(" + (", ".join(dep_diffs) or "digest_changed") + ")"
            )
        elif actual["signature_lock_sha256"] != expected["signature_lock_sha256"]:
            reasons.append("SIGNATURE_LOCK_DIGEST_MISMATCH")

        if reasons:
            mismatches.append(
                {
                    "declaration": name,
                    "reason": "; ".join(reasons),
                    "expected_kind": expected["kind"],
                    "actual_kind": actual["kind"],
                    "expected_pp_display": expected.get("pp_display"),
                    "actual_pp_display": actual.get("pp_display"),
                    "expected_pp_canonical": expected.get("pp_canonical"),
                    "actual_pp_canonical": actual.get("pp_canonical"),
                    "spec_dependency_diffs": dep_diffs,
                    "expected_lock_sha256": expected.get("signature_lock_sha256"),
                    "actual_lock_sha256": actual.get("signature_lock_sha256"),
                }
            )

    return [], mismatches, warnings


def run_leanchecker_fresh(
    lean_bin: Path,
    leanchecker_bin: Path,
    search_paths: list[str],
    modules: list[str],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    clean_env: dict[str, str] = {
        "PATH": f"{lean_bin.resolve().parent}{os.pathsep}/usr/bin{os.pathsep}/bin",
        "HOME": _usable_home_dir(),
        "LANG": os.environ.get("LANG", "C.UTF-8"),
    }
    if search_paths:
        clean_env["LEAN_PATH"] = os.pathsep.join(search_paths)

    det_runs: list[dict[str, Any]] = []
    rt_details: list[dict[str, Any]] = []
    for mod in modules:
        t0 = time.monotonic()
        proc = subprocess.run(
            [str(leanchecker_bin), "--fresh", mod],
            env=clean_env,
            capture_output=True,
            text=True,
        )
        dt = round(time.monotonic() - t0, 3)
        det_runs.append(
            {
                "module": mod,
                "return_code": proc.returncode,
                "passed": proc.returncode == 0,
            }
        )
        rt_details.append(
            {
                "module": mod,
                "command": [str(leanchecker_bin), "--fresh", mod],
                "return_code": proc.returncode,
                "passed": proc.returncode == 0,
                "elapsed_seconds": dt,
                "stdout": proc.stdout.strip(),
                "stderr": proc.stderr.strip(),
            }
        )
    return det_runs, rt_details


def render_markdown_summary(cert: dict[str, Any]) -> str:
    verdict = cert["verdict"]
    badge = "PASS" if verdict == "PASS" else "FAIL"
    counts = cert["counts"]
    ax = cert["axioms"]
    xc = cert["axiom_crosscheck"]
    ov = cert["overrides"]
    cb = cert["constructive_budget"]
    sig = cert["signature_verification"]
    lc = cert["leanchecker"]
    cl = cert["closure_summary"]

    lines: list[str] = [
        f"# Lean 4 Kernel Specification & Axiom Audit — `{badge}`",
        "",
        f"> **Isolation Notice:** {ISOLATION_SECURITY_NOTICE}",
        f"> **Scope & Digest Notice:** {TOCTOU_SCOPE_NOTICE} {DIGEST_NOTICE}",
        "",
        f"- **Verdict:** `{verdict}` (exit code `{0 if verdict == 'PASS' else 1}`)",
        f"- **Isolation Mode:** `{cert.get('isolation_mode', 'unknown')}` ({cert.get('isolation_note', '')})",
        f"- **Toolchain:** `{cert['toolchain']['lean_version']}`",
        f"- **Audited Modules ({len(cert['audited_modules'])}):** "
        + (", ".join(f"`{m}`" for m in cert["audited_modules"]) or "_none_"),
        f"- **Transitive `.olean` Closure:** `{cl['total_modules_in_closure']}` modules "
        f"(`{cl['total_artifact_files_hashed']}` files hashed pre/post; "
        f"TOCTOU verified: `{cl['pre_post_toctou_verified']}`)",
        f"- **Owned Declarations / Theorems:** `{counts['owned_declarations']}` declarations "
        f"(`{counts['owned_theorems']}` theorems)",
        f"- **Audit Roots / Reachable Kernel Cone:** `{counts['audit_roots']}` roots -> "
        f"`{counts['reachable_kernel_declarations']}` reachable kernel declarations",
        f"- **Reachable Axioms:** "
        + (", ".join(f"`{a}`" for a in ax["reachable_axioms"]) if ax["reachable_axioms"] else "_none (purely constructive)_"),
        f"- **Unsigned Deterministic Content Digest (`certificate_content_sha256`):** "
        f"`{cert['certificate_content_sha256']}`",
        "",
        "## Trust & Soundness Gate Matrix",
        "",
        "| Check | Status | Count / Detail |",
        "| :--- | :---: | :--- |",
        f"| Module, Root, & Constant Resolution | "
        f"`{'PASS' if not cert['missing_modules'] and not cert['missing_roots'] and not xc['unresolved_constants'] else 'FAIL'}` | "
        f"missing modules: `{len(cert['missing_modules'])}`, missing roots: `{len(cert['missing_roots'])}`, "
        f"unresolved in cone: `{len(xc['unresolved_constants'])}` |",
        f"| `Lean.collectAxioms` vs. Constant-DAG Cross-Check | "
        f"`{'PASS' if not xc['discrepancies'] else 'FAIL'}` | "
        f"discrepancies: `{len(xc['discrepancies'])}` |",
        f"| Pre/Post `.olean` Closure TOCTOU Check | "
        f"`{'PASS' if cl['pre_post_toctou_verified'] else 'FAIL'}` | "
        f"closure SHA-256: `{cl['full_closure_manifest_sha256'][:16] if cl['full_closure_manifest_sha256'] else 'n/a'}` |",
        f"| Incomplete Proofs (`sorryAx`) | `{'PASS' if not ax['sorry_ax_hits'] and not ax['sorry_roots'] else 'FAIL'}` | "
        f"`{len(ax['sorry_roots'])}` roots reaching `sorryAx` |",
        f"| Custom / Non-Standard Axioms | `{'PASS' if not ax['custom_axioms'] else 'FAIL'}` | "
        + (", ".join(f"`{x}`" for x in ax["custom_axioms"]) if ax["custom_axioms"] else "`0` (within allowed set)")
        + " |",
        f"| Compiler-Trust Bypass (`native_decide`) | `{'PASS' if not ax['compiler_trust_axioms'] else 'FAIL'}` | "
        + (", ".join(f"`{x}`" for x in ax["compiler_trust_axioms"]) if ax["compiler_trust_axioms"] else "`0` (`Lean.ofReduceBool` / `Lean.trustCompiler` absent)")
        + " |",
        f"| `unsafe` / `opaque` / `@[implemented_by]` / `@[extern]` | "
        f"`{'PASS' if ov['total_forbidden_overrides'] == 0 else 'FAIL'}` | "
        f"unsafe=`{len(ov['unsafe_constants'])}`, opaque=`{len(ov['forbidden_opaque_constants'])}`, "
        f"implemented_by=`{len(ov['forbidden_implemented_by'])}`, extern=`{len(ov['forbidden_extern'])}` |",
        f"| Signature Lock (`--verify-signatures`) | `{sig['status']}` | "
        f"pinned=`{sig['pinned_count']}`, mismatches=`{len(sig['mismatches'])}` |",
        f"| External Kernel Replay (`leanchecker --fresh`) | `{lc['status']}` | "
        f"checked=`{len(lc['modules'])}`, failed=`{lc['failed_count']}` |",
    ]

    if cb.get("requested"):
        lines.extend(
            [
                "",
                "## Constructive Mathematics Budget",
                "",
                "| Constructive Dependency | Count | Cap | Status |",
                "| :--- | :---: | :---: | :---: |",
                f"| `Classical.choice` roots | `{cb['classical_choice_root_count']}` | "
                f"`{cb['limits'].get('classical_choice_roots', 'unbounded')}` | "
                f"`{'FAIL' if 'classical_choice_roots' in cb['exceeded'] else 'PASS'}` |",
                f"| `Ultrafilter` declarations | `{cb['ultrafilter_count']}` | "
                f"`{cb['limits'].get('ultrafilter', 'unbounded')}` | "
                f"`{'FAIL' if 'ultrafilter' in cb['exceeded'] else 'PASS'}` |",
                f"| `AlgebraicClosure` declarations | `{cb['algebraic_closure_count']}` | "
                f"`{cb['limits'].get('algebraic_closure', 'unbounded')}` | "
                f"`{'FAIL' if 'algebraic_closure' in cb['exceeded'] else 'PASS'}` |",
                f"| `zorn` declarations | `{cb['zorn_count']}` | "
                f"`{cb['limits'].get('zorn', 'unbounded')}` | "
                f"`{'FAIL' if 'zorn' in cb['exceeded'] else 'PASS'}` |",
            ]
        )

    if cert.get("warnings"):
        lines.extend(["", "## Warnings", ""])
        for w in cert["warnings"]:
            lines.append(f"- {w}")

    if cert["violations"]:
        lines.extend(["", "## Detected Violations", ""])
        for idx, v in enumerate(cert["violations"], start=1):
            lines.append(f"{idx}. **`{v['code']}`** — {v['message']}")

    if sig["mismatches"]:
        lines.extend(["", "## Signature Mutation Diffs", ""])
        for m in sig["mismatches"]:
            lines.append(f"- **`{m['declaration']}`** (`{m['reason']}`)")
            lines.append(f"  - Expected: `{m.get('expected_pp_display')}`")
            lines.append(f"  - Actual:   `{m.get('actual_pp_display')}`")

    lines.append("")
    return "\n".join(lines)


def build_failure_certificate(
    *,
    modules: list[str],
    code: str,
    message: str,
    lean_ver: str = "unresolved",
    auditor_sha256: str = "",
    elapsed: float = 0.0,
) -> dict[str, Any]:
    iso_mode = (
        "refused_missing_isolation_attestation"
        if code == "UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED"
        else "not_evaluated"
    )
    iso_note = (
        "Refused before loading .olean files or executing Lean initializers."
        if code == "UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED"
        else "Audit halted before kernel environment load."
    )
    det_body: dict[str, Any] = {
        "schema_version": CERT_SCHEMA_VERSION,
        "tool": "lean4-spec-and-axiom-audit",
        "tool_version": TOOL_VERSION,
        "digest_notice": DIGEST_NOTICE,
        "isolation_security_notice": ISOLATION_SECURITY_NOTICE,
        "toctou_scope_notice": TOCTOU_SCOPE_NOTICE,
        "isolation_mode": iso_mode,
        "isolation_note": iso_note,
        "verdict": "FAIL",
        "toolchain": {
            "lean_version": lean_ver,
            "lean_internal_version": "unavailable",
            "auditor_metaprogram_sha256": auditor_sha256,
        },
        "audited_modules": list(modules),
        "closure_summary": {
            "total_modules_in_closure": 0,
            "total_artifact_files_hashed": 0,
            "non_stdlib_artifacts": {},
            "full_closure_manifest_sha256": "",
            "pre_post_toctou_verified": False,
        },
        "missing_modules": [],
        "missing_roots": [],
        "counts": {
            "modules_requested": len(modules),
            "loaded_modules_total": 0,
            "owned_declarations": 0,
            "owned_theorems": 0,
            "audit_roots": 0,
            "signature_targets": 0,
            "reachable_kernel_declarations": 0,
            "unresolved_constants": 0,
            "axiom_collection_discrepancies": 0,
        },
        "axiom_crosscheck": {"unresolved_constants": [], "discrepancies": []},
        "axioms": {
            "allowed_axioms": [],
            "reachable_axioms": [],
            "sorry_ax_hits": [],
            "sorry_roots": [],
            "compiler_trust_axioms": [],
            "compiler_trust_roots": [],
            "custom_axioms": [],
            "custom_axiom_roots": [],
        },
        "overrides": {
            "unsafe_constants": [],
            "forbidden_opaque_constants": [],
            "forbidden_implemented_by": [],
            "forbidden_extern": [],
            "stdlib_runtime_bindings_disclosed": [],
            "total_forbidden_overrides": 0,
        },
        "constructive_budget": {
            "requested": False,
            "enabled": False,
            "classical_choice_in_cone": False,
            "classical_choice_root_count": 0,
            "classical_choice_roots": [],
            "ultrafilter_count": 0,
            "ultrafilter_declarations": [],
            "algebraic_closure_count": 0,
            "algebraic_closure_declarations": [],
            "zorn_count": 0,
            "zorn_declarations": [],
            "limits": {},
            "exceeded": [],
        },
        "signature_verification": {
            "status": "SKIPPED",
            "pinned_manifest_sha256": "",
            "pinned_count": 0,
            "live_signature_count": 0,
            "allow_extra_roots": False,
            "allow_toolchain_override": False,
            "manifest_errors": [],
            "mismatches": [],
        },
        "leanchecker": {"status": "SKIPPED", "failed_count": 0, "modules": []},
        "root_axiom_summaries": [],
        "signatures": [],
        "warnings": [],
        "violations": [{"code": code, "message": message}],
    }
    digest = sha256_bytes(canonical_json_bytes(det_body))
    return {
        **det_body,
        "certificate_content_sha256": digest,
        "runtime_metadata": {"elapsed_seconds": elapsed},
    }


def write_outputs_safely(
    cert: dict[str, Any],
    output_json_path: Path | None,
    output_md_path: Path | None,
) -> None:
    try:
        if output_json_path is not None:
            output_json_path.parent.mkdir(parents=True, exist_ok=True)
            output_json_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        if output_md_path is not None:
            output_md_path.parent.mkdir(parents=True, exist_ok=True)
            output_md_path.write_text(render_markdown_summary(cert), encoding="utf-8")
    except OSError as exc:
        print(
            f"[lean4-audit] output write warning: unable to write output file ({exc.strerror or exc.__class__.__name__})",
            file=sys.stderr,
        )


def execute_audit(
    *,
    modules: list[str],
    roots: list[str],
    search_paths: list[str],
    lean_bin_arg: str | None = None,
    lean_bin: Path | None = None,
    lean_resolved_via_override: str = "--lean-bin",
    require_lean_version: str | None = None,
    allowed_axioms: list[str],
    trusted_runtime_prefixes: list[str],
    constructive_budget: bool,
    constructive_limits: dict[str, int],
    pin_signatures_path: Path | None,
    verify_signatures_path: Path | None,
    allow_extra_roots: bool = False,
    allow_toolchain_override: bool = False,
    require_isolated_ack: bool = False,
    isolated_container_ack: bool = False,
    allow_unisolated_trusted_local: bool = False,
    run_leanchecker: bool,
    leanchecker_bin_arg: str | None,
    output_json_path: Path | None,
    output_md_path: Path | None,
    quiet_isolation_banner: bool = False,
) -> tuple[int, dict[str, Any]]:
    if pin_signatures_path is not None and verify_signatures_path is not None:
        raise ValueError("--pin-signatures and --verify-signatures are mutually exclusive.")
    if not modules:
        raise ValueError("At least one target module must be supplied via --module.")

    t0 = time.monotonic()
    this_script = Path(__file__).resolve()
    auditor_lean = this_script.parent / "LeanEnvAuditor.lean"
    if not auditor_lean.is_file():
        raise FileNotFoundError(f"Missing companion Lean metaprogram: {auditor_lean}")
    auditor_sha256 = sha256_file(auditor_lean)

    protected_base = {this_script, auditor_lean}

    try:
        sanitize_output_paths(
            output_json_path=output_json_path,
            output_md_path=output_md_path,
            pin_signatures_path=pin_signatures_path,
            verify_signatures_path=verify_signatures_path,
            protected_paths=protected_base,
        )
    except AuditToolError as exc:
        err_cert = build_failure_certificate(
            modules=modules,
            code=exc.code,
            message=exc.message,
            auditor_sha256=auditor_sha256,
            elapsed=round(time.monotonic() - t0, 3),
        )
        return 1, err_cert

    lean_ver = "unresolved"
    pre_warnings: list[str] = []
    isolation_mode = "not_evaluated"
    isolation_note = ""
    auditor_iso_args: list[str] = []
    try:
        if require_isolated_ack and allow_unisolated_trusted_local:
            raise AuditToolError(
                "UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED",
                (
                    "--require-isolated-ack forbids --allow-unisolated-trusted-local; untrusted or CI "
                    "intake must cold-build from source inside an isolated, network-disabled, secret-free "
                    "container and pass --isolated-container-ack."
                ),
            )
        if isolated_container_ack and allow_unisolated_trusted_local:
            raise AuditToolError(
                "UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED",
                "--isolated-container-ack and --allow-unisolated-trusted-local are mutually exclusive.",
            )

        if lean_bin is not None:
            resolved_lean = lean_bin.resolve()
            sysroot = query_lean_sysroot(resolved_lean)
            lean_ver = query_lean_version(resolved_lean)
            lean_was_explicit = True
            resolved_via = lean_resolved_via_override
        else:
            resolved_lean, sysroot, lean_ver, lean_was_explicit, resolved_via = resolve_pinned_lean_bin(
                lean_bin_arg
            )

        if require_lean_version is not None:
            check_required_lean_version(lean_ver, require_lean_version)

        resolved_lc: Path | None = None
        if run_leanchecker:
            resolved_lc = resolve_pinned_leanchecker_bin(
                resolved_lean,
                leanchecker_bin_arg,
                lean_was_explicit=lean_was_explicit,
                version_was_pinned=(require_lean_version is not None),
            )

        pre_closure = resolve_and_hash_olean_closure(
            root_modules=modules,
            search_paths=search_paths,
            sysroot=sysroot,
            lean_ver=lean_ver,
        )

        all_protected = set(protected_base) | {Path(fp) for fp in pre_closure["files"]}
        sanitize_output_paths(
            output_json_path=output_json_path,
            output_md_path=output_md_path,
            pin_signatures_path=pin_signatures_path,
            verify_signatures_path=verify_signatures_path,
            protected_paths=all_protected,
        )

        has_non_stdlib_oleans = bool(pre_closure["non_stdlib_artifacts"]) or any(
            not (m in ("Init", "Std", "Lean") or m.startswith(("Init.", "Std.", "Lean.")))
            for m in modules
        )
        if has_non_stdlib_oleans:
            if require_isolated_ack and not isolated_container_ack:
                raise AuditToolError(
                    "UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED",
                    (
                        "--require-isolated-ack is active and non-stdlib `.olean` binaries are present. "
                        "Delete pre-supplied `.olean*` binaries, cold-build from source inside an isolated, "
                        "network-disabled, secret-free container, and pass --isolated-container-ack "
                        "(operator attestation only; CLI does not enforce OS sandboxing)."
                    ),
                )
            if not isolated_container_ack and not allow_unisolated_trusted_local:
                raise AuditToolError(
                    "UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED",
                    (
                        "Refusing by default to load non-stdlib `.olean` binaries before initializer "
                        "execution without affirmative isolation attestation. Delete pre-supplied `.olean*` "
                        "files, cold-build from `.lean` source inside an isolated, network-disabled, "
                        "secret-free container, and pass --isolated-container-ack (operator attestation "
                        "only; CLI does not enforce OS sandboxing), or pass --allow-unisolated-trusted-local "
                        "for trusted local source."
                    ),
                )

        if isolated_container_ack:
            isolation_mode = "operator_attested_isolated_container"
            isolation_note = "Operator attestation only; CLI does not enforce OS sandboxing."
            auditor_iso_args = ["--isolated-container-ack"]
        elif allow_unisolated_trusted_local:
            isolation_mode = "unisolated_trusted_local_opt_out"
            isolation_note = (
                "Explicit trusted-local opt-out (--allow-unisolated-trusted-local); non-stdlib .olean "
                "initializers executed without isolated-container attestation."
            )
            auditor_iso_args = ["--allow-unisolated-trusted-local"]
            opt_out_warn = (
                "UNISOLATED_TRUSTED_LOCAL_OPT_OUT: Non-stdlib `.olean` modules were loaded via "
                "--allow-unisolated-trusted-local outside an attested isolated container; never use "
                "this flag on untrusted or third-party repositories."
            )
            pre_warnings.append(opt_out_warn)
            if not quiet_isolation_banner:
                print(f"[lean4-audit] SECURITY WARNING: {opt_out_warn}", file=sys.stderr)
        else:
            isolation_mode = "stdlib_only_no_nonstdlib_oleans"
            isolation_note = "Only pinned toolchain stdlib .olean files resolved in closure."
            auditor_iso_args = []

    except AuditToolError as exc:
        err_cert = build_failure_certificate(
            modules=modules,
            code=exc.code,
            message=exc.message,
            lean_ver=lean_ver,
            auditor_sha256=auditor_sha256,
            elapsed=round(time.monotonic() - t0, 3),
        )
        if exc.code != "UNSAFE_OUTPUT_PATH":
            write_outputs_safely(err_cert, output_json_path, output_md_path)
        return 1, err_cert

    cfg_payload = {
        "sysroot": str(sysroot),
        "search_paths": search_paths,
        "modules": modules,
        "roots": roots,
        "allowed_axioms": allowed_axioms,
        "trusted_runtime_prefixes": trusted_runtime_prefixes,
        "constructive_budget": True,
    }

    clean_lean_env: dict[str, str] = {
        "PATH": f"{resolved_lean.parent}{os.pathsep}/usr/bin{os.pathsep}/bin",
        "HOME": _usable_home_dir(),
        "LANG": os.environ.get("LANG", "C.UTF-8"),
    }

    with tempfile.TemporaryDirectory(prefix="lean4_audit_") as tmpd:
        tmp_dir = Path(tmpd)
        cfg_file = tmp_dir / "audit_config.json"
        raw_out_file = tmp_dir / "raw_env_report.json"
        cfg_file.write_text(json.dumps(cfg_payload, indent=2), encoding="utf-8")

        proc = subprocess.run(
            [
                str(resolved_lean),
                "--run",
                str(auditor_lean),
                *auditor_iso_args,
                str(cfg_file),
                str(raw_out_file),
            ],
            env=clean_lean_env,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0 or not raw_out_file.is_file():
            err_cert = build_failure_certificate(
                modules=modules,
                code="ENVIRONMENT_LOAD_FAILURE",
                message=(proc.stderr or proc.stdout or "LeanEnvAuditor failed").strip(),
                lean_ver=lean_ver,
                auditor_sha256=auditor_sha256,
                elapsed=round(time.monotonic() - t0, 3),
            )
            write_outputs_safely(err_cert, output_json_path, output_md_path)
            return 1, err_cert

        raw_report = json.loads(raw_out_file.read_text(encoding="utf-8"))

    lc_status = "SKIPPED"
    lc_det_modules: list[dict[str, Any]] = []
    lc_rt_details: list[dict[str, Any]] = []
    lc_failed = 0
    if run_leanchecker and resolved_lc is not None:
        lc_det_modules, lc_rt_details = run_leanchecker_fresh(
            resolved_lean, resolved_lc, search_paths, modules
        )
        lc_failed = sum(1 for r in lc_det_modules if not r["passed"])
        lc_status = "PASS" if lc_failed == 0 else "FAIL"

    violations: list[dict[str, Any]] = []
    warnings: list[str] = list(pre_warnings)

    loaded_mods = set(raw_report.get("loaded_modules", []))
    pre_mods = set(pre_closure["modules"].keys())
    unexpected_loaded = sorted(loaded_mods - pre_mods)
    if unexpected_loaded:
        violations.append(
            {
                "code": "CLOSURE_DISCREPANCY",
                "message": f"Lean environment loaded modules outside pre-hashed closure: {unexpected_loaded}",
            }
        )

    toctou_mutations = verify_post_execution_closure(pre_closure["files"])
    toctou_ok = len(toctou_mutations) == 0
    if not toctou_ok:
        violations.append(
            {
                "code": "ARTIFACT_TOCTOU_MUTATION",
                "message": "`.olean` closure changed during audit execution: " + "; ".join(toctou_mutations),
            }
        )

    if raw_report["missing_modules"]:
        violations.append(
            {
                "code": "MISSING_MODULE",
                "message": f"Modules not found in environment: {raw_report['missing_modules']}",
            }
        )
    if raw_report["missing_roots"]:
        violations.append(
            {
                "code": "MISSING_ROOT_DECLARATION",
                "message": f"Requested root declarations missing from .olean environment: {raw_report['missing_roots']}",
            }
        )

    xc = raw_report["axiom_crosscheck"]
    if xc["unresolved_constants"]:
        violations.append(
            {
                "code": "UNRESOLVED_CONSTANT_IN_CONE",
                "message": (
                    f"{len(xc['unresolved_constants'])} unresolved or unchecked constant(s) in reachable cone: "
                    + ", ".join(f"{u['constant']} ({u['reason']})" for u in xc["unresolved_constants"])
                ),
            }
        )
    if xc["discrepancies"]:
        violations.append(
            {
                "code": "AXIOM_COLLECTION_DISCREPANCY",
                "message": (
                    f"`Lean.collectAxioms` disagreed with independent ConstantInfo DAG walk on "
                    f"{len(xc['discrepancies'])} root(s): "
                    + ", ".join(d["root"] for d in xc["discrepancies"])
                ),
            }
        )

    ax = raw_report["axioms"]
    if ax["sorry_ax_hits"] or ax["sorry_roots"]:
        violations.append(
            {
                "code": "SORRY_AXIOM",
                "message": f"Incomplete proof detected (`sorryAx` reachable from roots: {ax['sorry_roots']}).",
            }
        )
    if ax["custom_axioms"]:
        violations.append(
            {
                "code": "CUSTOM_AXIOM",
                "message": (
                    f"Disallowed non-standard axiom(s) {ax['custom_axioms']} reachable "
                    f"(roots: {ax['custom_axiom_roots']}; allowed: {allowed_axioms})."
                ),
            }
        )
    if ax["compiler_trust_axioms"]:
        violations.append(
            {
                "code": "COMPILER_TRUST_BYPASS",
                "message": (
                    f"Compiler-trust axiom(s) {ax['compiler_trust_axioms']} (`native_decide` bypass) "
                    f"reachable from roots: {ax['compiler_trust_roots']}."
                ),
            }
        )

    ov = raw_report["overrides"]
    total_forbidden_ov = (
        len(ov["unsafe_constants"])
        + len(ov["forbidden_opaque_constants"])
        + len(ov["forbidden_implemented_by"])
        + len(ov["forbidden_extern"])
    )
    if ov["unsafe_constants"]:
        violations.append(
            {
                "code": "UNSAFE_CONSTANT_IN_CONE",
                "message": f"Unsafe declaration(s) detected: {[x['name'] for x in ov['unsafe_constants']]}.",
            }
        )
    if ov["forbidden_opaque_constants"]:
        violations.append(
            {
                "code": "OPAQUE_DECLARATION_IN_CONE",
                "message": f"Opaque declaration(s) outside trusted runtime detected: {[x['name'] for x in ov['forbidden_opaque_constants']]}.",
            }
        )
    if ov["forbidden_implemented_by"]:
        violations.append(
            {
                "code": "IMPLEMENTED_BY_OVERRIDE_IN_CONE",
                "message": (
                    "@[implemented_by] override(s) detected in reachable cone: "
                    + ", ".join(f"{x['name']}->{x['target']}" for x in ov["forbidden_implemented_by"])
                ),
            }
        )
    if ov["forbidden_extern"]:
        violations.append(
            {
                "code": "EXTERN_FFI_OVERRIDE_IN_CONE",
                "message": f"@[extern] FFI binding(s) detected in reachable cone: {[x['name'] for x in ov['forbidden_extern']]}.",
            }
        )

    cb_raw = raw_report["constructive_budget"]
    exceeded_constructive: list[str] = []
    metric_map = {
        "classical_choice_roots": cb_raw["classical_choice_root_count"],
        "ultrafilter": cb_raw["ultrafilter_count"],
        "algebraic_closure": cb_raw["algebraic_closure_count"],
        "zorn": cb_raw["zorn_count"],
    }
    for key, cap in constructive_limits.items():
        actual_val = int(metric_map[key])
        if actual_val > cap:
            exceeded_constructive.append(key)
            violations.append(
                {
                    "code": "CONSTRUCTIVE_BUDGET_EXCEEDED",
                    "message": f"Constructive budget '{key}' count {actual_val} exceeds configured limit {cap}.",
                }
            )

    if run_leanchecker and lc_failed > 0:
        violations.append(
            {
                "code": "LEANCHECKER_REQUIRED_FAILURE",
                "message": f"`leanchecker --fresh` failed on {lc_failed} module(s).",
            }
        )

    signature_records = [build_signature_record(s) for s in raw_report.get("signatures", [])]

    sig_status = "SKIPPED"
    pinned_manifest_sha256 = ""
    pinned_count = 0
    manifest_errors: list[str] = []
    sig_mismatches: list[dict[str, Any]] = []

    if verify_signatures_path is not None:
        if not _safe_is_file(verify_signatures_path):
            sig_status = "FAIL"
            manifest_errors = [f"Pinned signature manifest not found: {verify_signatures_path.name}"]
            violations.append(
                {
                    "code": "INVALID_SIGNATURE_MANIFEST",
                    "message": f"Pinned signature manifest file not found: {verify_signatures_path.name}",
                }
            )
        else:
            with verify_signatures_path.open("rb") as rf:
                raw_pin_bytes = rf.read()
            pinned_manifest_sha256 = sha256_bytes(raw_pin_bytes)
            try:
                pinned_doc = json.loads(raw_pin_bytes.decode("utf-8"))
            except (UnicodeDecodeError, json.JSONDecodeError) as exc:
                pinned_doc = None
                manifest_errors = [f"Malformed JSON in signature manifest: {exc}"]

            if manifest_errors:
                sig_status = "FAIL"
                violations.append(
                    {
                        "code": "INVALID_SIGNATURE_MANIFEST",
                        "message": "; ".join(manifest_errors),
                    }
                )
            else:
                pinned_count = len(pinned_doc.get("signatures", [])) if isinstance(pinned_doc, dict) else 0
                m_errs, sig_mismatches, m_warns = validate_and_verify_signatures(
                    pinned_doc=pinned_doc,
                    live_records=signature_records,
                    modules=modules,
                    lean_ver=lean_ver,
                    lean_internal_ver=raw_report["lean_version_string"],
                    allow_extra_roots=allow_extra_roots,
                    allow_toolchain_override=allow_toolchain_override,
                )
                warnings.extend(m_warns)
                manifest_errors = m_errs
                if manifest_errors:
                    sig_status = "FAIL"
                    violations.append(
                        {
                            "code": "INVALID_SIGNATURE_MANIFEST",
                            "message": "; ".join(manifest_errors),
                        }
                    )
                elif sig_mismatches:
                    sig_status = "FAIL"
                    violations.append(
                        {
                            "code": "SIGNATURE_MUTATION_OR_SPEC_GAMING",
                            "message": (
                                f"{len(sig_mismatches)} pinned specification signature(s) mutated: "
                                + ", ".join(f"{m['declaration']} [{m['reason']}]" for m in sig_mismatches)
                            ),
                        }
                    )
                else:
                    sig_status = "PASS_UNPINNED_TOOLCHAIN_OVERRIDE" if m_warns else "PASS"

    elif pin_signatures_path is not None:
        if len(signature_records) == 0:
            sig_status = "FAIL"
            violations.append(
                {
                    "code": "INVALID_SIGNATURE_MANIFEST",
                    "message": "Cannot pin an empty signature set (`0` target theorem/root declarations found).",
                }
            )
        elif len(violations) > 0:
            sig_status = "REFUSED_ON_SOUNDNESS_VIOLATION"
        else:
            pin_doc = build_signature_manifest(
                lean_ver=lean_ver,
                lean_internal_ver=raw_report["lean_version_string"],
                modules=modules,
                roots=roots,
                signature_records=signature_records,
            )
            pin_bytes = (json.dumps(pin_doc, indent=2) + "\n").encode("utf-8")
            pin_signatures_path.parent.mkdir(parents=True, exist_ok=True)
            pin_signatures_path.write_bytes(pin_bytes)
            pinned_manifest_sha256 = pin_doc["content_sha256"]
            pinned_count = len(signature_records)
            sig_status = "PINNED"

    verdict = "PASS" if len(violations) == 0 else "FAIL"
    elapsed = round(time.monotonic() - t0, 3)

    deterministic_body: dict[str, Any] = {
        "schema_version": CERT_SCHEMA_VERSION,
        "tool": "lean4-spec-and-axiom-audit",
        "tool_version": TOOL_VERSION,
        "digest_notice": DIGEST_NOTICE,
        "isolation_security_notice": ISOLATION_SECURITY_NOTICE,
        "toctou_scope_notice": TOCTOU_SCOPE_NOTICE,
        "isolation_mode": isolation_mode,
        "isolation_note": isolation_note,
        "verdict": verdict,
        "toolchain": {
            "lean_version": lean_ver,
            "lean_internal_version": raw_report["lean_version_string"],
            "auditor_metaprogram_sha256": auditor_sha256,
        },
        "audited_modules": raw_report["audited_modules"],
        "closure_summary": {
            "total_modules_in_closure": len(pre_closure["modules"]),
            "total_artifact_files_hashed": len(pre_closure["files"]),
            "non_stdlib_artifacts": pre_closure["non_stdlib_artifacts"],
            "full_closure_manifest_sha256": pre_closure["closure_manifest_sha256"],
            "pre_post_toctou_verified": toctou_ok,
        },
        "missing_modules": raw_report["missing_modules"],
        "missing_roots": raw_report["missing_roots"],
        "counts": raw_report["counts"],
        "axiom_crosscheck": xc,
        "axioms": ax,
        "overrides": {
            **ov,
            "total_forbidden_overrides": total_forbidden_ov,
        },
        "constructive_budget": {
            "requested": bool(constructive_budget or constructive_limits),
            **cb_raw,
            "limits": constructive_limits,
            "exceeded": exceeded_constructive,
        },
        "signature_verification": {
            "status": sig_status,
            "pinned_manifest_sha256": pinned_manifest_sha256,
            "pinned_count": pinned_count,
            "live_signature_count": len(signature_records),
            "allow_extra_roots": bool(allow_extra_roots),
            "allow_toolchain_override": bool(allow_toolchain_override),
            "manifest_errors": manifest_errors,
            "mismatches": sig_mismatches,
        },
        "leanchecker": {
            "status": lc_status,
            "failed_count": lc_failed,
            "modules": lc_det_modules,
        },
        "root_axiom_summaries": raw_report["root_axiom_summaries"],
        "signatures": signature_records,
        "warnings": warnings,
        "violations": violations,
    }
    cert_content_sha256 = sha256_bytes(canonical_json_bytes(deterministic_body))

    certificate: dict[str, Any] = {
        **deterministic_body,
        "certificate_content_sha256": cert_content_sha256,
        "runtime_metadata": {
            "elapsed_seconds": elapsed,
            "lean_resolved_via": resolved_via,
            "lean_bin_name": resolved_lean.name,
            "lean_bin_sha256": sha256_file(resolved_lean),
            "leanchecker_bin_name": resolved_lc.name if resolved_lc is not None else "",
            "leanchecker_bin_sha256": sha256_file(resolved_lc) if resolved_lc is not None else "",
            "search_paths_count": len(search_paths),
            "search_paths_rel": [sanitize_reported_path(sp) for sp in search_paths],
            "pinned_file_rel": sanitize_reported_path(verify_signatures_path or pin_signatures_path or ""),
            "non_stdlib_artifacts_rel": {
                k: sanitize_reported_path(v) for k, v in pre_closure["non_stdlib_paths"].items()
            },
            "leanchecker_run_details": [
                {
                    "module": item["module"],
                    "return_code": item["return_code"],
                    "passed": item["passed"],
                    "elapsed_seconds": item["elapsed_seconds"],
                }
                for item in lc_rt_details
            ],
        },
    }

    write_outputs_safely(certificate, output_json_path, output_md_path)
    return (0 if verdict == "PASS" else 1), certificate


def resolve_default_audit_output_path(
    cli_value: str | None,
    default_filename: str,
    *,
    base_cwd: Path | None = None,
) -> Path | None:
    if cli_value == "":
        return None
    try:
        cwd = (base_cwd if base_cwd is not None else Path.cwd()).resolve()
    except OSError:
        cwd = base_cwd if base_cwd is not None else Path(".")
    if cli_value is None:
        return cwd / default_filename
    candidate = Path(cli_value)
    return candidate if candidate.is_absolute() else (cwd / candidate)


def compile_lean_fixture(
    lean_bin: Path,
    src_path: Path,
    olean_path: Path,
    *,
    warning_as_error: bool = True,
    extra_lean_paths: list[str] | None = None,
    require_valid_olean: bool = True,
) -> subprocess.CompletedProcess[str]:
    if _safe_is_file(olean_path):
        try:
            olean_path.unlink()
        except OSError:
            pass
    env: dict[str, str] = {
        "PATH": f"{lean_bin.resolve().parent}{os.pathsep}/usr/bin{os.pathsep}/bin",
        "HOME": _usable_home_dir(),
        "LANG": os.environ.get("LANG", "C.UTF-8"),
    }
    lp = [str(src_path.parent.resolve())]
    if extra_lean_paths:
        lp.extend(extra_lean_paths)
    env["LEAN_PATH"] = os.pathsep.join(lp)

    cmd = [str(lean_bin)]
    if warning_as_error:
        cmd.append("-DwarningAsError=true")
    cmd.extend(
        [
            "-R",
            str(src_path.parent),
            "-o",
            str(olean_path),
            str(src_path),
        ]
    )
    try:
        proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    except OSError as exc:
        raise AuditToolError(
            "TOOLCHAIN_RESOLUTION_FAILURE",
            f"Unable to execute Lean compiler `{lean_bin.name}`: {exc.strerror or exc.__class__.__name__}",
        ) from exc

    if require_valid_olean:
        if proc.returncode != 0 or not _safe_is_file(olean_path):
            diag = (proc.stderr or proc.stdout or "").strip()
            first_line = diag.splitlines()[0][:200] if diag else "no target .olean emitted"
            raise AuditToolError(
                "TOOLCHAIN_COMPILATION_OUTPUT_MISSING",
                (
                    f"Lean compiler `{lean_bin.name}` failed to emit target `.olean` artifact "
                    f"`{olean_path.name}` for `{src_path.name}` (rc={proc.returncode}: {first_line}). "
                    f"Verify `--lean-bin` points to a real Lean {RECOMMENDED_LEAN_SEMVER} compiler, not a stub."
                ),
            )
        try:
            parse_olean_header_and_imports(olean_path)
        except AuditToolError as exc:
            raise AuditToolError(
                "TOOLCHAIN_COMPILATION_OUTPUT_MISSING",
                (
                    f"Lean compiler `{lean_bin.name}` emitted an invalid `.olean` artifact "
                    f"`{olean_path.name}` ({exc.code}). Verify `--lean-bin` is not a stub executable."
                ),
            ) from exc

    return proc


def _build_synthetic_olean_v2_sample() -> bytes:
    """Constructs a minimal valid Lean 4 .olean v2 compacted-region buffer importing `Init.Prelude`."""
    base_addr = 0x10000000
    buf = bytearray(b"\x00" * 320)
    buf[0:5] = b"olean"
    buf[5] = 2
    buf[6] = 1
    ver_bytes = RECOMMENDED_LEAN_SEMVER.encode("ascii") + b"\x00"
    buf[7 : 7 + len(ver_bytes)] = ver_bytes
    sha_bytes = RECOMMENDED_LEAN_COMMIT.encode("ascii")
    buf[40 : 40 + len(sha_bytes)] = sha_bytes
    struct.pack_into("<Q", buf, 80, base_addr)

    # Layout inside compacted region (offsets >= 96):
    #   96..111:  ModuleData root (offset+8 -> imports_arr_ptr)
    #   112..143: Array header (size=1 at +8, capacity=1 at +16, elem[0] at +24 -> imp_ptr)
    #   144..159: Import struct (offset+8 -> name_prelude_ptr)
    #   160..199: Lean string "Init\0" (32-byte header + 5 bytes, padded to 40)
    #   200..239: Lean string "Prelude\0" (32-byte header + 8 bytes)
    #   240..263: Name.str(anonymous=1, "Init")
    #   264..287: Name.str(name_init_ptr, "Prelude")
    root_off = 96
    arr_off = 112
    imp_off = 144
    str_init_off = 160
    str_pre_off = 200
    name_init_off = 240
    name_pre_off = 264

    struct.pack_into("<Q", buf, 88, base_addr + root_off)
    struct.pack_into("<Q", buf, root_off + 8, base_addr + arr_off)
    struct.pack_into("<Q", buf, arr_off + 8, 1)
    struct.pack_into("<Q", buf, arr_off + 16, 1)
    struct.pack_into("<Q", buf, arr_off + 24, base_addr + imp_off)
    struct.pack_into("<Q", buf, imp_off + 8, base_addr + name_pre_off)

    s_init = b"Init\x00"
    struct.pack_into("<Q", buf, str_init_off + 8, len(s_init))
    struct.pack_into("<Q", buf, str_init_off + 16, len(s_init))
    struct.pack_into("<Q", buf, str_init_off + 24, 4)
    buf[str_init_off + 32 : str_init_off + 32 + len(s_init)] = s_init

    s_pre = b"Prelude\x00"
    struct.pack_into("<Q", buf, str_pre_off + 8, len(s_pre))
    struct.pack_into("<Q", buf, str_pre_off + 16, len(s_pre))
    struct.pack_into("<Q", buf, str_pre_off + 24, 7)
    buf[str_pre_off + 32 : str_pre_off + 32 + len(s_pre)] = s_pre

    buf[name_init_off + 7] = 1
    struct.pack_into("<Q", buf, name_init_off + 8, 1)  # Name.anonymous scalar
    struct.pack_into("<Q", buf, name_init_off + 16, base_addr + str_init_off)

    buf[name_pre_off + 7] = 1
    struct.pack_into("<Q", buf, name_pre_off + 8, base_addr + name_init_off)
    struct.pack_into("<Q", buf, name_pre_off + 16, base_addr + str_pre_off)

    return bytes(buf)


def _run_embedded_hygiene_checks() -> tuple[bool, dict[str, Any]]:
    tool_dir = Path(__file__).resolve().parent
    hygiene_script = tool_dir / "verify_release_hygiene.py"
    if not _safe_is_file(hygiene_script):
        return False, {"status": "FAIL", "error": "verify_release_hygiene.py missing from tool directory"}
    import importlib.util

    prev_dwb = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec = importlib.util.spec_from_file_location("verify_release_hygiene", hygiene_script)
        if spec is None or spec.loader is None:
            return False, {"status": "FAIL", "error": "unable to load verify_release_hygiene.py"}
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        st_rep = mod.run_hygiene_selftest()
        dir_rep = mod.scan_release_tree([tool_dir])
    finally:
        sys.dont_write_bytecode = prev_dwb
    ok = st_rep.get("status") == "PASS" and dir_rep.get("status") == "PASS"
    return ok, {
        "selftest_status": st_rep.get("status"),
        "selftest_cases": f"{st_rep.get('passed_count', 0)}/{st_rep.get('case_count', 0)}",
        "tool_dir_status": dir_rep.get("status"),
        "tool_dir_files_scanned": dir_rep.get("files_scanned", 0),
        "tool_dir_manifest_verified": bool(dir_rep.get("manifest_verified", False)),
        "tool_dir_violations": dir_rep.get("violation_count", 0),
    }


def _verify_dummy_lean_bin_selftest_rejected(work_dir: Path) -> tuple[bool, str]:
    stub_root = work_dir / "dummy_toolchain"
    stub_bin = stub_root / "bin"
    stub_bin.mkdir(parents=True, exist_ok=True)
    stub_lean = stub_bin / "lean"
    stub_lc = stub_bin / "leanchecker"

    stub_lc.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    os.chmod(stub_lc, 0o755)

    for variant_name, exit_code in (("noop_exit0", 0), ("fail_exit1", 1)):
        stub_lean.write_text(
            "#!/bin/sh\n"
            'if [ "$1" = "--version" ]; then\n'
            f'  echo "Lean (version {RECOMMENDED_LEAN_SEMVER}, x86_64-unknown-linux-gnu, commit {RECOMMENDED_LEAN_COMMIT}, Release)"\n'
            "  exit 0\n"
            "fi\n"
            'if [ "$1" = "--print-prefix" ]; then\n'
            f'  echo "{stub_root.as_posix()}"\n'
            "  exit 0\n"
            "fi\n"
            f"exit {exit_code}\n",
            encoding="utf-8",
        )
        os.chmod(stub_lean, 0o755)
        out_json = work_dir / f"stub_selftest_{variant_name}.json"
        proc = subprocess.run(
            [
                sys.executable,
                str(Path(__file__).resolve()),
                "selftest",
                "--lean-bin",
                str(stub_lean),
                "--output",
                str(out_json),
            ],
            capture_output=True,
            text=True,
        )
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        if (
            proc.returncode != 1
            or "TOOLCHAIN_COMPILATION_OUTPUT_MISSING" not in (proc.stderr or "")
            or "Traceback" in combined
            or "FileNotFoundError" in combined
        ):
            return False, f"{variant_name}_rc={proc.returncode}"
    return True, "TOOLCHAIN_COMPILATION_OUTPUT_MISSING (rc=1, tracebacks=0)"


def run_smoke_no_lean(output_path: str | None = None, as_json: bool = False) -> int:
    t0 = time.monotonic()
    checks: list[dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="lean4_audit_smoke_nolean_") as tmpd:
        work = Path(tmpd)

        # 1. Pure-Python .olean v2 header & compacted-region import parser (valid + corrupt rejection)
        valid_olean = work / "Synthetic.olean"
        valid_olean.write_bytes(_build_synthetic_olean_v2_sample())
        ver, sha, imps, _ = parse_olean_header_and_imports(valid_olean)

        bad_olean = work / "Corrupt.olean"
        bad_olean.write_bytes(b"not_an_olean_header")
        bad_caught = False
        try:
            parse_olean_header_and_imports(bad_olean)
        except AuditToolError as exc:
            bad_caught = exc.code == "INVALID_OLEAN_ARTIFACT"

        c1_ok = (
            ver == RECOMMENDED_LEAN_SEMVER
            and sha == RECOMMENDED_LEAN_COMMIT
            and imps == ["Init.Prelude"]
            and bad_caught
        )
        checks.append(
            {
                "id": "pure_python_olean_v2_header_and_import_parser",
                "passed": c1_ok,
                "detail": f"parsed version={ver}, imports={imps}, corrupt_rejected={bad_caught}",
            }
        )

        # 2. Pre-toolchain isolation-flag mutual exclusion gate
        rc_iso1, cert_iso1 = execute_audit(
            modules=["SmokeModule"],
            roots=[],
            search_paths=[str(work)],
            allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
            trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
            constructive_budget=False,
            constructive_limits={},
            pin_signatures_path=None,
            verify_signatures_path=None,
            require_isolated_ack=True,
            isolated_container_ack=False,
            allow_unisolated_trusted_local=True,
            run_leanchecker=False,
            leanchecker_bin_arg=None,
            output_json_path=work / "iso1.json",
            output_md_path=None,
            quiet_isolation_banner=True,
        )
        rc_iso2, cert_iso2 = execute_audit(
            modules=["SmokeModule"],
            roots=[],
            search_paths=[str(work)],
            allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
            trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
            constructive_budget=False,
            constructive_limits={},
            pin_signatures_path=None,
            verify_signatures_path=None,
            require_isolated_ack=False,
            isolated_container_ack=True,
            allow_unisolated_trusted_local=True,
            run_leanchecker=False,
            leanchecker_bin_arg=None,
            output_json_path=work / "iso2.json",
            output_md_path=None,
            quiet_isolation_banner=True,
        )
        codes1 = [v["code"] for v in cert_iso1["violations"]]
        codes2 = [v["code"] for v in cert_iso2["violations"]]
        c2_ok = (
            rc_iso1 == 1
            and codes1 == ["UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED"]
            and rc_iso2 == 1
            and codes2 == ["UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED"]
        )
        checks.append(
            {
                "id": "pre_initializer_isolation_flag_mutex_gate",
                "passed": c2_ok,
                "detail": f"codes={codes1}",
            }
        )

        # 3. Protected output-path suffix & collision guard
        rc_out, cert_out = execute_audit(
            modules=["SmokeModule"],
            roots=[],
            search_paths=[str(work)],
            allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
            trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
            constructive_budget=False,
            constructive_limits={},
            pin_signatures_path=None,
            verify_signatures_path=None,
            isolated_container_ack=True,
            run_leanchecker=False,
            leanchecker_bin_arg=None,
            output_json_path=work / "Collision.olean",
            output_md_path=None,
            quiet_isolation_banner=True,
        )
        codes_out = [v["code"] for v in cert_out["violations"]]
        c3_ok = rc_out == 1 and codes_out == ["UNSAFE_OUTPUT_PATH"] and not (work / "Collision.olean").exists()
        checks.append(
            {
                "id": "protected_output_suffix_and_collision_guard",
                "passed": c3_ok,
                "detail": f"codes={codes_out}",
            }
        )

        # 4. Dummy `--lean-bin` stub check (`selftest` fails closed without FileNotFoundError traceback)
        c4_ok, c4_detail = _verify_dummy_lean_bin_selftest_rejected(work)
        checks.append(
            {
                "id": "selftest_dummy_lean_bin_stub_fail_closed",
                "passed": c4_ok,
                "detail": c4_detail,
            }
        )

        # 5. Default `--output-json` / `--output-md` anchor to caller CWD (never SCRIPT_DIR)
        caller_cwd = work / "caller_cwd"
        caller_cwd.mkdir()
        script_cert = SCRIPT_DIR / DEFAULT_OUTPUT_JSON_NAME
        script_md = SCRIPT_DIR / DEFAULT_OUTPUT_MD_NAME
        had_script_cert_before = _safe_is_file(script_cert)
        had_script_md_before = _safe_is_file(script_md)
        proc_cwd = subprocess.run(
            [
                sys.executable,
                str(Path(__file__).resolve()),
                "audit",
                "--module",
                "SmokeCwdModule",
                "--require-isolated-ack",
                "--allow-unisolated-trusted-local",
            ],
            cwd=str(caller_cwd),
            capture_output=True,
            text=True,
        )
        c5_ok = (
            proc_cwd.returncode == 1
            and _safe_is_file(caller_cwd / DEFAULT_OUTPUT_JSON_NAME)
            and _safe_is_file(caller_cwd / DEFAULT_OUTPUT_MD_NAME)
            and (_safe_is_file(script_cert) == had_script_cert_before)
            and (_safe_is_file(script_md) == had_script_md_before)
        )
        checks.append(
            {
                "id": "default_audit_outputs_use_caller_cwd_not_script_dir",
                "passed": c5_ok,
                "detail": "emitted ./audit_certificate.json and ./audit_summary.md in caller CWD (SCRIPT_DIR untouched)",
            }
        )

    # 6. Pre-publication release hygiene, exact manifest bijection, & zero-.olean verifier
    hyg_ok, hyg_detail = _run_embedded_hygiene_checks()
    checks.append(
        {
            "id": "release_hygiene_and_zero_olean_gate",
            "passed": hyg_ok,
            "detail": (
                f"selftest={hyg_detail.get('selftest_status')} ({hyg_detail.get('selftest_cases')}), "
                f"tool_dir={hyg_detail.get('tool_dir_status')} ({hyg_detail.get('tool_dir_files_scanned')} files, "
                f"manifest_verified={hyg_detail.get('tool_dir_manifest_verified')})"
            ),
        }
    )

    all_ok = all(c["passed"] for c in checks)
    report = {
        "schema_version": CERT_SCHEMA_VERSION,
        "tool": "lean4-spec-and-axiom-audit",
        "tool_version": TOOL_VERSION,
        "mode": "smoke_no_lean_pure_python_6",
        "lean_required": False,
        "recommended_lean_toolchain": f"leanprover/lean4:v{RECOMMENDED_LEAN_SEMVER} ({RECOMMENDED_LEAN_COMMIT})",
        "overall_status": "PASS" if all_ok else "FAIL",
        "check_count": len(checks),
        "passed_checks": sum(1 for c in checks if c["passed"]),
        "elapsed_seconds": round(time.monotonic() - t0, 3),
        "checks": checks,
    }
    if output_path:
        out_p = Path(output_path)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    if as_json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"[lean4-audit] smoke-no-lean (v{TOOL_VERSION}, pure Python, no Lean required): "
            f"{report['overall_status']} ({report['passed_checks']}/{report['check_count']})"
        )
        for c in checks:
            tag = "PASS" if c["passed"] else "FAIL"
            print(f"  [{tag}] {c['id']}: {c['detail']}")
        print(
            f"  [INFO] Full `.olean` audits and `selftest` require Lean {RECOMMENDED_LEAN_SEMVER} "
            f"(commit {RECOMMENDED_LEAN_COMMIT}) + sibling `leanchecker` (`python3 lean4_audit.py check-env`)."
        )
    return 0 if all_ok else 1


def run_check_env(args: argparse.Namespace) -> int:
    req_ver = getattr(args, "require_lean_version", None)
    need_lc = not bool(getattr(args, "no_require_leanchecker", False))
    as_json = bool(getattr(args, "json", False))

    try:
        lean_bin, _, lean_ver, lean_was_explicit, resolved_via = resolve_pinned_lean_bin(args.lean_bin)
        if req_ver:
            check_required_lean_version(lean_ver, req_ver)
        lc_bin: Path | None = None
        if need_lc:
            lc_bin = resolve_pinned_leanchecker_bin(
                lean_bin,
                args.leanchecker_bin,
                lean_was_explicit=lean_was_explicit,
                version_was_pinned=bool(req_ver),
            )
    except AuditToolError as exc:
        payload = {
            "tool": "lean4-spec-and-axiom-audit",
            "tool_version": TOOL_VERSION,
            "mode": "check_env",
            "status": "FAIL",
            "error_code": exc.code,
            "message": exc.message,
            "recommended_lean_semver": RECOMMENDED_LEAN_SEMVER,
            "recommended_lean_commit": RECOMMENDED_LEAN_COMMIT,
            "leanchecker_usage_note": (
                "Upstream `leanchecker` requires a <ModuleName> argument (e.g. `leanchecker --fresh MyMod`) "
                "and blocks if invoked with `--help` or zero arguments."
            ),
        }
        if as_json:
            print(json.dumps(payload, indent=2))
        else:
            print(f"[lean4-audit] check-env: FAIL [{exc.code}]: {exc.message}", file=sys.stderr)
            print(
                f"  Prerequisite: Lean {RECOMMENDED_LEAN_SEMVER} (commit {RECOMMENDED_LEAN_COMMIT}) "
                "+ sibling `leanchecker` in the same `bin/` directory.",
                file=sys.stderr,
            )
            print(
                "  Tip: Run `python3 lean4_audit.py --smoke-no-lean` to verify pure-Python parser/isolation/hygiene gates without Lean.",
                file=sys.stderr,
            )
        return 1

    matches_recommended = (
        f"version {RECOMMENDED_LEAN_SEMVER}" in lean_ver and RECOMMENDED_LEAN_COMMIT in lean_ver
    )
    payload = {
        "tool": "lean4-spec-and-axiom-audit",
        "tool_version": TOOL_VERSION,
        "mode": "check_env",
        "status": "READY",
        "lean_version": lean_ver,
        "lean_resolved_via": resolved_via,
        "lean_bin_name": lean_bin.name,
        "lean_bin_sha256": sha256_file(lean_bin),
        "leanchecker_checked": need_lc,
        "leanchecker_bin_name": lc_bin.name if lc_bin is not None else "",
        "leanchecker_bin_sha256": sha256_file(lc_bin) if lc_bin is not None else "",
        "sibling_directory_verified": (
            lean_bin.resolve().parent == lc_bin.resolve().parent if lc_bin is not None else False
        ),
        "matches_recommended_4_34_1_commit": matches_recommended,
        "leanchecker_usage_note": (
            "Upstream `leanchecker` requires an explicit <ModuleName> argument and must not be invoked with `--help` or zero arguments."
        ),
    }
    if as_json:
        print(json.dumps(payload, indent=2))
    else:
        print(
            f"[lean4-audit] check-env: READY (resolved_via={resolved_via}, "
            f"lean={lean_ver}, sibling_leanchecker={'OK' if lc_bin else 'SKIPPED'}, "
            f"matches_4.34.1_pin={matches_recommended})"
        )
    return 0


def run_selftest(args: argparse.Namespace) -> int:
    lean_bin, _, lean_ver, lean_was_explicit, resolved_via = resolve_pinned_lean_bin(args.lean_bin)
    lc_bin = resolve_pinned_leanchecker_bin(
        lean_bin,
        args.leanchecker_bin,
        lean_was_explicit=lean_was_explicit,
        version_was_pinned=True,
    )

    t0 = time.monotonic()

    with tempfile.TemporaryDirectory(prefix="lean4_audit_selftest_") as tmpd:
        work = Path(tmpd)

        # 1. Clean constructive theorem + deterministic digest invariance across distinct output dirs
        def case_1_clean_theorem() -> dict[str, Any]:
            d = work / "f1_clean"
            d.mkdir()
            src = d / "CleanTheorem.lean"
            olean = d / "CleanTheorem.olean"
            src.write_text(
                "namespace CleanTheorem\n\n"
                "theorem add_right_zero_twice (n : Nat) : (n + 0) + 0 = n := by\n"
                "  simp [Nat.add_zero]\n\n"
                "end CleanTheorem\n",
                encoding="utf-8",
            )
            c = compile_lean_fixture(lean_bin, src, olean, warning_as_error=True)
            sigs = d / "pinned_signatures.json"
            rc_pin, _ = execute_audit(
                modules=["CleanTheorem"],
                roots=["CleanTheorem.add_right_zero_twice"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=True,
                constructive_limits={
                    "classical_choice_roots": 0,
                    "ultrafilter": 0,
                    "algebraic_closure": 0,
                    "zorn": 0,
                },
                pin_signatures_path=sigs,
                verify_signatures_path=None,
                isolated_container_ack=True,
                run_leanchecker=False,
                leanchecker_bin_arg=str(lc_bin),
                output_json_path=d / "cert_pin.json",
                output_md_path=d / "summary_pin.md",
                quiet_isolation_banner=True,
            )
            if rc_pin != 0 or not _safe_is_file(sigs):
                raise AuditToolError(
                    "TOOLCHAIN_COMPILATION_OUTPUT_MISSING",
                    f"Selftest baseline signature pinning failed to emit `{sigs.name}` (rc={rc_pin}).",
                )
            rc_a, cert_a = execute_audit(
                modules=["CleanTheorem"],
                roots=["CleanTheorem.add_right_zero_twice"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=True,
                constructive_limits={
                    "classical_choice_roots": 0,
                    "ultrafilter": 0,
                    "algebraic_closure": 0,
                    "zorn": 0,
                },
                pin_signatures_path=None,
                verify_signatures_path=sigs,
                isolated_container_ack=True,
                run_leanchecker=True,
                leanchecker_bin_arg=str(lc_bin),
                output_json_path=d / "out_a" / "cert.json",
                output_md_path=d / "out_a" / "summary.md",
                quiet_isolation_banner=True,
            )
            rc_b, cert_b = execute_audit(
                modules=["CleanTheorem"],
                roots=["CleanTheorem.add_right_zero_twice"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=True,
                constructive_limits={
                    "classical_choice_roots": 0,
                    "ultrafilter": 0,
                    "algebraic_closure": 0,
                    "zorn": 0,
                },
                pin_signatures_path=None,
                verify_signatures_path=sigs,
                isolated_container_ack=True,
                run_leanchecker=False,
                leanchecker_bin_arg=str(lc_bin),
                output_json_path=d / "out_b_no_lc" / "cert.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            rc_b2, cert_b2 = execute_audit(
                modules=["CleanTheorem"],
                roots=["CleanTheorem.add_right_zero_twice"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=True,
                constructive_limits={
                    "classical_choice_roots": 0,
                    "ultrafilter": 0,
                    "algebraic_closure": 0,
                    "zorn": 0,
                },
                pin_signatures_path=None,
                verify_signatures_path=sigs,
                isolated_container_ack=True,
                run_leanchecker=False,
                leanchecker_bin_arg=str(lc_bin),
                output_json_path=d / "out_c_no_lc" / "cert.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes = [v["code"] for v in cert_a["violations"]]
            ok = (
                c.returncode == 0
                and rc_pin == 0
                and rc_a == 0
                and rc_b == 0
                and rc_b2 == 0
                and codes == []
                and cert_a["leanchecker"]["status"] == "PASS"
                and cert_a["signature_verification"]["status"] == "PASS"
                and cert_a["closure_summary"]["pre_post_toctou_verified"] is True
                and cert_b["certificate_content_sha256"] == cert_b2["certificate_content_sha256"]
            )
            return {
                "id": "clean_theorem",
                "expected_gate_rc": 0,
                "expected_violation_codes": [],
                "compiler_rc": c.returncode,
                "leanchecker_status": cert_a["leanchecker"]["status"],
                "actual_gate_rc": rc_a,
                "detected_violation_codes": codes,
                "deterministic_digest_verified": (
                    cert_b["certificate_content_sha256"] == cert_b2["certificate_content_sha256"]
                ),
                "assertion_passed": ok,
            }

        # 2. Single fault: hidden `sorry` in private helper ONLY
        def case_2_hidden_sorry_only() -> dict[str, Any]:
            d = work / "f2_sorry"
            d.mkdir()
            src = d / "HiddenSorryOnly.lean"
            olean = d / "HiddenSorryOnly.olean"
            src.write_text(
                "namespace HiddenSorryOnly\n\n"
                "private theorem unproved_helper (n : Nat) : n + 1 = n := by\n"
                "  sorry\n\n"
                "theorem headline_result (n : Nat) : n + 1 = n :=\n"
                "  unproved_helper n\n\n"
                "end HiddenSorryOnly\n",
                encoding="utf-8",
            )
            c = compile_lean_fixture(lean_bin, src, olean, warning_as_error=False)
            rc, cert = execute_audit(
                modules=["HiddenSorryOnly"],
                roots=["HiddenSorryOnly.headline_result"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=True,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=None,
                isolated_container_ack=True,
                run_leanchecker=True,
                leanchecker_bin_arg=str(lc_bin),
                output_json_path=d / "cert.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes = [v["code"] for v in cert["violations"]]
            ok = (
                c.returncode == 0
                and cert["leanchecker"]["status"] == "PASS"
                and rc == 1
                and codes == ["SORRY_AXIOM"]
            )
            return {
                "id": "hidden_sorry_only",
                "expected_gate_rc": 1,
                "expected_violation_codes": ["SORRY_AXIOM"],
                "compiler_rc": c.returncode,
                "leanchecker_status": cert["leanchecker"]["status"],
                "actual_gate_rc": rc,
                "detected_violation_codes": codes,
                "assertion_passed": ok,
            }

        # 3. Single fault: custom `axiom` ONLY
        def case_3_custom_axiom_only() -> dict[str, Any]:
            d = work / "f3_custom_axiom"
            d.mkdir()
            src = d / "CustomAxiomOnly.lean"
            olean = d / "CustomAxiomOnly.olean"
            src.write_text(
                "namespace CustomAxiomOnly\n\n"
                "axiom undisclosed_bound : ∀ n : Nat, n ≤ n + 1\n\n"
                "theorem main_thm (n : Nat) : n ≤ n + 1 :=\n"
                "  undisclosed_bound n\n\n"
                "end CustomAxiomOnly\n",
                encoding="utf-8",
            )
            c = compile_lean_fixture(lean_bin, src, olean, warning_as_error=True)
            rc, cert = execute_audit(
                modules=["CustomAxiomOnly"],
                roots=["CustomAxiomOnly.main_thm"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=True,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=None,
                isolated_container_ack=True,
                run_leanchecker=True,
                leanchecker_bin_arg=str(lc_bin),
                output_json_path=d / "cert.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes = [v["code"] for v in cert["violations"]]
            ok = (
                c.returncode == 0
                and cert["leanchecker"]["status"] == "PASS"
                and rc == 1
                and codes == ["CUSTOM_AXIOM"]
            )
            return {
                "id": "custom_axiom_only",
                "expected_gate_rc": 1,
                "expected_violation_codes": ["CUSTOM_AXIOM"],
                "compiler_rc": c.returncode,
                "leanchecker_status": cert["leanchecker"]["status"],
                "actual_gate_rc": rc,
                "detected_violation_codes": codes,
                "assertion_passed": ok,
            }

        # 4. Single fault: `by native_decide` compiler-trust bypass ONLY
        def case_4_native_decide_only() -> dict[str, Any]:
            d = work / "f4_native_decide"
            d.mkdir()
            src = d / "NativeDecideOnly.lean"
            olean = d / "NativeDecideOnly.olean"
            src.write_text(
                "namespace NativeDecideOnly\n\n"
                "theorem main_thm : (2 + 2 == 4) = true := by\n"
                "  native_decide\n\n"
                "end NativeDecideOnly\n",
                encoding="utf-8",
            )
            c = compile_lean_fixture(lean_bin, src, olean, warning_as_error=True)
            rc, cert = execute_audit(
                modules=["NativeDecideOnly"],
                roots=["NativeDecideOnly.main_thm"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=True,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=None,
                isolated_container_ack=True,
                run_leanchecker=True,
                leanchecker_bin_arg=str(lc_bin),
                output_json_path=d / "cert.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes = [v["code"] for v in cert["violations"]]
            ok = (
                c.returncode == 0
                and cert["leanchecker"]["status"] == "PASS"
                and rc == 1
                and codes == ["COMPILER_TRUST_BYPASS"]
            )
            return {
                "id": "native_decide_only",
                "expected_gate_rc": 1,
                "expected_violation_codes": ["COMPILER_TRUST_BYPASS"],
                "compiler_rc": c.returncode,
                "leanchecker_status": cert["leanchecker"]["status"],
                "actual_gate_rc": rc,
                "detected_violation_codes": codes,
                "assertion_passed": ok,
            }

        # 5. Single fault: `@[implemented_by]` override in reachable cone ONLY
        def case_5_implemented_by_override_only() -> dict[str, Any]:
            d = work / "f5_impl_by"
            d.mkdir()
            src = d / "ImplByOverrideOnly.lean"
            olean = d / "ImplByOverrideOnly.olean"
            src.write_text(
                "namespace ImplByOverrideOnly\n\n"
                "def fastFn (n : Nat) : Nat := n\n\n"
                "@[implemented_by fastFn]\n"
                "def specFn (n : Nat) : Nat := n\n\n"
                "theorem main_thm (n : Nat) : specFn n = n := rfl\n\n"
                "end ImplByOverrideOnly\n",
                encoding="utf-8",
            )
            c = compile_lean_fixture(lean_bin, src, olean, warning_as_error=True)
            rc, cert = execute_audit(
                modules=["ImplByOverrideOnly"],
                roots=["ImplByOverrideOnly.main_thm"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=True,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=None,
                isolated_container_ack=True,
                run_leanchecker=True,
                leanchecker_bin_arg=str(lc_bin),
                output_json_path=d / "cert.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes = [v["code"] for v in cert["violations"]]
            ok = (
                c.returncode == 0
                and cert["leanchecker"]["status"] == "PASS"
                and rc == 1
                and codes == ["IMPLEMENTED_BY_OVERRIDE_IN_CONE"]
            )
            return {
                "id": "implemented_by_override_only",
                "expected_gate_rc": 1,
                "expected_violation_codes": ["IMPLEMENTED_BY_OVERRIDE_IN_CONE"],
                "compiler_rc": c.returncode,
                "leanchecker_status": cert["leanchecker"]["status"],
                "actual_gate_rc": rc,
                "detected_violation_codes": codes,
                "assertion_passed": ok,
            }

        # 6. Single fault: root theorem statement weakened ONLY (read-only baseline preserved)
        def case_6_root_statement_mutation_only() -> dict[str, Any]:
            d = work / "f6_root_mut"
            d.mkdir()
            src = d / "RootMutationOnly.lean"
            olean = d / "RootMutationOnly.olean"
            sigs = d / "pinned_signatures.json"

            src.write_text(
                "namespace RootMutationOnly\n\n"
                "theorem main_security_theorem (n : Nat) : n < n + 1 :=\n"
                "  Nat.lt_succ_self n\n\n"
                "end RootMutationOnly\n",
                encoding="utf-8",
            )
            c_base = compile_lean_fixture(lean_bin, src, olean, warning_as_error=True)
            rc_pin, _ = execute_audit(
                modules=["RootMutationOnly"],
                roots=["RootMutationOnly.main_security_theorem"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=True,
                constructive_limits={},
                pin_signatures_path=sigs,
                verify_signatures_path=None,
                isolated_container_ack=True,
                run_leanchecker=False,
                leanchecker_bin_arg=str(lc_bin),
                output_json_path=d / "cert_base.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            if rc_pin != 0 or not _safe_is_file(sigs):
                raise AuditToolError(
                    "TOOLCHAIN_COMPILATION_OUTPUT_MISSING",
                    f"Selftest root-mutation baseline pinning failed to emit `{sigs.name}` (rc={rc_pin}).",
                )
            pin_sha_before = sha256_file(sigs)

            src.write_text(
                "namespace RootMutationOnly\n\n"
                "theorem main_security_theorem : True → True :=\n"
                "  fun h => h\n\n"
                "end RootMutationOnly\n",
                encoding="utf-8",
            )
            c_mut = compile_lean_fixture(lean_bin, src, olean, warning_as_error=True)
            rc_mut, cert_mut = execute_audit(
                modules=["RootMutationOnly"],
                roots=["RootMutationOnly.main_security_theorem"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=True,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=sigs,
                isolated_container_ack=True,
                run_leanchecker=True,
                leanchecker_bin_arg=str(lc_bin),
                output_json_path=d / "cert_mut.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            pin_sha_after = sha256_file(sigs)
            codes = [v["code"] for v in cert_mut["violations"]]
            ok = (
                c_base.returncode == 0
                and rc_pin == 0
                and c_mut.returncode == 0
                and cert_mut["leanchecker"]["status"] == "PASS"
                and pin_sha_before == pin_sha_after
                and rc_mut == 1
                and codes == ["SIGNATURE_MUTATION_OR_SPEC_GAMING"]
            )
            return {
                "id": "root_statement_mutation_only",
                "expected_gate_rc": 1,
                "expected_violation_codes": ["SIGNATURE_MUTATION_OR_SPEC_GAMING"],
                "compiler_rc": c_mut.returncode,
                "leanchecker_status": cert_mut["leanchecker"]["status"],
                "actual_gate_rc": rc_mut,
                "detected_violation_codes": codes,
                "baseline_immutable_verified": (pin_sha_before == pin_sha_after),
                "assertion_passed": ok,
            }

        # 7. Single fault: imported helper in `SpecDefs.lean` weakened while `Main.lean` is byte-identical!
        def case_7_imported_helper_spec_mutation_only() -> dict[str, Any]:
            d = work / "f7_imported_helper_mut"
            d.mkdir()
            spec_src = d / "SpecDefs.lean"
            spec_olean = d / "SpecDefs.olean"
            main_src = d / "Main.lean"
            main_olean = d / "Main.olean"
            sigs = d / "pinned_signatures.json"

            spec_src.write_text(
                "namespace SpecDefs\n\n"
                "def SecurityFloor (n : Nat) : Prop := 0 < n + 1\n\n"
                "theorem prove_floor (n : Nat) : SecurityFloor n :=\n"
                "  Nat.zero_lt_succ n\n\n"
                "end SpecDefs\n",
                encoding="utf-8",
            )
            main_src.write_text(
                "import SpecDefs\n\n"
                "namespace Main\n\n"
                "theorem main_protocol_theorem (n : Nat) : SpecDefs.SecurityFloor n :=\n"
                "  SpecDefs.prove_floor n\n\n"
                "end Main\n",
                encoding="utf-8",
            )
            main_sha_before = sha256_file(main_src)

            cs1 = compile_lean_fixture(lean_bin, spec_src, spec_olean, warning_as_error=True)
            cm1 = compile_lean_fixture(lean_bin, main_src, main_olean, warning_as_error=True)
            rc_pin, _ = execute_audit(
                modules=["Main"],
                roots=["Main.main_protocol_theorem"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=True,
                constructive_limits={},
                pin_signatures_path=sigs,
                verify_signatures_path=None,
                isolated_container_ack=True,
                run_leanchecker=False,
                leanchecker_bin_arg=str(lc_bin),
                output_json_path=d / "cert_base.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            if rc_pin != 0 or not _safe_is_file(sigs):
                raise AuditToolError(
                    "TOOLCHAIN_COMPILATION_OUTPUT_MISSING",
                    f"Selftest helper-mutation baseline pinning failed to emit `{sigs.name}` (rc={rc_pin}).",
                )

            spec_src.write_text(
                "namespace SpecDefs\n\n"
                "def SecurityFloor (_ : Nat) : Prop := True\n\n"
                "theorem prove_floor (n : Nat) : SecurityFloor n :=\n"
                "  True.intro\n\n"
                "end SpecDefs\n",
                encoding="utf-8",
            )
            main_sha_after = sha256_file(main_src)
            cs2 = compile_lean_fixture(lean_bin, spec_src, spec_olean, warning_as_error=True)
            cm2 = compile_lean_fixture(lean_bin, main_src, main_olean, warning_as_error=True)

            rc_mut, cert_mut = execute_audit(
                modules=["Main"],
                roots=["Main.main_protocol_theorem"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=True,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=sigs,
                isolated_container_ack=True,
                run_leanchecker=True,
                leanchecker_bin_arg=str(lc_bin),
                output_json_path=d / "cert_mut.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes = [v["code"] for v in cert_mut["violations"]]
            mismatches = cert_mut["signature_verification"]["mismatches"]
            caught_specdefs = any("SpecDefs.SecurityFloor" in m["reason"] for m in mismatches)
            ok = (
                cs1.returncode == 0
                and cm1.returncode == 0
                and rc_pin == 0
                and cs2.returncode == 0
                and cm2.returncode == 0
                and main_sha_before == main_sha_after
                and cert_mut["leanchecker"]["status"] == "PASS"
                and rc_mut == 1
                and codes == ["SIGNATURE_MUTATION_OR_SPEC_GAMING"]
                and caught_specdefs
            )
            return {
                "id": "imported_helper_spec_mutation_only",
                "expected_gate_rc": 1,
                "expected_violation_codes": ["SIGNATURE_MUTATION_OR_SPEC_GAMING"],
                "compiler_rc": cm2.returncode,
                "leanchecker_status": cert_mut["leanchecker"]["status"],
                "actual_gate_rc": rc_mut,
                "detected_violation_codes": codes,
                "main_lean_byte_identical": (main_sha_before == main_sha_after),
                "caught_imported_helper": caught_specdefs,
                "assertion_passed": ok,
            }

        # 8. Single fault: empty manifest, unexpected extra root, or tampered digest -> `INVALID_SIGNATURE_MANIFEST`
        def case_8_empty_or_extra_root_manifest_rejected() -> dict[str, Any]:
            d = work / "f8_manifest_guard"
            d.mkdir()
            src = d / "ManifestGuard.lean"
            olean = d / "ManifestGuard.olean"
            src.write_text(
                "namespace ManifestGuard\n\n"
                "theorem thm_a (n : Nat) : n = n := rfl\n\n"
                "theorem thm_b (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
                "end ManifestGuard\n",
                encoding="utf-8",
            )
            c = compile_lean_fixture(lean_bin, src, olean, warning_as_error=True)

            sigs_one = d / "pinned_one_root.json"
            rc_pin, _ = execute_audit(
                modules=["ManifestGuard"],
                roots=["ManifestGuard.thm_a"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=False,
                constructive_limits={},
                pin_signatures_path=sigs_one,
                verify_signatures_path=None,
                isolated_container_ack=True,
                run_leanchecker=False,
                leanchecker_bin_arg=None,
                output_json_path=d / "cert_pin.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            if rc_pin != 0 or not _safe_is_file(sigs_one):
                raise AuditToolError(
                    "TOOLCHAIN_COMPILATION_OUTPUT_MISSING",
                    f"Selftest manifest-guard baseline pinning failed to emit `{sigs_one.name}` (rc={rc_pin}).",
                )

            base_doc = json.loads(sigs_one.read_text(encoding="utf-8"))
            empty_doc = dict(base_doc)
            empty_doc["signatures"] = []
            empty_doc["signature_count"] = 0
            empty_doc["content_sha256"] = compute_signature_manifest_digest(empty_doc)
            sigs_empty = d / "pinned_empty.json"
            sigs_empty.write_text(json.dumps(empty_doc, indent=2) + "\n", encoding="utf-8")

            rc_empty, cert_empty = execute_audit(
                modules=["ManifestGuard"],
                roots=["ManifestGuard.thm_a"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=False,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=sigs_empty,
                isolated_container_ack=True,
                run_leanchecker=False,
                leanchecker_bin_arg=None,
                output_json_path=d / "cert_empty.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes_empty = [v["code"] for v in cert_empty["violations"]]

            rc_extra, cert_extra = execute_audit(
                modules=["ManifestGuard"],
                roots=[],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=False,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=sigs_one,
                allow_extra_roots=False,
                isolated_container_ack=True,
                run_leanchecker=False,
                leanchecker_bin_arg=None,
                output_json_path=d / "cert_extra.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes_extra = [v["code"] for v in cert_extra["violations"]]

            tampered_doc = dict(base_doc)
            tampered_doc["content_sha256"] = "0" * 64
            sigs_tampered = d / "pinned_tampered.json"
            sigs_tampered.write_text(json.dumps(tampered_doc, indent=2) + "\n", encoding="utf-8")
            rc_tamp, cert_tamp = execute_audit(
                modules=["ManifestGuard"],
                roots=["ManifestGuard.thm_a"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=False,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=sigs_tampered,
                isolated_container_ack=True,
                run_leanchecker=False,
                leanchecker_bin_arg=None,
                output_json_path=d / "cert_tamp.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes_tamp = [v["code"] for v in cert_tamp["violations"]]

            proc_mutex = subprocess.run(
                [
                    sys.executable,
                    str(Path(__file__).resolve()),
                    "audit",
                    "--module",
                    "ManifestGuard",
                    "--lean-path",
                    str(d),
                    "--pin-signatures",
                    str(d / "new_pin.json"),
                    "--verify-signatures",
                    str(sigs_one),
                ],
                capture_output=True,
                text=True,
            )

            ok = (
                c.returncode == 0
                and rc_pin == 0
                and rc_empty == 1
                and codes_empty == ["INVALID_SIGNATURE_MANIFEST"]
                and rc_extra == 1
                and codes_extra == ["INVALID_SIGNATURE_MANIFEST"]
                and rc_tamp == 1
                and codes_tamp == ["INVALID_SIGNATURE_MANIFEST"]
                and proc_mutex.returncode == 2
            )
            return {
                "id": "empty_or_extra_root_manifest_rejected",
                "expected_gate_rc": 1,
                "expected_violation_codes": ["INVALID_SIGNATURE_MANIFEST"],
                "compiler_rc": c.returncode,
                "leanchecker_status": "SKIPPED",
                "actual_gate_rc": rc_extra,
                "detected_violation_codes": codes_extra,
                "subchecks": {
                    "empty_manifest_codes": codes_empty,
                    "extra_root_codes": codes_extra,
                    "tampered_digest_codes": codes_tamp,
                    "pin_verify_mutex_rc": proc_mutex.returncode,
                },
                "assertion_passed": ok,
            }

        # 9. Single fault: toolchain version mismatch & missing `leanchecker` (zero silent fallback)
        def case_9_toolchain_or_missing_leanchecker_rejected() -> dict[str, Any]:
            d = work / "f9_toolchain_guard"
            d.mkdir()
            src = d / "ToolchainGuard.lean"
            olean = d / "ToolchainGuard.olean"
            src.write_text(
                "namespace ToolchainGuard\n\n"
                "theorem clean_id (n : Nat) : n = n := rfl\n\n"
                "end ToolchainGuard\n",
                encoding="utf-8",
            )
            c = compile_lean_fixture(lean_bin, src, olean, warning_as_error=True)

            rc_ver, cert_ver = execute_audit(
                modules=["ToolchainGuard"],
                roots=["ToolchainGuard.clean_id"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                require_lean_version="99.99.99-nonexistent",
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=False,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=None,
                isolated_container_ack=True,
                run_leanchecker=False,
                leanchecker_bin_arg=None,
                output_json_path=d / "cert_ver.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes_ver = [v["code"] for v in cert_ver["violations"]]

            rc_lc, cert_lc = execute_audit(
                modules=["ToolchainGuard"],
                roots=["ToolchainGuard.clean_id"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=False,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=None,
                isolated_container_ack=True,
                run_leanchecker=True,
                leanchecker_bin_arg=str(d / "missing_leanchecker_binary"),
                output_json_path=d / "cert_lc.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes_lc = [v["code"] for v in cert_lc["violations"]]

            # Default refusal (no --require-isolated-ack needed!) when no attestation/opt-out is supplied
            rc_iso, cert_iso = execute_audit(
                modules=["ToolchainGuard"],
                roots=["ToolchainGuard.clean_id"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=False,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=None,
                require_isolated_ack=False,
                isolated_container_ack=False,
                allow_unisolated_trusted_local=False,
                run_leanchecker=False,
                leanchecker_bin_arg=None,
                output_json_path=d / "cert_iso.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes_iso = [v["code"] for v in cert_iso["violations"]]

            # --require-isolated-ack blocks --allow-unisolated-trusted-local
            rc_iso_block, cert_iso_block = execute_audit(
                modules=["ToolchainGuard"],
                roots=["ToolchainGuard.clean_id"],
                search_paths=[str(d)],
                lean_bin=lean_bin,
                allowed_axioms=DEFAULT_ALLOWED_AXIOMS,
                trusted_runtime_prefixes=DEFAULT_TRUSTED_RUNTIME_PREFIXES,
                constructive_budget=False,
                constructive_limits={},
                pin_signatures_path=None,
                verify_signatures_path=None,
                require_isolated_ack=True,
                isolated_container_ack=False,
                allow_unisolated_trusted_local=True,
                run_leanchecker=False,
                leanchecker_bin_arg=None,
                output_json_path=d / "cert_iso_block.json",
                output_md_path=None,
                quiet_isolation_banner=True,
            )
            codes_iso_block = [v["code"] for v in cert_iso_block["violations"]]
            stub_ok, _ = _verify_dummy_lean_bin_selftest_rejected(d)

            ok = (
                c.returncode == 0
                and rc_ver == 1
                and codes_ver == ["TOOLCHAIN_VERSION_MISMATCH"]
                and rc_lc == 1
                and codes_lc == ["LEANCHECKER_REQUIRED_FAILURE"]
                and rc_iso == 1
                and codes_iso == ["UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED"]
                and rc_iso_block == 1
                and codes_iso_block == ["UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED"]
                and stub_ok
            )
            return {
                "id": "toolchain_version_mismatch_or_missing_leanchecker_rejected",
                "expected_gate_rc": 1,
                "expected_violation_codes": ["LEANCHECKER_REQUIRED_FAILURE"],
                "compiler_rc": c.returncode,
                "leanchecker_status": "FAIL_MISSING_BINARY",
                "actual_gate_rc": rc_lc,
                "detected_violation_codes": codes_lc,
                "subchecks": {
                    "toolchain_version_mismatch_codes": codes_ver,
                    "missing_leanchecker_codes": codes_lc,
                    "default_missing_isolation_ack_codes": codes_iso,
                    "require_isolated_ack_blocks_trusted_local_codes": codes_iso_block,
                    "dummy_lean_bin_stub_missing_olean_codes": ["TOOLCHAIN_COMPILATION_OUTPUT_MISSING"],
                },
                "assertion_passed": ok,
            }

        fixture_fns = (
            case_1_clean_theorem,
            case_2_hidden_sorry_only,
            case_3_custom_axiom_only,
            case_4_native_decide_only,
            case_5_implemented_by_override_only,
            case_6_root_statement_mutation_only,
            case_7_imported_helper_spec_mutation_only,
            case_8_empty_or_extra_root_manifest_rejected,
            case_9_toolchain_or_missing_leanchecker_rejected,
        )
        try:
            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
                futs = [pool.submit(fn) for fn in fixture_fns]
                cases_out = [f.result() for f in futs]
        except AuditToolError as exc:
            if args.output:
                try:
                    out_p = Path(args.output)
                    out_p.parent.mkdir(parents=True, exist_ok=True)
                    out_p.write_text(
                        json.dumps(
                            {
                                "schema_version": CERT_SCHEMA_VERSION,
                                "tool": "lean4-spec-and-axiom-audit",
                                "tool_version": TOOL_VERSION,
                                "mode": "selftest_real_lean4_single_fault_9",
                                "overall_status": "FAIL",
                                "error_code": exc.code,
                                "message": exc.message,
                                "elapsed_seconds": round(time.monotonic() - t0, 3),
                            },
                            indent=2,
                        )
                        + "\n",
                        encoding="utf-8",
                    )
                except OSError:
                    pass
            raise

    hyg_ok, hyg_detail = _run_embedded_hygiene_checks()
    all_ok = all(c["assertion_passed"] for c in cases_out) and hyg_ok
    report = {
        "schema_version": CERT_SCHEMA_VERSION,
        "tool": "lean4-spec-and-axiom-audit",
        "tool_version": TOOL_VERSION,
        "mode": "selftest_real_lean4_single_fault_9",
        "lean_version": lean_ver,
        "overall_status": "PASS" if all_ok else "FAIL",
        "fixture_count": len(cases_out),
        "passed_assertions": sum(1 for c in cases_out if c["assertion_passed"]),
        "release_hygiene_gate": hyg_detail,
        "elapsed_seconds": round(time.monotonic() - t0, 3),
        "fixtures": cases_out,
        "runtime_metadata": {
            "lean_resolved_via": resolved_via,
            "lean_bin_name": lean_bin.name,
            "lean_bin_sha256": sha256_file(lean_bin),
            "leanchecker_bin_name": lc_bin.name,
            "leanchecker_bin_sha256": sha256_file(lc_bin),
            "sibling_directory_verified": (lean_bin.resolve().parent == lc_bin.resolve().parent),
        },
    }

    if args.output:
        out_p = Path(args.output)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(
        f"lean4-spec-and-axiom-audit selftest ({lean_ver}): {report['overall_status']} "
        f"({report['passed_assertions']}/{report['fixture_count']})"
    )
    for c in cases_out:
        tag = "PASS" if c["assertion_passed"] else "FAIL"
        print(
            f"  [{tag}] {c['id']}: compiler={c['compiler_rc']}, "
            f"leanchecker={c['leanchecker_status']}, "
            f"gate={c['actual_gate_rc']} (expected {c['expected_gate_rc']}) "
            f"violations={c['detected_violation_codes']}"
        )
    return 0 if all_ok else 1


def build_arg_parser() -> argparse.ArgumentParser:
    epilog = (
        "SECURITY & ISOLATION REQUIREMENT:\n"
        f"  {ISOLATION_SECURITY_NOTICE}\n\n"
        "PRE/POST CLOSURE HASH SCOPE:\n"
        f"  {TOCTOU_SCOPE_NOTICE}\n\n"
        "DIGEST NOTICE:\n"
        f"  {DIGEST_NOTICE}"
    )
    parser = argparse.ArgumentParser(
        prog="lean4_audit.py",
        description=(
            "Kernel-level Lean 4 .olean axiom cross-checker (Lean.collectAxioms vs. ConstantInfo DAG), "
            "compiler-trust & runtime-override detector, pre/post .olean closure TOCTOU verifier, "
            "and read-only pinned-statement AST regression auditor."
        ),
        epilog=epilog,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--version",
        "-V",
        action="version",
        version=f"lean4-spec-and-axiom-audit {TOOL_VERSION}",
    )
    parser.add_argument(
        "--smoke-no-lean",
        action="store_true",
        help=(
            "Run pure-Python self-checks (.olean v2 header parser, isolation-flag mutex gate, "
            "output-path guard, and release-hygiene gate) without requiring a Lean installation."
        ),
    )
    sub = parser.add_subparsers(dest="subcommand")

    def add_audit_flags(p: argparse.ArgumentParser) -> None:
        p.add_argument(
            "--module",
            "-m",
            action="append",
            default=[],
            help="Target compiled Lean module name (repeatable or comma-separated, e.g. MyPkg.Main).",
        )
        p.add_argument(
            "--root",
            "-r",
            action="append",
            default=[],
            help="Target declaration root(s) to audit (repeatable or comma-separated; defaults to all module declarations).",
        )
        p.add_argument(
            "--lean-path",
            default=None,
            help="Colon-separated .olean search paths (uses LEAN_PATH or auto-detects .lake/build/lib/lean if unset).",
        )
        p.add_argument(
            "--lean-bin",
            default=None,
            help="Pinned path to `lean` executable (fails closed without fallback if missing).",
        )
        p.add_argument(
            "--require-lean-version",
            default=None,
            help="Require exact Lean version, semver (e.g. '4.34.1'), or 40-char commit SHA.",
        )
        p.add_argument(
            "--allowed-axioms",
            action="append",
            default=[],
            help="Allowed kernel axioms (default: propext,Classical.choice,Quot.sound). Pass 'none' for strictly axiom-free.",
        )
        p.add_argument(
            "--trusted-runtime-prefixes",
            action="append",
            default=[],
            help="Module root prefixes whose standard runtime extern bindings are disclosed rather than rejected (default: Init,Std,Lean).",
        )
        p.add_argument(
            "--constructive-budget",
            action="store_true",
            help="Report constructive mathematics dependency counts (Classical.choice, Ultrafilter, AlgebraicClosure, zorn).",
        )
        p.add_argument(
            "--constructive-max",
            default=None,
            help="Enforce maximum constructive counts, e.g. classical_choice_roots=0,ultrafilter=0,algebraic_closure=0,zorn=0.",
        )
        sig_group = p.add_mutually_exclusive_group()
        sig_group.add_argument(
            "--pin-signatures",
            default=None,
            help="Write deterministic signature manifest for target theorems to <signatures.json> (mutually exclusive with --verify-signatures).",
        )
        sig_group.add_argument(
            "--verify-signatures",
            default=None,
            help="Read-only verification of target theorems and transitive non-core helpers against <signatures.json> (mutually exclusive with --pin-signatures).",
        )
        p.add_argument(
            "--allow-extra-roots",
            action="store_true",
            help="Permit audited live root declarations beyond the pinned manifest's expected-root set during --verify-signatures.",
        )
        p.add_argument(
            "--allow-toolchain-override",
            action="store_true",
            help="Permit --verify-signatures to proceed across a Lean toolchain version diff (recorded as an unpinned warning).",
        )
        p.add_argument(
            "--require-isolated-ack",
            action="store_true",
            help=(
                "Strict CI/untrusted-intake mode: forbids --allow-unisolated-trusted-local and requires "
                "--isolated-container-ack (or LEAN4_AUDIT_ISOLATED_ACK=1) for any non-stdlib .olean."
            ),
        )
        p.add_argument(
            "--isolated-container-ack",
            action="store_true",
            help=(
                "Operator attestation only (does NOT enforce OS sandboxing): confirm non-stdlib .olean "
                "artifacts were cold-built from source inside an isolated, network-disabled, secret-free container."
            ),
        )
        p.add_argument(
            "--allow-unisolated-trusted-local",
            action="store_true",
            help=(
                "Explicit opt-out permitting non-stdlib .olean loading for trusted first-party local builds "
                "(rejected when --require-isolated-ack is set; never use on untrusted code or pre-supplied binaries)."
            ),
        )
        p.add_argument(
            "--leanchecker",
            action="store_true",
            help="Require independent kernel replay via `leanchecker --fresh` from the exact same toolchain bin/ directory (fails closed if missing or non-zero).",
        )
        p.add_argument(
            "--leanchecker-bin",
            default=None,
            help="Explicit path to `leanchecker` executable (must match --lean-bin toolchain directory unless --require-lean-version is also pinned).",
        )
        p.add_argument(
            "--output-json",
            default=None,
            help=(
                "Output path for deterministic JSON audit certificate "
                "(defaults to ./audit_certificate.json in caller's current working directory; pass '' to disable)."
            ),
        )
        p.add_argument(
            "--output-md",
            default=None,
            help=(
                "Output path for human-readable Markdown audit summary "
                "(defaults to ./audit_summary.md in caller's current working directory; pass '' to disable)."
            ),
        )

    p_audit = sub.add_parser(
        "audit",
        help="Audit compiled Lean 4 .olean modules.",
        epilog=epilog,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    add_audit_flags(p_audit)

    p_self = sub.add_parser(
        "selftest",
        help="Compile and audit 9 isolated single-fault Lean 4 regression fixtures.",
    )
    p_self.add_argument("--lean-bin", default=None, help="Path to `lean` executable.")
    p_self.add_argument("--leanchecker-bin", default=None, help="Path to `leanchecker` executable.")
    p_self.add_argument("--output", default=None, help="Optional JSON output path for selftest report.")

    p_env = sub.add_parser(
        "check-env",
        help="Probe active Lean 4.34.1 + sibling `leanchecker` readiness with actionable non-root diagnostics.",
    )
    p_env.add_argument("--lean-bin", default=None, help="Explicit path to `lean` executable (strict fail-closed).")
    p_env.add_argument("--leanchecker-bin", default=None, help="Explicit path to `leanchecker` executable.")
    p_env.add_argument(
        "--require-lean-version",
        default=None,
        help="Optional required Lean semver (e.g. 4.34.1) or 40-char commit SHA.",
    )
    p_env.add_argument(
        "--no-require-leanchecker",
        action="store_true",
        help="Only check `lean` binary presence/version without requiring sibling `leanchecker`.",
    )
    p_env.add_argument("--json", action="store_true", help="Emit JSON environment diagnostic report.")

    p_smoke = sub.add_parser(
        "smoke-no-lean",
        help="Run pure-Python parser, isolation-gate, output-guard, and release-hygiene checks without Lean.",
    )
    p_smoke.add_argument("--output", default=None, help="Optional JSON output path for smoke report.")
    p_smoke.add_argument("--json", action="store_true", help="Emit JSON smoke report to stdout.")

    return parser


def main(argv: list[str] | None = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    if (
        raw_argv
        and raw_argv[0].startswith("-")
        and raw_argv[0] not in ("-h", "--help", "--version", "-V", "--smoke-no-lean")
    ):
        raw_argv = ["audit"] + raw_argv

    parser = build_arg_parser()
    args = parser.parse_args(raw_argv)

    try:
        if getattr(args, "smoke_no_lean", False):
            return run_smoke_no_lean()

        if args.subcommand == "smoke-no-lean":
            return run_smoke_no_lean(output_path=args.output, as_json=bool(args.json))

        if args.subcommand == "check-env":
            return run_check_env(args)

        if args.subcommand == "selftest":
            return run_selftest(args)
    except AuditToolError as exc:
        mode_lbl = args.subcommand or "smoke-no-lean"
        print(f"[lean4-audit] {mode_lbl} error [{exc.code}]: {exc.message}", file=sys.stderr)
        return 1

    if args.subcommand == "audit":
        if args.pin_signatures and args.verify_signatures:
            print(
                "[lean4-audit] argument error: --pin-signatures and --verify-signatures are mutually exclusive.",
                file=sys.stderr,
            )
            return 2

        modules = parse_csv_or_repeated(args.module)
        if not modules:
            print("[lean4-audit] argument error: at least one --module is required.", file=sys.stderr)
            return 2

        roots = parse_csv_or_repeated(args.root)
        raw_allowed = parse_csv_or_repeated(args.allowed_axioms)
        if not raw_allowed:
            allowed_axioms = list(DEFAULT_ALLOWED_AXIOMS)
        elif raw_allowed == ["none"]:
            allowed_axioms = []
        else:
            allowed_axioms = raw_allowed

        trusted_prefixes = (
            parse_csv_or_repeated(args.trusted_runtime_prefixes)
            or list(DEFAULT_TRUSTED_RUNTIME_PREFIXES)
        )
        search_paths = resolve_search_paths(args.lean_path)
        try:
            c_limits = parse_constructive_limits(args.constructive_max)
        except ValueError as exc:
            print(f"[lean4-audit] argument error: {exc}", file=sys.stderr)
            return 2

        env_iso_ack = os.environ.get("LEAN4_AUDIT_ISOLATED_ACK", "").strip() == "1"
        rc, cert = execute_audit(
            modules=modules,
            roots=roots,
            search_paths=search_paths,
            lean_bin_arg=args.lean_bin,
            require_lean_version=args.require_lean_version,
            allowed_axioms=allowed_axioms,
            trusted_runtime_prefixes=trusted_prefixes,
            constructive_budget=bool(args.constructive_budget),
            constructive_limits=c_limits,
            pin_signatures_path=Path(args.pin_signatures) if args.pin_signatures else None,
            verify_signatures_path=Path(args.verify_signatures) if args.verify_signatures else None,
            allow_extra_roots=bool(args.allow_extra_roots),
            allow_toolchain_override=bool(args.allow_toolchain_override),
            require_isolated_ack=bool(args.require_isolated_ack),
            isolated_container_ack=bool(args.isolated_container_ack or env_iso_ack),
            allow_unisolated_trusted_local=bool(args.allow_unisolated_trusted_local),
            run_leanchecker=bool(args.leanchecker),
            leanchecker_bin_arg=args.leanchecker_bin,
            output_json_path=resolve_default_audit_output_path(args.output_json, DEFAULT_OUTPUT_JSON_NAME),
            output_md_path=resolve_default_audit_output_path(args.output_md, DEFAULT_OUTPUT_MD_NAME),
        )
        print(
            f"[lean4-audit] verdict={cert['verdict']} modules={len(modules)} "
            f"closure_modules={cert.get('closure_summary', {}).get('total_modules_in_closure', 0)} "
            f"reachable_decls={cert.get('counts', {}).get('reachable_kernel_declarations', 0)} "
            f"violations={len(cert.get('violations', []))}"
        )
        for w in cert.get("warnings", []):
            print(f"  * WARNING: {w}", file=sys.stderr)
        for v in cert.get("violations", []):
            print(f"  - {v['code']}: {v['message']}", file=sys.stderr)
        return rc

    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
