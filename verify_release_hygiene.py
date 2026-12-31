#!/usr/bin/env python3
"""
verify_release_hygiene.py
=========================
Zero-dependency Python 3.10+ pre-publication hygiene, exact SHA-256 manifest
inventory-bijection, positive organization-email allowlist, and binary-artifact
gate for Scuba Research Collective formal-verification bundles and CI pipelines.

Fails closed (`exit 1`) if any file in the scanned directory tree (or `.git/config`
and `.git/logs` metadata when `.git/` is present):
  1. Is a pre-compiled Lean or Python binary/cache artifact (`*.olean`, `*.olean.*`,
     `*.ilean`, `*.ilean.*`, `*.pyc`, `*.pyo`, or `__pycache__/`);
  2. Contains any `@scubaresearchcollective.com` address whose local-part (case-
     insensitive) is outside the public role allowlist
     `{"information", "research", "grants"}` (including inside raw/decompressed
     PDF streams, `.git/config`, and `.git/logs`);
  3. Matches any authoring-host filesystem path (root-user, WSL drive-mount, or
     Unix user-home directories), unshipped internal draft schema token, or
     runtime `--extra-denylist-file` pattern; or
  4. Violates exact file-set bijection or SHA-256 digest verification against
     `--manifest <SHA256SUMS.txt>` (or auto-discovered `SHA256SUMS.txt` /
     `receipts/SHA256SUMS.txt` / `SHA256SUMS_BUNDLE_ALL.txt` when present),
     ignoring `.git/`.

Usage:
  python3 verify_release_hygiene.py [--manifest SHA256SUMS.txt] [--extra-denylist-file <path>] [<target> ...] [--json]
  python3 verify_release_hygiene.py --selftest [--json]

Author: Timothy Herbin (Scuba Research Collective, https://orcid.org/0009-0003-3707-1216)
Copyright (c) 2026 Scuba Research Collective (https://scubaresearchcollective.com)
Released under the MIT License.
"""
from __future__ import annotations

import argparse
import contextlib
import errno
import hashlib
import io
import json
import os
import re
import sys
import tempfile
import time
import zlib
from pathlib import Path, PurePosixPath
from typing import Any

TOOL_VERSION = "1.0.0"

ORG_EMAIL_DOMAIN = "scubaresearchcollective.com"
ALLOWED_PUBLIC_ORG_EMAIL_LOCAL_PARTS: frozenset[str] = frozenset(
    {"information", "research", "grants"}
)
ORG_EMAIL_REGEX = re.compile(
    r"([A-Za-z0-9._%+-]+)@scubaresearchcollective\.com",
    re.IGNORECASE,
)

# Bracketed character classes prevent this source file's own regex literal from
# matching itself during self-scans while keeping every rule plain, readable,
# and free of encoded strings.
FORBIDDEN_RELEASE_REGEX = re.compile(
    r"/[r]oot/"
    r"|/[m]nt/[A-Za-z](?:/|\b)"
    r"|/[h]ome/"
    r"|(?i:[o]bserver_inversion|[f]irst_person_voice|[c]ut_wire_spoiler|[f]lat_spoiler_state)"
)

# Subset applied to .git/config and .git/logs (excludes Unix user-home prefix so
# CI runners checking out in standard runner home workspaces do not trip if git
# writes local config paths).
FORBIDDEN_GIT_METADATA_REGEX = re.compile(
    r"/[r]oot/"
    r"|/[m]nt/[A-Za-z](?:/|\b)"
    r"|(?i:[o]bserver_inversion|[f]irst_person_voice|[c]ut_wire_spoiler|[f]lat_spoiler_state)"
)

_PDF_STREAM_RE = re.compile(rb"stream\r?\n(.*?)\r?\nendstream", re.DOTALL)
_MANIFEST_LINE_RE = re.compile(r"^([0-9a-fA-F]{64}) [ *](.+)$")


def is_forbidden_lean_binary_name(filename: str) -> bool:
    lower = filename.lower()
    return (
        lower.endswith(".olean")
        or ".olean." in lower
        or lower.endswith(".ilean")
        or ".ilean." in lower
        or lower.endswith(".pyc")
        or lower.endswith(".pyo")
    )


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _read_bytes_safe(p: Path) -> bytes:
    """Read file bytes with brief EIO retry for WSL2 9P / network-mounted shares."""
    for attempt in range(5):
        try:
            return p.read_bytes()
        except OSError as exc:
            if exc.errno == errno.EIO and attempt < 4:
                time.sleep(0.08 * (attempt + 1))
                continue
            raise
    return p.read_bytes()


def _is_regular_file_safe(p: Path) -> bool:
    for attempt in range(5):
        try:
            return p.exists() and p.is_file() and not p.is_symlink()
        except OSError as exc:
            if exc.errno == errno.EIO and attempt < 4:
                time.sleep(0.08 * (attempt + 1))
                continue
            raise
    return False


def load_extra_denylist_patterns(
    denylist_path: Path,
) -> tuple[list[re.Pattern[str]], list[dict[str, Any]]]:
    rel_label = denylist_path.name or str(denylist_path)
    try:
        if not _is_regular_file_safe(denylist_path):
            return [], [
                {
                    "code": "UNREADABLE_EXTRA_DENYLIST_FILE",
                    "path": rel_label,
                    "location": "not_found",
                }
            ]
        raw_text = _read_bytes_safe(denylist_path).decode("utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        return [], [
            {
                "code": "UNREADABLE_EXTRA_DENYLIST_FILE",
                "path": rel_label,
                "location": exc.__class__.__name__,
            }
        ]

    compiled: list[re.Pattern[str]] = []
    violations: list[dict[str, Any]] = []
    for lineno, raw_line in enumerate(raw_text.splitlines(), start=1):
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        try:
            compiled.append(re.compile(stripped, re.IGNORECASE))
        except re.error:
            violations.append(
                {
                    "code": "INVALID_EXTRA_DENYLIST_PATTERN",
                    "path": rel_label,
                    "location": f"line_{lineno}",
                }
            )
    if not compiled and not violations:
        violations.append(
            {
                "code": "EMPTY_EXTRA_DENYLIST_FILE",
                "path": rel_label,
                "location": "empty",
            }
        )
    return compiled, violations


def _scan_text_segment(
    text: str,
    rel_label: str,
    location_prefix: str,
    *,
    forbidden_rx: re.Pattern[str],
    extra_patterns: list[re.Pattern[str]],
    line_mode: bool = True,
    cap: int = 25,
) -> list[dict[str, Any]]:
    hits: list[dict[str, Any]] = []
    lines = text.splitlines() if line_mode else [text]
    for idx, segment in enumerate(lines, start=1):
        loc = f"{location_prefix}_{idx}" if line_mode else location_prefix

        for em in ORG_EMAIL_REGEX.finditer(segment):
            local_part = em.group(1).lower()
            if local_part not in ALLOWED_PUBLIC_ORG_EMAIL_LOCAL_PARTS:
                hits.append(
                    {
                        "code": "UNAUTHORIZED_ORG_EMAIL_ADDRESS",
                        "path": rel_label,
                        "location": loc,
                        "matched_length": len(em.group(0)),
                    }
                )
                if len(hits) >= cap:
                    return hits

        for fm in forbidden_rx.finditer(segment):
            hits.append(
                {
                    "code": "FORBIDDEN_RELEASE_TOKEN",
                    "path": rel_label,
                    "location": loc,
                    "matched_length": len(fm.group(0)),
                }
            )
            if len(hits) >= cap:
                return hits

        for pat in extra_patterns:
            for xm in pat.finditer(segment):
                hits.append(
                    {
                        "code": "EXTRA_DENYLIST_TOKEN",
                        "path": rel_label,
                        "location": loc,
                        "matched_length": len(xm.group(0)),
                    }
                )
                if len(hits) >= cap:
                    return hits
    return hits


def _scan_pdf_decompressed_streams(
    raw_bytes: bytes,
    rel_label: str,
    extra_patterns: list[re.Pattern[str]],
) -> list[dict[str, Any]]:
    hits: list[dict[str, Any]] = []
    for idx, m in enumerate(_PDF_STREAM_RE.finditer(raw_bytes)):
        payload = m.group(1)
        decomp: bytes | None = None
        for wbits in (zlib.MAX_WBITS, -zlib.MAX_WBITS):
            try:
                decomp = zlib.decompress(payload, wbits)
                break
            except zlib.error:
                continue
        if not decomp:
            continue
        txt = decomp.decode("latin-1", errors="replace")
        hits.extend(
            _scan_text_segment(
                txt,
                rel_label,
                f"pdf_flate_stream_{idx}",
                forbidden_rx=FORBIDDEN_RELEASE_REGEX,
                extra_patterns=extra_patterns,
                line_mode=False,
                cap=20,
            )
        )
        if len(hits) >= 20:
            return hits[:20]
    return hits


def _scan_single_file(
    file_path: Path,
    rel_label: str,
    *,
    extra_patterns: list[re.Pattern[str]] | None = None,
    is_git_metadata: bool = False,
) -> tuple[list[dict[str, Any]], str | None]:
    active_extra = extra_patterns or []
    violations: list[dict[str, Any]] = []

    if not is_git_metadata:
        rel_parts = PurePosixPath(rel_label).parts
        if "__pycache__" in rel_parts:
            violations.append(
                {
                    "code": "FORBIDDEN_PYCACHE_DIRECTORY",
                    "path": rel_label,
                    "location": "path_component",
                }
            )
        if is_forbidden_lean_binary_name(file_path.name):
            violations.append(
                {
                    "code": "FORBIDDEN_COMPILED_LEAN_BINARY",
                    "path": rel_label,
                    "location": "filename",
                }
            )
        violations.extend(
            _scan_text_segment(
                rel_label,
                rel_label,
                "filepath",
                forbidden_rx=FORBIDDEN_RELEASE_REGEX,
                extra_patterns=active_extra,
                line_mode=False,
                cap=10,
            )
        )

    try:
        raw = _read_bytes_safe(file_path)
    except OSError as exc:
        violations.append(
            {
                "code": "UNREADABLE_RELEASE_FILE",
                "path": rel_label,
                "location": exc.strerror or exc.__class__.__name__,
            }
        )
        return violations, None

    digest = _sha256_bytes(raw)
    text = raw.decode("utf-8", errors="replace")
    active_rx = FORBIDDEN_GIT_METADATA_REGEX if is_git_metadata else FORBIDDEN_RELEASE_REGEX
    violations.extend(
        _scan_text_segment(
            text,
            rel_label,
            "line",
            forbidden_rx=active_rx,
            extra_patterns=active_extra,
            line_mode=True,
            cap=25,
        )
    )
    if len(violations) >= 25:
        return violations[:25], digest

    if not is_git_metadata and file_path.suffix.lower() == ".pdf":
        # Scan raw latin-1 PDF dictionary/trailer bytes as well as FlateDecode streams.
        pdf_raw_latin1 = raw.decode("latin-1", errors="replace")
        raw_pdf_hits = _scan_text_segment(
            pdf_raw_latin1,
            rel_label,
            "pdf_raw_object",
            forbidden_rx=FORBIDDEN_RELEASE_REGEX,
            extra_patterns=active_extra,
            line_mode=False,
            cap=20,
        )
        existing_keys = {(v["code"], v["path"], v["matched_length"]) for v in violations if "matched_length" in v}
        for hit in raw_pdf_hits:
            k = (hit["code"], hit["path"], hit["matched_length"])
            if k not in existing_keys:
                violations.append(hit)
                existing_keys.add(k)
        violations.extend(_scan_pdf_decompressed_streams(raw, rel_label, active_extra))

    return violations, digest


def _scan_git_metadata_if_present(
    target_dir: Path,
    extra_patterns: list[re.Pattern[str]],
) -> tuple[int, list[dict[str, Any]]]:
    git_dir = target_dir / ".git"
    try:
        if not git_dir.exists() or not git_dir.is_dir():
            return 0, []
    except OSError:
        return 0, []

    candidates: list[Path] = []
    cfg = git_dir / "config"
    try:
        if cfg.exists() and cfg.is_file() and not cfg.is_symlink():
            candidates.append(cfg)
    except OSError:
        pass

    logs_dir = git_dir / "logs"
    try:
        if logs_dir.exists() and logs_dir.is_dir():
            for root, dirs, fns in os.walk(logs_dir):
                dirs.sort()
                for fn in sorted(fns):
                    p = Path(root) / fn
                    if not p.is_symlink():
                        candidates.append(p)
    except OSError:
        pass

    scanned = 0
    violations: list[dict[str, Any]] = []
    for p in candidates:
        try:
            rel = p.relative_to(target_dir).as_posix()
        except ValueError:
            rel = p.name
        scanned += 1
        f_viols, _ = _scan_single_file(
            p,
            rel,
            extra_patterns=extra_patterns,
            is_git_metadata=True,
        )
        violations.extend(f_viols)
    return scanned, violations


def resolve_default_manifest_for_dir(target_dir: Path) -> Path | None:
    for rel in ("SHA256SUMS.txt", "receipts/SHA256SUMS.txt", "SHA256SUMS_BUNDLE_ALL.txt"):
        cand = target_dir / rel
        try:
            if cand.is_file() and not cand.is_symlink():
                return cand
        except OSError:
            continue
    return None


def infer_root_from_manifest(manifest_path: Path) -> Path:
    resolved = manifest_path.resolve()
    if resolved.parent.name == "receipts":
        return resolved.parent.parent
    return resolved.parent


def parse_sha256_manifest(
    manifest_path: Path, rel_label: str
) -> tuple[dict[str, str], list[dict[str, Any]]]:
    violations: list[dict[str, Any]] = []
    entries: dict[str, str] = {}
    try:
        is_file = _is_regular_file_safe(manifest_path)
    except OSError as exc:
        return {}, [
            {
                "code": "UNREADABLE_MANIFEST_FILE",
                "path": rel_label,
                "location": exc.strerror or exc.__class__.__name__,
            }
        ]
    if not is_file:
        return {}, [
            {
                "code": "MANIFEST_FILE_MISSING",
                "path": rel_label,
                "location": "not_found",
            }
        ]

    try:
        raw_text = _read_bytes_safe(manifest_path).decode("utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        return {}, [
            {
                "code": "UNREADABLE_MANIFEST_FILE",
                "path": rel_label,
                "location": exc.__class__.__name__,
            }
        ]

    for lineno, raw_line in enumerate(raw_text.splitlines(), start=1):
        if not raw_line.strip():
            continue
        m = _MANIFEST_LINE_RE.match(raw_line)
        if not m:
            violations.append(
                {
                    "code": "INVALID_MANIFEST_FORMAT",
                    "path": rel_label,
                    "location": f"line_{lineno}",
                }
            )
            continue
        digest, entry_path = m.group(1).lower(), m.group(2)
        parts = entry_path.split("/")
        if (
            entry_path.startswith("/")
            or "\\" in entry_path
            or ":" in parts[0]
            or any(p in ("", ".", "..", ".git") for p in parts)
        ):
            violations.append(
                {
                    "code": "INVALID_MANIFEST_FORMAT",
                    "path": rel_label,
                    "location": f"line_{lineno}_unsafe_path",
                }
            )
            continue
        if entry_path in entries:
            violations.append(
                {
                    "code": "DUPLICATE_MANIFEST_ENTRY",
                    "path": entry_path,
                    "location": f"{rel_label}:line_{lineno}",
                }
            )
            continue
        entries[entry_path] = digest

    if not entries and not violations:
        violations.append(
            {
                "code": "EMPTY_MANIFEST_FILE",
                "path": rel_label,
                "location": "empty",
            }
        )
    return entries, violations


def scan_release_tree(
    targets: list[Path],
    *,
    manifest_path: Path | None = None,
    auto_manifest: bool = True,
    extra_denylist_file: Path | None = None,
) -> dict[str, Any]:
    files_scanned = 0
    git_metadata_files_scanned = 0
    violations: list[dict[str, Any]] = []
    dir_digests: dict[str, str] = {}

    extra_patterns: list[re.Pattern[str]] = []
    if extra_denylist_file is not None:
        extra_patterns, dl_viols = load_extra_denylist_patterns(extra_denylist_file)
        violations.extend(dl_viols)

    for target in targets:
        try:
            exists = target.exists()
        except OSError as exc:
            violations.append(
                {
                    "code": "UNREADABLE_TARGET_PATH",
                    "path": target.name or str(target),
                    "location": exc.strerror or exc.__class__.__name__,
                }
            )
            continue

        if not exists:
            violations.append(
                {
                    "code": "MISSING_TARGET_PATH",
                    "path": target.name or str(target),
                    "location": "not_found",
                }
            )
            continue

        try:
            is_file = target.is_file()
            is_dir = target.is_dir()
        except OSError as exc:
            violations.append(
                {
                    "code": "UNREADABLE_TARGET_PATH",
                    "path": target.name or str(target),
                    "location": exc.strerror or exc.__class__.__name__,
                }
            )
            continue

        if is_file:
            files_scanned += 1
            f_viols, _ = _scan_single_file(
                target,
                target.name,
                extra_patterns=extra_patterns,
            )
            violations.extend(f_viols)
            continue

        if is_dir:
            for root, dirs, fns in os.walk(target):
                if "__pycache__" in dirs:
                    pyc_dir = Path(root) / "__pycache__"
                    try:
                        pyc_rel = pyc_dir.relative_to(target).as_posix()
                    except ValueError:
                        pyc_rel = "__pycache__"
                    violations.append(
                        {
                            "code": "FORBIDDEN_PYCACHE_DIRECTORY",
                            "path": pyc_rel,
                            "location": "directory",
                        }
                    )
                dirs[:] = sorted(d for d in dirs if d != ".git")
                for fn in sorted(fns):
                    full = Path(root) / fn
                    try:
                        rel = full.relative_to(target).as_posix()
                    except ValueError:
                        rel = fn
                    if full.is_symlink():
                        violations.append(
                            {
                                "code": "FORBIDDEN_SYMLINK_IN_RELEASE_TREE",
                                "path": rel,
                                "location": "symlink",
                            }
                        )
                        continue
                    files_scanned += 1
                    f_viols, f_sha = _scan_single_file(
                        full,
                        rel,
                        extra_patterns=extra_patterns,
                    )
                    violations.extend(f_viols)
                    if len(targets) == 1 and f_sha is not None:
                        dir_digests[rel] = f_sha

            g_count, g_viols = _scan_git_metadata_if_present(target, extra_patterns)
            git_metadata_files_scanned += g_count
            violations.extend(g_viols)

    active_manifest: Path | None = manifest_path
    if active_manifest is None and auto_manifest and len(targets) == 1:
        try:
            if targets[0].exists() and targets[0].is_dir():
                active_manifest = resolve_default_manifest_for_dir(targets[0])
        except OSError:
            active_manifest = None

    manifest_verified = False
    manifest_label = ""
    manifest_expected_count = 0
    manifest_matched_count = 0

    if active_manifest is not None:
        if len(targets) != 1:
            violations.append(
                {
                    "code": "INVALID_MANIFEST_TARGET",
                    "path": active_manifest.name,
                    "location": "manifest_requires_single_directory_target",
                }
            )
        else:
            target_dir = targets[0]
            try:
                target_is_dir = target_dir.exists() and target_dir.is_dir()
            except OSError:
                target_is_dir = False

            if not target_is_dir:
                violations.append(
                    {
                        "code": "INVALID_MANIFEST_TARGET",
                        "path": active_manifest.name,
                        "location": "target_is_not_directory",
                    }
                )
            else:
                manifest_self_rel: str | None = None
                try:
                    manifest_self_rel = (
                        active_manifest.resolve().relative_to(target_dir.resolve()).as_posix()
                    )
                    manifest_label = manifest_self_rel
                except (OSError, ValueError):
                    manifest_label = active_manifest.name

                entries, m_viols = parse_sha256_manifest(active_manifest, manifest_label)
                violations.extend(m_viols)
                manifest_expected_count = len(entries)

                if not m_viols:
                    if manifest_self_rel is not None and manifest_self_rel in entries:
                        violations.append(
                            {
                                "code": "INVALID_MANIFEST_SELF_REFERENCE",
                                "path": manifest_self_rel,
                                "location": manifest_label,
                            }
                        )

                    tracked_disk = {
                        rel_p: sha
                        for rel_p, sha in dir_digests.items()
                        if rel_p != manifest_self_rel
                    }
                    disk_set = set(tracked_disk.keys())
                    manifest_set = set(entries.keys()) - (
                        {manifest_self_rel} if manifest_self_rel is not None else set()
                    )

                    for extra_rel in sorted(disk_set - manifest_set):
                        violations.append(
                            {
                                "code": "UNINVENTORIED_EXTRA_FILE",
                                "path": extra_rel,
                                "location": f"not_in_{manifest_label}",
                            }
                        )

                    for missing_rel in sorted(manifest_set - disk_set):
                        violations.append(
                            {
                                "code": "MANIFEST_MISSING_FILE",
                                "path": missing_rel,
                                "location": manifest_label,
                            }
                        )

                    mismatches_before = len(violations)
                    for common_rel in sorted(disk_set & manifest_set):
                        actual_sha = tracked_disk[common_rel]
                        expected_sha = entries[common_rel]
                        if actual_sha == expected_sha:
                            manifest_matched_count += 1
                        else:
                            violations.append(
                                {
                                    "code": "MANIFEST_SHA256_MISMATCH",
                                    "path": common_rel,
                                    "location": (
                                        f"expected={expected_sha[:16]}.. actual={actual_sha[:16]}.."
                                    ),
                                }
                            )

                    if (
                        disk_set == manifest_set
                        and len(violations) == mismatches_before
                        and manifest_matched_count == len(manifest_set)
                    ):
                        manifest_verified = True

    return {
        "tool": "verify_release_hygiene",
        "tool_version": TOOL_VERSION,
        "status": "PASS" if not violations else "FAIL",
        "files_scanned": files_scanned,
        "git_metadata_files_scanned": git_metadata_files_scanned,
        "manifest_checked": active_manifest is not None,
        "manifest_file": manifest_label,
        "manifest_verified": manifest_verified,
        "manifest_expected_entries": manifest_expected_count,
        "manifest_matched_entries": manifest_matched_count,
        "extra_denylist_active": extra_denylist_file is not None,
        "violation_count": len(violations),
        "violations": violations,
    }


def _write_test_manifest(root: Path, manifest_file: Path) -> None:
    lines: list[str] = []
    manifest_resolved = manifest_file.resolve()
    for p in sorted(root.rglob("*")):
        if not p.is_file() or ".git" in p.parts or p.resolve() == manifest_resolved:
            continue
        rel = p.relative_to(root).as_posix()
        digest = _sha256_bytes(p.read_bytes())
        lines.append(f"{digest}  {rel}")
    manifest_file.parent.mkdir(parents=True, exist_ok=True)
    manifest_file.write_text("\n".join(lines) + "\n", encoding="utf-8")


def run_hygiene_selftest() -> dict[str, Any]:
    cases: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="release_hygiene_selftest_") as tmpd:
        base = Path(tmpd)

        # Case 1: Clean directory with permitted public role addresses
        # (information@, research@, grants@), .git metadata, and lowercase math \delta -> PASS (rc=0)
        c1 = base / "c1_clean"
        (c1 / ".git" / "logs").mkdir(parents=True)
        (c1 / ".git" / "config").write_text("[core]\n\trepositoryformatversion = 0\n", encoding="utf-8")
        (c1 / ".git" / "logs" / "HEAD").write_text(
            "0000 1111 Timothy Herbin <information@scubaresearchcollective.com> 1798761600 +0000\tcommit (initial): v1.0.0\n",
            encoding="utf-8",
        )
        (c1 / "README.md").write_text(
            "# Clean Formal Verification Package\n\n"
            "All proofs checked under Lean 4.34.1.\n"
            "Technical contact: research@scubaresearchcollective.com\n"
            "Commercial audits: information@scubaresearchcollective.com\n"
            "Grant inquiries: grants@scubaresearchcollective.com\n",
            encoding="utf-8",
        )
        (c1 / "note.tex").write_text(
            r"\documentclass{article}\begin{document}$15\delta [K:\mathbb{Q}]$\end{document}" + "\n",
            encoding="utf-8",
        )
        r1 = scan_release_tree([c1], auto_manifest=False)
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            rc1_info_research = main(["--no-manifest", str(c1)])
        cases.append(
            {
                "id": "clean_tree_with_allowed_public_emails_and_math_delta_passes",
                "expected_status": "PASS",
                "actual_status": r1["status"],
                "violation_codes": [v["code"] for v in r1["violations"]],
                "passed": (
                    r1["status"] == "PASS"
                    and r1["violation_count"] == 0
                    and rc1_info_research == 0
                ),
            }
        )

        # Case 2: Positive public email allowlist rejects synthetic unauthorized role local-parts
        # in text files, mixed-case text, PDF FlateDecode streams, and .git/logs -> FAIL (rc=1)
        c2 = base / "c2_email_allowlist"
        (c2 / ".git" / "logs").mkdir(parents=True)
        synthetic_unauth_lower = f"unauthorized_role_test@{ORG_EMAIL_DOMAIN}"
        synthetic_unauth_mixed = f"Unauthorized_Role_Test@{ORG_EMAIL_DOMAIN.upper()}"
        (c2 / "lower_meta.txt").write_text(
            f"Contact: <{synthetic_unauth_lower}>\n",
            encoding="utf-8",
        )
        (c2 / "mixed_meta.txt").write_text(
            f"Contact: {synthetic_unauth_mixed}\n",
            encoding="utf-8",
        )
        flate_payload = zlib.compress(f"BT ({synthetic_unauth_lower}) Tj ET".encode("latin-1"))
        (c2 / "doc.pdf").write_bytes(b"%PDF-1.4\n1 0 obj\n<<>>\nstream\n" + flate_payload + b"\nendstream\nendobj\n")
        (c2 / ".git" / "logs" / "HEAD").write_text(
            f"0000 1111 Test <{synthetic_unauth_lower}> 1798761600 +0000\tcommit: test\n",
            encoding="utf-8",
        )
        r2 = scan_release_tree([c2], auto_manifest=False)
        codes2 = [v["code"] for v in r2["violations"]]
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            rc2_lower = main(["--no-manifest", str(c2 / "lower_meta.txt")])
            rc2_mixed = main(["--no-manifest", str(c2 / "mixed_meta.txt")])
            rc2_pdf = main(["--no-manifest", str(c2 / "doc.pdf")])
            rc2_dir = main(["--no-manifest", str(c2)])
        cases.append(
            {
                "id": "unauthorized_org_email_rejected_across_text_pdf_and_git_logs_exit_1",
                "expected_status": "FAIL",
                "actual_status": r2["status"],
                "violation_codes": codes2,
                "passed": (
                    r2["status"] == "FAIL"
                    and codes2.count("UNAUTHORIZED_ORG_EMAIL_ADDRESS") >= 4
                    and rc2_lower == 1
                    and rc2_mixed == 1
                    and rc2_pdf == 1
                    and rc2_dir == 1
                ),
            }
        )

        # Case 3: Injected authoring-host paths (root, WSL drive-mount, user-home) -> FAIL (FORBIDDEN_RELEASE_TOKEN)
        c3 = base / "c3_host_paths"
        c3.mkdir()
        p_root = PurePosixPath("/", "root", ".elan", "bin", "lean").as_posix()
        p_mnt = PurePosixPath("/", "mnt", "c", "workspace", "build").as_posix()
        p_home = PurePosixPath("/", "home", "builder", "project").as_posix()
        (c3 / "paths.json").write_text(
            json.dumps({"p1": p_root, "p2": p_mnt, "p3": p_home}) + "\n",
            encoding="utf-8",
        )
        r3 = scan_release_tree([c3], auto_manifest=False)
        codes3 = [v["code"] for v in r3["violations"]]
        cases.append(
            {
                "id": "injected_host_paths_root_mnt_c_home_rejected",
                "expected_status": "FAIL",
                "actual_status": r3["status"],
                "violation_codes": codes3,
                "passed": (
                    r3["status"] == "FAIL"
                    and codes3.count("FORBIDDEN_RELEASE_TOKEN") == 3
                ),
            }
        )

        # Case 4: Unshipped internal draft schema tokens -> FAIL (FORBIDDEN_RELEASE_TOKEN)
        c4_schema = base / "c4_draft_schemas"
        c4_schema.mkdir()
        draft_token = "_".join(("observer", "inversion"))
        (c4_schema / "notes.txt").write_text(f"schema: {draft_token}\n", encoding="utf-8")
        r4_schema = scan_release_tree([c4_schema], auto_manifest=False)
        codes4_schema = [v["code"] for v in r4_schema["violations"]]
        cases.append(
            {
                "id": "unshipped_internal_draft_schema_tokens_rejected",
                "expected_status": "FAIL",
                "actual_status": r4_schema["status"],
                "violation_codes": codes4_schema,
                "passed": (
                    r4_schema["status"] == "FAIL"
                    and "FORBIDDEN_RELEASE_TOKEN" in codes4_schema
                ),
            }
        )

        # Case 5: Stray pre-compiled .olean / .olean.server / .ilean / .pyc / __pycache__ -> FAIL
        c5_bin = base / "c5_stray_binaries"
        (c5_bin / "__pycache__").mkdir(parents=True)
        (c5_bin / "SampleProtocolSpec.olean").write_bytes(b"olean\x02\x014.34.1\x00")
        (c5_bin / "SampleProtocolSpec.olean.server").write_bytes(b"\x00\x01")
        (c5_bin / "SampleProtocolSpec.ilean").write_text("{}", encoding="utf-8")
        (c5_bin / "__pycache__" / "mod.cpython-311.pyc").write_bytes(b"\x00\x00")
        r5_bin = scan_release_tree([c5_bin], auto_manifest=False)
        codes5_bin = [v["code"] for v in r5_bin["violations"]]
        cases.append(
            {
                "id": "injected_compiled_olean_ilean_pyc_and_pycache_rejected",
                "expected_status": "FAIL",
                "actual_status": r5_bin["status"],
                "violation_codes": codes5_bin,
                "passed": (
                    r5_bin["status"] == "FAIL"
                    and codes5_bin.count("FORBIDDEN_COMPILED_LEAN_BINARY") == 4
                    and "FORBIDDEN_PYCACHE_DIRECTORY" in codes5_bin
                ),
            }
        )

        # Case 6: Exact SHA256SUMS.txt manifest bijection + .git ignore -> PASS
        c6 = base / "c6_manifest_ok"
        (c6 / ".git").mkdir(parents=True)
        (c6 / ".git" / "HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")
        (c6 / ".gitignore").write_text("*.olean*\n", encoding="utf-8")
        (c6 / "README.md").write_text("# Clean Repo\n", encoding="utf-8")
        (c6 / "src").mkdir()
        (c6 / "src" / "Spec.lean").write_text("theorem ok : True := True.intro\n", encoding="utf-8")
        _write_test_manifest(c6, c6 / "SHA256SUMS.txt")
        r6 = scan_release_tree([c6], manifest_path=c6 / "SHA256SUMS.txt")
        cases.append(
            {
                "id": "manifest_exact_bijection_and_sha256_passes",
                "expected_status": "PASS",
                "actual_status": r6["status"],
                "violation_codes": [v["code"] for v in r6["violations"]],
                "passed": (
                    r6["status"] == "PASS"
                    and r6["manifest_verified"] is True
                    and r6["manifest_matched_entries"] == 3
                ),
            }
        )

        # Case 7: Two uninventoried benign extra files -> FAIL (UNINVENTORIED_EXTRA_FILE)
        c7 = base / "c7_manifest_extra"
        c7.mkdir()
        (c7 / "README.md").write_text("# Clean Repo\n", encoding="utf-8")
        _write_test_manifest(c7, c7 / "SHA256SUMS.txt")
        (c7 / "audit_certificate.json").write_text("{}\n", encoding="utf-8")
        (c7 / "audit_summary.md").write_text("# Summary\n", encoding="utf-8")
        r7 = scan_release_tree([c7])
        codes7 = [v["code"] for v in r7["violations"]]
        cases.append(
            {
                "id": "manifest_uninventoried_extra_files_rejected",
                "expected_status": "FAIL",
                "actual_status": r7["status"],
                "violation_codes": codes7,
                "passed": (
                    r7["status"] == "FAIL"
                    and codes7.count("UNINVENTORIED_EXTRA_FILE") == 2
                ),
            }
        )

        # Case 8: Deleted tracked file listed in manifest -> FAIL (MANIFEST_MISSING_FILE)
        c8 = base / "c8_manifest_missing"
        c8.mkdir()
        (c8 / "README.md").write_text("# Clean Repo\n", encoding="utf-8")
        (c8 / "LICENSE").write_text("MIT\n", encoding="utf-8")
        _write_test_manifest(c8, c8 / "SHA256SUMS.txt")
        (c8 / "LICENSE").unlink()
        r8 = scan_release_tree([c8], manifest_path=c8 / "SHA256SUMS.txt")
        codes8 = [v["code"] for v in r8["violations"]]
        cases.append(
            {
                "id": "manifest_missing_tracked_file_rejected",
                "expected_status": "FAIL",
                "actual_status": r8["status"],
                "violation_codes": codes8,
                "passed": r8["status"] == "FAIL" and codes8 == ["MANIFEST_MISSING_FILE"],
            }
        )

        # Case 9: Modified tracked file SHA-256 drift -> FAIL (MANIFEST_SHA256_MISMATCH)
        c9 = base / "c9_manifest_drift"
        c9.mkdir()
        (c9 / "README.md").write_text("# Clean Repo v1\n", encoding="utf-8")
        _write_test_manifest(c9, c9 / "SHA256SUMS.txt")
        (c9 / "README.md").write_text("# Clean Repo v2 (tampered)\n", encoding="utf-8")
        r9 = scan_release_tree([c9], manifest_path=c9 / "SHA256SUMS.txt")
        codes9 = [v["code"] for v in r9["violations"]]
        cases.append(
            {
                "id": "manifest_sha256_content_drift_rejected",
                "expected_status": "FAIL",
                "actual_status": r9["status"],
                "violation_codes": codes9,
                "passed": r9["status"] == "FAIL" and codes9 == ["MANIFEST_SHA256_MISMATCH"],
            }
        )

        # Case 10: Optional external --extra-denylist-file rejects synthetic marker (rc=1)
        c10 = base / "c10_extra_denylist"
        c10.mkdir()
        denylist_file = base / "external_denylist.txt"
        denylist_file.write_text(
            "# Operator runtime extra denylist test\nSYNTHETIC_PRIVATE_MARKER_EXAMPLE\n",
            encoding="utf-8",
        )
        (c10 / "sample.md").write_text(
            "Contains SYNTHETIC_PRIVATE_MARKER_EXAMPLE in body.\n",
            encoding="utf-8",
        )
        r10 = scan_release_tree([c10], auto_manifest=False, extra_denylist_file=denylist_file)
        codes10 = [v["code"] for v in r10["violations"]]
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            rc10_hit = main(
                ["--no-manifest", "--extra-denylist-file", str(denylist_file), str(c10)]
            )
            rc10_clean = main(
                ["--no-manifest", "--extra-denylist-file", str(denylist_file), str(c1)]
            )
        cases.append(
            {
                "id": "extra_denylist_file_synthetic_marker_rejected_exit_1",
                "expected_status": "FAIL",
                "actual_status": r10["status"],
                "violation_codes": codes10,
                "passed": (
                    r10["status"] == "FAIL"
                    and codes10 == ["EXTRA_DENYLIST_TOKEN"]
                    and rc10_hit == 1
                    and rc10_clean == 0
                ),
            }
        )

    # Case 11: Verify this script file itself passes its own hygiene scan
    self_scan = scan_release_tree([Path(__file__).resolve()], auto_manifest=False)
    cases.append(
        {
            "id": "verifier_self_source_zero_forbidden_tokens",
            "expected_status": "PASS",
            "actual_status": self_scan["status"],
            "violation_codes": [v["code"] for v in self_scan["violations"]],
            "passed": self_scan["status"] == "PASS" and self_scan["violation_count"] == 0,
        }
    )

    all_passed = all(c["passed"] for c in cases)
    return {
        "tool": "verify_release_hygiene",
        "tool_version": TOOL_VERSION,
        "mode": "selftest",
        "status": "PASS" if all_passed else "FAIL",
        "case_count": len(cases),
        "passed_count": sum(1 for c in cases if c["passed"]),
        "cases": cases,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="verify_release_hygiene.py",
        description=(
            "Pre-publication hygiene, exact SHA-256 manifest inventory bijection, "
            "organization email allowlist, and zero-.olean binary gate."
        ),
    )
    parser.add_argument(
        "targets",
        nargs="*",
        help="Target files or directories to scan (inferred automatically when --manifest is passed).",
    )
    parser.add_argument(
        "--manifest",
        default=None,
        help="Path to SHA256SUMS.txt manifest enforcing exact file-set bijection + SHA-256 verification.",
    )
    parser.add_argument(
        "--no-manifest",
        action="store_true",
        help="Disable automatic SHA256SUMS.txt discovery when scanning a directory.",
    )
    parser.add_argument(
        "--extra-denylist-file",
        default=None,
        help=(
            "Optional external file containing newline-separated regex/literal patterns "
            "for operator pre-release checks outside the repository."
        ),
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Run built-in positive and negative release-hygiene unit tests.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON report to stdout.",
    )
    args = parser.parse_args(argv)

    if args.selftest:
        rep = run_hygiene_selftest()
        if args.json:
            print(json.dumps(rep, indent=2))
        else:
            print(
                f"[release-hygiene] selftest: {rep['status']} "
                f"({rep['passed_count']}/{rep['case_count']} cases)"
            )
            for c in rep["cases"]:
                tag = "PASS" if c["passed"] else "FAIL"
                print(
                    f"  [{tag}] {c['id']} "
                    f"(actual={c['actual_status']}, codes={c['violation_codes']})"
                )
        return 0 if rep["status"] == "PASS" else 1

    manifest_path = Path(args.manifest) if args.manifest else None
    extra_denylist_path = Path(args.extra_denylist_file) if args.extra_denylist_file else None
    if args.targets:
        target_paths = [Path(t) for t in args.targets]
    elif manifest_path is not None:
        target_paths = [infer_root_from_manifest(manifest_path)]
    else:
        parser.error(
            "at least one target path or --manifest <SHA256SUMS.txt> is required (or pass --selftest)."
        )

    report = scan_release_tree(
        target_paths,
        manifest_path=manifest_path,
        auto_manifest=not bool(args.no_manifest),
        extra_denylist_file=extra_denylist_path,
    )
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        manifest_note = ""
        if report["manifest_checked"]:
            b_state = "exact bijection" if report["manifest_verified"] else "FAILED"
            manifest_note = (
                f", manifest={report['manifest_file']} "
                f"({report['manifest_matched_entries']}/{report['manifest_expected_entries']} {b_state})"
            )
        print(
            f"[release-hygiene] {report['status']}: scanned {report['files_scanned']} file(s)"
            f"{manifest_note}, violations={report['violation_count']}"
        )
        for v in report["violations"]:
            print(
                f"  - [{v['code']}] {v['path']} ({v['location']})",
                file=sys.stderr,
            )
    return 0 if report["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
