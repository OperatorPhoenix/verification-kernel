#!/usr/bin/env python3
"""Release Metadata, Authoritative Hash-Locked Toolchain, Deterministic Builder & 4-Level Continuity Verifier (Pass-5B).

Pure Python 3.10+ stdlib, zero bare `assert`s, zero `import platform`, UTF-8 NFC LF-only.
"""
from __future__ import annotations

import argparse
import ast
import base64
import gzip
import hashlib
import importlib.metadata
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zipfile
import zlib
from typing import Any

try:
    import tomllib as _tomllib  # type: ignore[import-not-found]
except ImportError:
    _tomllib = None

CANONICAL_EPOCH = 1798761600  # 2027-01-01T00:00:00Z
CANONICAL_ZIP_DT = (2027, 1, 1, 0, 0, 0)

TEXT_ARCHIVE_SUFFIXES = (
    ".py",
    ".c",
    ".h",
    ".md",
    ".txt",
    ".json",
    ".toml",
    ".cff",
    ".yml",
    ".yaml",
    ".lean",
    ".csv",
    ".jsonl",
    ".html",
    ".css",
    ".js",
    ".sh",
    ".in",
)


def _fail(msg: str) -> None:
    raise SystemExit(f"RELEASE_META_FAIL: {msg}")


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    return _sha256_bytes(path.read_bytes())


def _norm_pkg(name: str) -> str:
    return re.sub(r"[-_.]+", "-", name.strip()).lower()


def _parse_toml_fallback(text: str) -> dict[str, Any]:
    """Minimal 0-dependency TOML subset parser for Python 3.10 `pyproject.toml` reading."""
    root: dict[str, Any] = {}
    cur: dict[str, Any] = root
    lines = text.splitlines()
    idx = 0

    def _strip_comment(line: str) -> str:
        in_sq = False
        in_dq = False
        esc = False
        out: list[str] = []
        for ch in line:
            if esc:
                out.append(ch)
                esc = False
                continue
            if ch == "\\" and in_dq:
                out.append(ch)
                esc = True
                continue
            if ch == "'" and not in_dq:
                in_sq = not in_sq
            elif ch == '"' and not in_sq:
                in_dq = not in_dq
            elif ch == "#" and not in_sq and not in_dq:
                break
            out.append(ch)
        return "".join(out).strip()

    def _parse_val(raw: str) -> Any:
        s = raw.strip()
        if s.startswith('"') and s.endswith('"') and len(s) >= 2:
            return bytes(s[1:-1], "utf-8").decode("unicode_escape")
        if s.startswith("'") and s.endswith("'") and len(s) >= 2:
            return s[1:-1]
        if s == "true":
            return True
        if s == "false":
            return False
        if s.startswith("{") and s.endswith("}"):
            inner = s[1:-1].strip()
            obj: dict[str, Any] = {}
            if not inner:
                return obj
            for part in re.split(r',(?=(?:[^"]*"[^"]*")*[^"]*$)', inner):
                if "=" in part:
                    k, v = part.split("=", 1)
                    obj[k.strip().strip('"').strip("'")] = _parse_val(v)
            return obj
        if s.startswith("[") and s.endswith("]"):
            inner = s[1:-1].strip()
            if not inner:
                return []
            items: list[Any] = []
            buf: list[str] = []
            depth = 0
            in_q = False
            q_ch = ""
            for ch in inner:
                if in_q:
                    buf.append(ch)
                    if ch == q_ch:
                        in_q = False
                    continue
                if ch in ('"', "'"):
                    in_q = True
                    q_ch = ch
                    buf.append(ch)
                elif ch in "[{":
                    depth += 1
                    buf.append(ch)
                elif ch in "]}":
                    depth -= 1
                    buf.append(ch)
                elif ch == "," and depth == 0:
                    tok = "".join(buf).strip()
                    if tok:
                        items.append(_parse_val(tok))
                    buf = []
                else:
                    buf.append(ch)
            tok = "".join(buf).strip()
            if tok:
                items.append(_parse_val(tok))
            return items
        try:
            return int(s)
        except ValueError:
            return s

    while idx < len(lines):
        line = _strip_comment(lines[idx])
        idx += 1
        if not line:
            continue
        if line.startswith("[") and line.endswith("]") and not line.startswith("[["):
            hdr = line[1:-1].strip()
            cur = root
            for part in hdr.split("."):
                part = part.strip().strip('"').strip("'")
                nxt = cur.get(part)
                if not isinstance(nxt, dict):
                    nxt = {}
                    cur[part] = nxt
                cur = nxt
            continue
        if "=" in line:
            k_raw, v_raw = line.split("=", 1)
            key = k_raw.strip().strip('"').strip("'")
            val_s = v_raw.strip()
            if val_s.startswith("[") and not val_s.endswith("]"):
                parts = [val_s]
                while idx < len(lines):
                    nxt_line = _strip_comment(lines[idx])
                    idx += 1
                    if nxt_line:
                        parts.append(nxt_line)
                        if nxt_line.endswith("]"):
                            break
                val_s = " ".join(parts)
            cur[key] = _parse_val(val_s)
    return root


def load_toml_text(text: str) -> dict[str, Any]:
    if _tomllib is not None:
        return _tomllib.loads(text)
    return _parse_toml_fallback(text)


def _load_upstreams_config(repo_root: Path) -> dict[str, Any]:
    cfg_p = repo_root / ".github" / "release_upstreams.json"
    if not cfg_p.is_file():
        _fail(f"Missing {cfg_p}")
    return json.loads(cfg_p.read_text(encoding="utf-8"))


def _load_approved_manifest(repo_root: Path) -> tuple[dict[str, Any], str]:
    p = repo_root / ".github" / "approved_payload_manifest.json"
    if not p.is_file():
        _fail(f"Missing tracked {p}")
    raw = p.read_bytes()
    return json.loads(raw.decode("utf-8")), _sha256_bytes(raw)


def _load_toolchain_contract(repo_root: Path) -> tuple[dict[str, Any], Path, Path, Path]:
    gh = repo_root / ".github"
    tc_p = gh / "release_build_toolchain.json"
    lock_p = gh / "release_build_toolchain.lock.txt"
    cons_p = gh / "release_build_toolchain.constraints.txt"
    tw_cons_p = gh / "release_twine_verifier.constraints.txt"
    for p in (tc_p, lock_p, cons_p, tw_cons_p):
        if not p.is_file():
            _fail(f"Missing tracked toolchain lock file: {p}")
    tc = json.loads(tc_p.read_text(encoding="utf-8"))
    return tc, lock_p, cons_p, tw_cons_p


def _marker_applies(marker: str) -> bool:
    m = marker.strip()
    if not m:
        return True
    if m == 'os_name == "nt"':
        return os.name == "nt"
    if m == 'python_version < "3.11"':
        return sys.version_info < (3, 11)
    _fail(f"Unsupported environment marker in release_build_toolchain.json: {marker!r}")
    return False


def _parse_pinned_constraints_file(path: Path) -> dict[str, str]:
    parsed: dict[str, str] = {}
    for ln in path.read_text(encoding="utf-8").splitlines():
        s = ln.strip()
        if not s or s.startswith("#"):
            continue
        m = re.match(r"^([A-Za-z0-9._-]+)==([^\s;#]+)$", s)
        if not m:
            _fail(f"Unpinned or malformed constraints line in {path.name}: {s!r}")
        parsed[_norm_pkg(m.group(1))] = m.group(2)
    return parsed


def _verify_toolchain_files_and_pyproject(repo_root: Path) -> dict[str, Any]:
    tc, lock_p, cons_p, tw_cons_p = _load_toolchain_contract(repo_root)
    actual_lock_sha = _sha256_file(lock_p)
    if actual_lock_sha != tc.get("lockfile_sha256"):
        _fail(f"Modified lockfile detected: {lock_p.name} sha256={actual_lock_sha} != contract {tc.get('lockfile_sha256')}")
    actual_cons_sha = _sha256_file(cons_p)
    if actual_cons_sha != tc.get("constraints_sha256"):
        _fail(f"Modified build constraints detected: {cons_p.name} sha256={actual_cons_sha} != contract {tc.get('constraints_sha256')}")
    actual_tw_sha = _sha256_file(tw_cons_p)
    if actual_tw_sha != tc.get("twine_constraints_sha256"):
        _fail(f"Modified twine constraints detected: {tw_cons_p.name} sha256={actual_tw_sha} != contract {tc.get('twine_constraints_sha256')}")

    # Verify lockfile entries carry exact version + 64-hex SHA-256
    lock_lines = [ln.strip() for ln in lock_p.read_text(encoding="utf-8").splitlines() if ln.strip() and not ln.strip().startswith("#")]
    expected_pkgs = tc.get("build_packages", [])
    if len(lock_lines) != len(expected_pkgs):
        _fail(f"Lockfile entry count {len(lock_lines)} != contract build_packages count {len(expected_pkgs)}")
    parsed_lock: dict[str, tuple[str, str]] = {}
    for ln in lock_lines:
        m = re.match(r"^([A-Za-z0-9._-]+)==([^\s;]+)(?:\s*;\s*[^-]+)?\s+--hash=sha256:([0-9a-f]{64})$", ln)
        if not m:
            _fail(f"Lockfile entry missing exact version pin or 64-hex --hash=sha256: {ln!r}")
        parsed_lock[_norm_pkg(m.group(1))] = (m.group(2), m.group(3))
    expected_build_map: dict[str, str] = {}
    for pkg in expected_pkgs:
        key = _norm_pkg(str(pkg["req_name"]))
        expected_build_map[key] = str(pkg["version"])
        if key not in parsed_lock:
            _fail(f"Lockfile missing required package {pkg['req_name']!r}")
        lver, lhash = parsed_lock[key]
        if lver != pkg["version"] or lhash != pkg["sha256"]:
            _fail(f"Lockfile mismatch for {pkg['req_name']}: got ({lver}, {lhash}) != contract ({pkg['version']}, {pkg['sha256']})")

    # Pass-5B CRITICAL GUARD: build constraints file MUST contain ONLY the 8 Python-3.10-compatible build packages!
    parsed_build_cons = _parse_pinned_constraints_file(cons_p)
    if parsed_build_cons != expected_build_map:
        extra = sorted(set(parsed_build_cons) - set(expected_build_map))
        missing = sorted(set(expected_build_map) - set(parsed_build_cons))
        diffs = sorted(k for k in (set(parsed_build_cons) & set(expected_build_map)) if parsed_build_cons[k] != expected_build_map[k])
        _fail(
            f"Build constraints separation violation in {cons_p.name} (must contain ONLY the 8 Python-3.10-compatible build packages): "
            f"extra={extra} missing={missing} diffs={diffs}"
        )

    # Pass-5B CRITICAL GUARD: twine verifier constraints file MUST pin the full 32-package cross-OS closure!
    parsed_tw_cons = _parse_pinned_constraints_file(tw_cons_p)
    expected_tw_map = {_norm_pkg(k): str(v) for k, v in (tc.get("twine_verifier_constraints") or {}).items()}
    req_cross_os = {"twine", "secretstorage", "jeepney", "cryptography", "cffi", "pycparser", "pywin32-ctypes", "more-itertools", "importlib-metadata", "lazy-importer"}
    missing_cross = sorted(req_cross_os - set(parsed_tw_cons))
    if missing_cross:
        _fail(f"Twine verifier constraints {tw_cons_p.name} missing required cross-OS transitive pins: {missing_cross}")
    if parsed_tw_cons != expected_tw_map:
        extra = sorted(set(parsed_tw_cons) - set(expected_tw_map))
        missing = sorted(set(expected_tw_map) - set(parsed_tw_cons))
        diffs = sorted(k for k in (set(parsed_tw_cons) & set(expected_tw_map)) if parsed_tw_cons[k] != expected_tw_map[k])
        _fail(f"Twine verifier constraints mismatch in {tw_cons_p.name}: extra={extra} missing={missing} diffs={diffs}")

    pyp_path = repo_root / "pyproject.toml"
    if not pyp_path.is_file():
        _fail("Missing pyproject.toml")
    pyp = load_toml_text(pyp_path.read_text(encoding="utf-8"))
    bs = pyp.get("build-system", {})
    exp_reqs = list(tc.get("build_system_requires", ["setuptools==80.9.0", "wheel==0.48.0"]))
    exp_backend = str(tc.get("build_backend", "setuptools.build_meta"))
    if list(bs.get("requires", [])) != exp_reqs:
        _fail(f"pyproject.toml [build-system].requires {bs.get('requires')!r} != locked {exp_reqs!r}")
    if bs.get("build-backend") != exp_backend:
        _fail(f"pyproject.toml [build-system].build-backend {bs.get('build-backend')!r} != locked {exp_backend!r}")
    return tc


def _verify_build_toolchain(repo_root: Path, *, require_authoritative_archive_env: bool = False) -> dict[str, Any]:
    tc = _verify_toolchain_files_and_pyproject(repo_root)
    expected_epoch = str(tc.get("source_date_epoch", CANONICAL_EPOCH))
    actual_epoch = os.environ.get("SOURCE_DATE_EPOCH", "").strip()
    if actual_epoch != expected_epoch:
        _fail(f"SOURCE_DATE_EPOCH={actual_epoch!r} != required locked epoch {expected_epoch!r}")

    installed_versions: dict[str, str] = {}
    mismatches: list[str] = []
    for pkg in tc.get("build_packages", []):
        if not _marker_applies(str(pkg.get("marker", ""))):
            continue
        dist_name = str(pkg["dist_name"])
        exp_ver = str(pkg["version"])
        try:
            got_ver = importlib.metadata.version(dist_name)
        except importlib.metadata.PackageNotFoundError:
            mismatches.append(f"{dist_name}: MISSING (expected {exp_ver})")
            continue
        installed_versions[dist_name] = got_ver
        if got_ver != exp_ver:
            mismatches.append(f"{dist_name}: got {got_ver} != locked {exp_ver}")
    if mismatches:
        _fail(
            "Build-environment toolchain drift detected (provision a fresh .build_venv with "
            ".github/scripts/provision_release_build_toolchain.py): " + "; ".join(mismatches)
        )

    zlib_ver = str(zlib.ZLIB_VERSION)
    req_prefix = str(tc.get("required_zlib_version_prefix", "1.3.1"))
    disallowed = [str(s).lower() for s in tc.get("disallowed_zlib_substrings_for_archive_identity", ["zlib-ng"])]
    is_auth_env = zlib_ver.startswith(req_prefix) and not any(tok in zlib_ver.lower() for tok in disallowed)
    if require_authoritative_archive_env and not is_auth_env:
        _fail(
            f"Non-authoritative zlib stream family for Level-4 compressed archive identity: "
            f"zlib.ZLIB_VERSION={zlib_ver!r} (required prefix {req_prefix!r} without {disallowed!r}; "
            f"use CPython 3.11.9/3.12/3.13.5 linked to standard zlib 1.3.1, NOT zlib-ng)"
        )

    info = {
        "ok": True,
        "python_version": ".".join(str(x) for x in sys.version_info[:3]),
        "platform": sys.platform,
        "zlib_version": zlib_ver,
        "authoritative_archive_env": is_auth_env,
        "source_date_epoch": int(expected_epoch),
        "packages": installed_versions,
        "lockfile_sha256": tc["lockfile_sha256"],
        "constraints_sha256": tc["constraints_sha256"],
        "twine_constraints_sha256": tc["twine_constraints_sha256"],
        "expected_wheel_generator": tc.get("expected_wheel_generator", "setuptools (80.9.0)"),
    }
    print("VERIFY_BUILD_TOOLCHAIN_OK", json.dumps(info, sort_keys=True))
    return info


def compute_wheel_installed_payload(whl: Path) -> tuple[dict[str, str], str]:
    installed: dict[str, str] = {}
    with zipfile.ZipFile(whl, "r") as zf:
        for name in sorted(zf.namelist()):
            if name.endswith("/") or ".dist-info/" in name:
                continue
            installed[name] = _sha256_bytes(zf.read(name))
    agg = json.dumps(installed, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return installed, _sha256_bytes(agg)


def compute_wheel_dist_info(whl: Path) -> tuple[dict[str, str], str, str]:
    dist_info: dict[str, str] = {}
    wheel_generator = ""
    with zipfile.ZipFile(whl, "r") as zf:
        for name in sorted(zf.namelist()):
            if name.endswith("/") or ".dist-info/" not in name:
                continue
            data = zf.read(name)
            dist_info[name] = _sha256_bytes(data)
            if name.endswith(".dist-info/WHEEL"):
                for line in data.decode("utf-8", errors="replace").splitlines():
                    if line.lower().startswith("generator:"):
                        wheel_generator = line.split(":", 1)[1].strip()
    agg = json.dumps(dist_info, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return dist_info, _sha256_bytes(agg), wheel_generator


def canonicalize_sdist(sdist_path: Path, epoch: int = CANONICAL_EPOCH) -> None:
    """Rewrite a `.tar.gz` deterministically (sorted POSIX members, fixed mtime/uid/gid/mode, LF metadata, fixed gzip header)."""
    entries: list[tuple[str, bytes, int]] = []
    with tarfile.open(sdist_path, "r:gz") as tf:
        for m in tf.getmembers():
            if not m.isfile():
                continue
            posix_name = m.name.replace("\\", "/").lstrip("./")
            fh = tf.extractfile(m)
            data = fh.read() if fh is not None else b""
            rel = posix_name.split("/", 1)[1] if "/" in posix_name else posix_name
            if rel in ("PKG-INFO", "setup.cfg") or ".egg-info/" in rel or rel.endswith(TEXT_ARCHIVE_SUFFIXES):
                data = data.replace(b"\r\n", b"\n").replace(b"\r", b"\n")
                if rel.endswith(".egg-info/SOURCES.txt"):
                    lines = sorted({ln.strip() for ln in data.decode("utf-8").splitlines() if ln.strip()})
                    data = ("\n".join(lines) + "\n").encode("utf-8")
            mode = 0o755 if (m.mode & 0o111) else 0o644
            entries.append((posix_name, data, mode))
    entries.sort(key=lambda x: x[0])

    tmp_path = sdist_path.with_suffix(sdist_path.suffix + ".canon_tmp")
    with open(tmp_path, "wb") as raw_fh:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw_fh, mtime=epoch, compresslevel=9) as gz_fh:
            with tarfile.open(fileobj=gz_fh, mode="w", format=tarfile.PAX_FORMAT) as out_tf:
                for name, data, mode in entries:
                    ti = tarfile.TarInfo(name=name)
                    ti.size = len(data)
                    ti.mtime = epoch
                    ti.mode = mode
                    ti.uid = 0
                    ti.gid = 0
                    ti.uname = ""
                    ti.gname = ""
                    out_tf.addfile(ti, io.BytesIO(data))
    os.replace(tmp_path, sdist_path)


def canonicalize_wheel(whl_path: Path, zip_dt: tuple[int, int, int, int, int, int] = CANONICAL_ZIP_DT) -> None:
    """Rewrite a `.whl` deterministically (NEVER alters `.dist-info/WHEEL` Generator; fixes timestamps/attrs/LF/RECORD)."""
    pkg_entries: list[tuple[str, bytes]] = []
    di_entries: list[tuple[str, bytes]] = []
    record_name = ""
    with zipfile.ZipFile(whl_path, "r") as zf:
        for name in zf.namelist():
            if name.endswith("/"):
                continue
            norm_name = name.replace("\\", "/")
            if norm_name.endswith(".dist-info/RECORD"):
                record_name = norm_name
                continue
            data = zf.read(name)
            if ".dist-info/" in norm_name:
                data = data.replace(b"\r\n", b"\n").replace(b"\r", b"\n")
                di_entries.append((norm_name, data))
            else:
                if norm_name.endswith(TEXT_ARCHIVE_SUFFIXES):
                    data = data.replace(b"\r\n", b"\n").replace(b"\r", b"\n")
                pkg_entries.append((norm_name, data))
    if not record_name:
        dist_info_dirs = sorted({n.split("/", 1)[0] for n, _ in di_entries})
        if len(dist_info_dirs) != 1:
            _fail(f"Cannot locate .dist-info directory in {whl_path.name}")
        record_name = f"{dist_info_dirs[0]}/RECORD"

    pkg_entries.sort(key=lambda x: x[0])
    di_entries.sort(key=lambda x: x[0])
    ordered = pkg_entries + di_entries

    record_lines: list[str] = []
    for name, data in ordered:
        digest = base64.urlsafe_b64encode(hashlib.sha256(data).digest()).rstrip(b"=").decode("ascii")
        record_lines.append(f"{name},sha256={digest},{len(data)}")
    record_lines.append(f"{record_name},,")
    record_bytes = ("\n".join(record_lines) + "\n").encode("utf-8")

    tmp_path = whl_path.with_suffix(whl_path.suffix + ".canon_tmp")
    with zipfile.ZipFile(tmp_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as out_zf:
        for name, data in ordered + [(record_name, record_bytes)]:
            zi = zipfile.ZipInfo(filename=name, date_time=zip_dt)
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.create_system = 3
            zi.external_attr = 0o100644 << 16
            out_zf.writestr(zi, data)
    os.replace(tmp_path, whl_path)


def _check_source(repo_root: Path) -> dict[str, Any]:
    cfg = _load_upstreams_config(repo_root)
    tc = _verify_toolchain_files_and_pyproject(repo_root)
    pyp_path = repo_root / "pyproject.toml"
    pyp = load_toml_text(pyp_path.read_text(encoding="utf-8"))
    proj = pyp.get("project", {})
    dist_name = str(proj.get("name", ""))
    version = str(proj.get("version", ""))
    if dist_name != cfg["dist_name"]:
        _fail(f"pyproject.toml name {dist_name!r} != release_upstreams.json {cfg['dist_name']!r}")
    if version != cfg["version"]:
        _fail(f"pyproject.toml version {version!r} != release_upstreams.json {cfg['version']!r}")

    lic = proj.get("license")
    lic_val = lic.get("text") if isinstance(lic, dict) else lic
    if lic_val != cfg["license_spdx"]:
        _fail(f"Expected license {cfg['license_spdx']!r}, got {lic!r}")

    urls = proj.get("urls", {})
    expected_url = cfg["repository_url"]
    if not isinstance(urls, dict) or urls.get("Repository") != expected_url:
        _fail(f"pyproject.toml [project.urls].Repository {urls!r} != {expected_url!r}")

    lic_file = repo_root / "LICENSE"
    if not lic_file.is_file():
        _fail("Missing LICENSE file")
    lic_txt = lic_file.read_text(encoding="utf-8")
    if "MIT + No Capture License (MITNC-1.1)" not in lic_txt or "SPDX-License-Identifier: LicenseRef-MITNC-1.1" not in lic_txt:
        _fail("LICENSE does not contain MIT + No Capture License (MITNC-1.1) text")

    cff_path = repo_root / "CITATION.cff"
    if not cff_path.is_file():
        _fail("Missing CITATION.cff")
    cff_text = cff_path.read_text(encoding="utf-8")
    if f'version: "{version}"' not in cff_text and f"version: {version}" not in cff_text:
        _fail(f"CITATION.cff version mismatch with pyproject.toml {version}")
    if expected_url not in cff_text:
        _fail(f"CITATION.cff missing repository URL {expected_url}")
    if cfg["release_date"] not in cff_text:
        _fail(f"CITATION.cff missing release date {cfg['release_date']}")

    rm_path = repo_root / "release_manifest.json"
    if cfg.get("has_release_manifest", False) or rm_path.is_file():
        if not rm_path.is_file():
            _fail("Missing release_manifest.json")
        mf = json.loads(rm_path.read_text(encoding="utf-8"))
        manifest_version = mf.get("version")
        if manifest_version != version:
            _fail(f"release_manifest.json version {manifest_version!r} != {version!r}")

    appr, appr_sha = _load_approved_manifest(repo_root)
    if appr.get("repo") != cfg["repo"] or appr.get("version") != version:
        _fail(f"approved_payload_manifest.json repo/version mismatch: {appr.get('repo')}/{appr.get('version')}")

    wf_dir = repo_root / ".github" / "workflows"
    if wf_dir.is_dir():
        for wf_p in sorted(wf_dir.glob("*.yml")):
            wf_txt = wf_p.read_text(encoding="utf-8")
            if re.search(r"pip\s+install\s+[^\n]*--upgrade", wf_txt):
                _fail(f"Unconstrained pip install --upgrade forbidden in workflow {wf_p.name}")

    bad_a = "human" + "-authored"
    bad_b = "human" + "_authored"
    stale_org = "open-research-" + "library"
    bad_asserts: list[str] = []
    py310_errors: list[str] = []
    for path in sorted(repo_root.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(repo_root)
        if any(p in (".git", ".lake", "dist", "release_dist", "dist_ci", "dist_verify", "publish_stage", "build", "__pycache__", ".venv", ".build_venv", ".twine_venv", ".ci_venv", ".smoke_venv", ".provisioned_wheelhouse") for p in rel.parts):
            continue
        if path.suffix in (".pyc", ".olean", ".ico", ".png", ".npz", ".whl", ".gz"):
            continue
        raw = path.read_bytes()
        if b"\r" in raw and path.suffix in TEXT_ARCHIVE_SUFFIXES:
            _fail(f"CR byte detected in tracked text file: {rel}")
        txt = raw.decode("utf-8", errors="ignore")
        if stale_org in txt:
            _fail(f"Stale legacy org string in {rel}")
        if path.suffix in (".py", ".md", ".json", ".toml", ".cff", ".yml", ".yaml"):
            low = txt.lower()
            if bad_a in low or bad_b in low:
                _fail(f"Forbidden authorship label in {rel}")
        if path.suffix == ".py":
            try:
                tree = ast.parse(txt, filename=str(rel), feature_version=(3, 10))
            except SyntaxError as exc:
                py310_errors.append(f"{rel}:{exc.lineno}: {exc.msg}")
                continue
            if rel.parts[0] == "src":
                for node in ast.walk(tree):
                    if isinstance(node, ast.Assert):
                        bad_asserts.append(f"{rel}:{node.lineno}")
    if bad_asserts:
        _fail(f"Bare asserts forbidden under -O: {bad_asserts[:10]}")
    if py310_errors:
        _fail(f"Python 3.10 syntax incompatibilities: {py310_errors[:10]}")

    gh_out = os.environ.get("GITHUB_OUTPUT")
    if gh_out:
        with open(gh_out, "a", encoding="utf-8") as fh:
            fh.write(f"version={version}\n")
            fh.write(f"dist_name={dist_name}\n")
            fh.write(f"repo={cfg['repo']}\n")
            fh.write(f"approved_payload_manifest_sha256={appr_sha}\n")
    result = {
        "ok": True,
        "repo": cfg["repo"],
        "dist_name": dist_name,
        "version": version,
        "license_spdx": lic_val,
        "repository_url": expected_url,
        "approved_payload_manifest_sha256": appr_sha,
        "lockfile_sha256": tc["lockfile_sha256"],
        "twine_constraints_sha256": tc["twine_constraints_sha256"],
        "toml_backend": "tomllib" if _tomllib is not None else "fallback_py310",
    }
    print("RELEASE_METADATA_OK", json.dumps(result, sort_keys=True))
    return result


def _check_archive_lf_and_layout(whl: Path, sdist: Path, cfg: dict[str, Any]) -> None:
    forbidden_tops = set(cfg.get("forbidden_top_level_dirs", ("theia", "physis", "genesis")))
    req_assets = tuple(cfg.get("required_wheel_assets", ()))
    cr_hits: list[str] = []

    with zipfile.ZipFile(whl, "r") as zf:
        names = [n for n in zf.namelist() if not n.endswith("/")]
        tops = sorted({n.split("/", 1)[0] for n in names})
        for bad in forbidden_tops:
            if bad in tops:
                _fail(f"COLLISION: top-level {bad}/ present in wheel {whl.name}: {tops}")
        for asset in req_assets:
            if asset not in names:
                _fail(f"Missing required non-py asset in wheel {whl.name}: {asset}")
        for n in names:
            if n.endswith(TEXT_ARCHIVE_SUFFIXES) or ".dist-info/" in n:
                if b"\r" in zf.read(n):
                    cr_hits.append(f"whl:{n}")

    with tarfile.open(sdist, "r:gz") as tf:
        sdist_rels: set[str] = set()
        for m in tf.getmembers():
            if not m.isfile():
                continue
            rel = m.name.split("/", 1)[1] if "/" in m.name else m.name
            sdist_rels.add(rel)
            if rel.endswith(TEXT_ARCHIVE_SUFFIXES) or ".egg-info/" in rel or rel in ("PKG-INFO", "setup.cfg"):
                fh = tf.extractfile(m)
                if fh is not None and b"\r" in fh.read():
                    cr_hits.append(f"sdist:{rel}")
        for asset in req_assets:
            if f"src/{asset}" not in sdist_rels and asset not in sdist_rels:
                _fail(f"Missing required non-py asset in sdist {sdist.name}: {asset}")

    if cr_hits:
        _fail(f"CR bytes detected inside built archives: {cr_hits[:10]}")


def _build_pair_canonical(src_dir: Path, out_dir: Path, epoch: int, constraints_path: Path) -> tuple[Path, Path]:
    out_dir.mkdir(parents=True, exist_ok=True)
    if importlib.util.find_spec("build") is None:
        _fail("Locked `build` package is missing in active Python environment (use .build_venv)")
    env = os.environ.copy()
    env["SOURCE_DATE_EPOCH"] = str(epoch)
    env["PIP_CONSTRAINT"] = str(constraints_path)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    cmd = [sys.executable, "-B", "-X", "utf8", "-m", "build", "--no-isolation", "--sdist", "--wheel", "--outdir", str(out_dir)]
    res = subprocess.run(cmd, cwd=str(src_dir), env=env, capture_output=True, text=True, encoding="utf-8", check=False)
    if res.returncode != 0:
        _fail(f"PEP-517 --no-isolation build failed:\n{res.stdout[-1000:]}\n{res.stderr[-1000:]}")
    whls = sorted(out_dir.glob("*.whl"))
    sds = sorted(out_dir.glob("*.tar.gz"))
    if len(whls) != 1 or len(sds) != 1:
        _fail(f"Expected 1 wheel and 1 sdist in {out_dir}, got whls={len(whls)}, sds={len(sds)}")
    canonicalize_wheel(whls[0])
    canonicalize_sdist(sds[0], epoch=epoch)
    return whls[0], sds[0]


def _build_wheel_only_canonical(src_dir: Path, out_dir: Path, epoch: int, constraints_path: Path) -> Path:
    out_dir.mkdir(parents=True, exist_ok=True)
    if importlib.util.find_spec("build") is None:
        _fail("Locked `build` package is missing in active Python environment (use .build_venv)")
    env = os.environ.copy()
    env["SOURCE_DATE_EPOCH"] = str(epoch)
    env["PIP_CONSTRAINT"] = str(constraints_path)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    cmd = [sys.executable, "-B", "-X", "utf8", "-m", "build", "--wheel", "--no-isolation", "--outdir", str(out_dir)]
    res = subprocess.run(cmd, cwd=str(src_dir), env=env, capture_output=True, text=True, encoding="utf-8", check=False)
    if res.returncode != 0:
        _fail(f"Wheel-from-sdist --no-isolation rebuild failed:\n{res.stdout[-1000:]}\n{res.stderr[-1000:]}")
    whls = sorted(out_dir.glob("*.whl"))
    if len(whls) != 1:
        _fail(f"Expected 1 wheel from sdist rebuild, got {len(whls)}")
    canonicalize_wheel(whls[0])
    return whls[0]


def _get_git_head_or_env(repo_root: Path) -> str:
    env_sha = os.environ.get("GITHUB_SHA", "").strip()
    if re.fullmatch(r"[0-9a-fA-F]{40}", env_sha):
        return env_sha.lower()
    r = subprocess.run(["git", "rev-parse", "HEAD"], cwd=str(repo_root), capture_output=True, text=True, check=False)
    if r.returncode == 0 and re.fullmatch(r"[0-9a-fA-F]{40}", r.stdout.strip()):
        return r.stdout.strip().lower()
    return "archive_export_no_git_dir"


def _verify_wheel_matches_approved(whl: Path, appr: dict[str, Any], expected_generator: str) -> tuple[str, str, str]:
    actual_files, actual_agg = compute_wheel_installed_payload(whl)
    expected_files = appr.get("installed_files") or {}
    expected_agg = str(appr.get("wheel_installed_payload_sha256", ""))
    if actual_files != expected_files:
        missing = sorted(set(expected_files) - set(actual_files))
        extra = sorted(set(actual_files) - set(expected_files))
        diffs = sorted(k for k in (set(expected_files) & set(actual_files)) if expected_files[k] != actual_files[k])
        _fail(f"Level-2 installed payload continuity violation for {whl.name}: missing={missing[:5]} extra={extra[:5]} diffs={diffs[:5]}")
    if actual_agg != expected_agg:
        _fail(f"Level-2 wheel_installed_payload_sha256 {actual_agg} != approved {expected_agg}")

    actual_di, actual_di_sha, actual_gen = compute_wheel_dist_info(whl)
    if actual_gen != expected_generator:
        _fail(f"Level-3 .dist-info/WHEEL Generator mismatch for {whl.name}: got {actual_gen!r} != locked {expected_generator!r}")
    expected_di_sha = str(appr.get("wheel_dist_info_sha256", ""))
    expected_di_files = appr.get("dist_info_files")
    if expected_di_files:
        if actual_di != expected_di_files:
            diffs = sorted(k for k in (set(expected_di_files) | set(actual_di)) if expected_di_files.get(k) != actual_di.get(k))
            _fail(f"Level-3 .dist-info metadata continuity violation for {whl.name}: diffs={diffs[:5]}")
    if expected_di_sha and actual_di_sha != expected_di_sha:
        _fail(f"Level-3 wheel_dist_info_sha256 {actual_di_sha} != approved {expected_di_sha}")

    return actual_agg, actual_di_sha, actual_gen


def _build_and_verify_dist(
    repo_root: Path,
    out_dir: Path,
    *,
    skip_double_build: bool = False,
    require_authoritative_archive_env: bool = False,
) -> dict[str, Any]:
    cfg = _load_upstreams_config(repo_root)
    appr, appr_sha = _load_approved_manifest(repo_root)
    tc, _lock_p, cons_p, _tw_cons_p = _load_toolchain_contract(repo_root)
    tc_info = _verify_build_toolchain(repo_root, require_authoritative_archive_env=require_authoritative_archive_env)
    epoch = int(cfg.get("source_date_epoch", CANONICAL_EPOCH))
    exp_gen = str(tc.get("expected_wheel_generator", "setuptools (80.9.0)"))

    if out_dir.exists():
        shutil.rmtree(out_dir)

    whl, sdist = _build_pair_canonical(repo_root, out_dir, epoch, cons_p)
    _check_archive_lf_and_layout(whl, sdist, cfg)
    whl_payload_sha, whl_di_sha, whl_gen = _verify_wheel_matches_approved(whl, appr, exp_gen)

    double_build_ok = True
    if not skip_double_build:
        with tempfile.TemporaryDirectory(prefix="canon_dbl_") as td2:
            whl2, sdist2 = _build_pair_canonical(repo_root, Path(td2) / "out2", epoch, cons_p)
            if _sha256_file(whl) != _sha256_file(whl2):
                _fail(f"Double-build wheel non-determinism: {_sha256_file(whl)} != {_sha256_file(whl2)}")
            if _sha256_file(sdist) != _sha256_file(sdist2):
                _fail(f"Double-build sdist non-determinism: {_sha256_file(sdist)} != {_sha256_file(sdist2)}")

    with tempfile.TemporaryDirectory(prefix="whl_from_sdist_") as td:
        td_p = Path(td)
        ext = td_p / "extracted"
        ext.mkdir(parents=True, exist_ok=True)
        with tarfile.open(sdist, "r:gz") as tf:
            if hasattr(tarfile, "data_filter"):
                tf.extractall(ext, filter="data")
            else:
                tf.extractall(ext)
        subdirs = [p for p in ext.iterdir() if p.is_dir()]
        if len(subdirs) != 1:
            _fail(f"Expected 1 top-level sdist directory, found {len(subdirs)}")
        wfs_whl = _build_wheel_only_canonical(subdirs[0], td_p / "wfs_out", epoch, cons_p)
        wfs_files, wfs_payload_sha = compute_wheel_installed_payload(wfs_whl)
        wfs_di, wfs_di_sha, wfs_gen = compute_wheel_dist_info(wfs_whl)
        direct_files, _ = compute_wheel_installed_payload(whl)
        if direct_files != wfs_files or wfs_payload_sha != whl_payload_sha:
            _fail(f"Wheel-from-sdist Level-2 payload mismatch: direct={whl_payload_sha} != wfs={wfs_payload_sha}")
        if wfs_gen != exp_gen or wfs_di_sha != whl_di_sha:
            _fail(f"Wheel-from-sdist Level-3 dist-info mismatch: direct={whl_di_sha} ({whl_gen}) != wfs={wfs_di_sha} ({wfs_gen})")

    whl_sha = _sha256_file(whl)
    sdist_sha = _sha256_file(sdist)
    lines = [
        f"{sdist_sha}  {sdist.name}",
        f"{whl_sha}  {whl.name}",
    ]
    (out_dir / "SHA256SUMS.txt").write_bytes(("\n".join(lines) + "\n").encode("utf-8"))

    tc_identity = {
        "python_version": tc_info["python_version"],
        "platform": tc_info["platform"],
        "zlib_version": tc_info["zlib_version"],
        "authoritative_archive_env": tc_info["authoritative_archive_env"],
        "packages": tc_info["packages"],
        "lockfile_sha256": tc_info["lockfile_sha256"],
        "constraints_sha256": tc_info["constraints_sha256"],
        "twine_constraints_sha256": tc_info["twine_constraints_sha256"],
        "wheel_generator": whl_gen,
    }
    approval_manifest = {
        "schema_version": "open-library-artifact-approval-manifest/v2",
        "repo": cfg["repo"],
        "dist_name": cfg["dist_name"],
        "version": cfg["version"],
        "source_git_commit_sha": _get_git_head_or_env(repo_root),
        "source_date_epoch": epoch,
        "build_python": tc_info["python_version"],
        "build_backend_versions": tc_info["packages"],
        "toolchain_identity": tc_identity,
        "dependency_pins": [
            {
                "repo": u["repo"],
                "dist_name": u["dist_name"],
                "version": u["version"],
                "bare_git_rev": u.get("bare_git_rev", ""),
                "expected_installed_payload_sha256": u.get("expected_installed_payload_sha256", ""),
            }
            for u in cfg.get("first_party_upstreams", [])
        ],
        "approved_payload_manifest_sha256": appr_sha,
        "wheel": whl.name,
        "sdist": sdist.name,
        "wheel_installed_payload_sha256": whl_payload_sha,
        "wheel_dist_info_sha256": whl_di_sha,
        "wheel_from_sdist_payload_sha256": wfs_payload_sha,
        "wheel_from_sdist_dist_info_sha256": wfs_di_sha,
        "wheel_archive_sha256": whl_sha,
        "sdist_archive_sha256": sdist_sha,
        "double_build_archive_byte_identical": double_build_ok,
        "continuity_levels": {
            "level_1_source_identity": _get_git_head_or_env(repo_root),
            "level_2_installed_file_payload_sha256": whl_payload_sha,
            "level_3_locked_dist_info_and_sdist_wheel_sha256": {
                "wheel_dist_info_sha256": whl_di_sha,
                "wheel_from_sdist_payload_sha256": wfs_payload_sha,
                "wheel_from_sdist_dist_info_sha256": wfs_di_sha,
                "wheel_generator": whl_gen,
            },
            "level_4_compressed_archive_sha256": {
                "wheel": whl_sha,
                "sdist": sdist_sha,
                "authoritative_zlib_1_3_1": tc_info["authoritative_archive_env"],
            },
        },
    }
    (out_dir / "ARTIFACT_APPROVAL_MANIFEST.json").write_bytes(
        (json.dumps(approval_manifest, indent=2, ensure_ascii=False, sort_keys=True) + "\n").encode("utf-8")
    )
    print("BUILD_AND_VERIFY_DIST_OK", json.dumps({
        "ok": True,
        "wheel": whl.name,
        "wheel_archive_sha256": whl_sha,
        "sdist": sdist.name,
        "sdist_archive_sha256": sdist_sha,
        "wheel_installed_payload_sha256": whl_payload_sha,
        "wheel_dist_info_sha256": whl_di_sha,
        "wheel_generator": whl_gen,
        "zlib_version": tc_info["zlib_version"],
        "authoritative_archive_env": tc_info["authoritative_archive_env"],
        "double_build_archive_byte_identical": double_build_ok,
    }, sort_keys=True))
    return approval_manifest


def _verify_approved_continuity(
    repo_root: Path,
    dist_dir: Path,
    *,
    expected_wheel_sha256: str = "",
    expected_sdist_sha256: str = "",
    require_authoritative_archive_env: bool = False,
    stage_publish_dir: Path | None = None,
) -> dict[str, Any]:
    """Fail-closed 4-level continuity check against tracked `.github/approved_payload_manifest.json` + toolchain contract."""
    cfg = _load_upstreams_config(repo_root)
    appr, appr_sha = _load_approved_manifest(repo_root)
    tc = _verify_toolchain_files_and_pyproject(repo_root)
    exp_gen = str(tc.get("expected_wheel_generator", "setuptools (80.9.0)"))

    sum_file = dist_dir / "SHA256SUMS.txt"
    man_file = dist_dir / "ARTIFACT_APPROVAL_MANIFEST.json"
    if not sum_file.is_file():
        _fail(f"Missing {sum_file}")
    if not man_file.is_file():
        _fail(f"Missing {man_file}")

    expected_sums: dict[str, str] = {}
    for line in sum_file.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        if len(parts) < 2:
            _fail(f"Malformed SHA256SUMS.txt line: {line!r}")
        expected_sums[Path(parts[1]).name] = parts[0].lower()

    dist_files = sorted(
        p.name for p in dist_dir.iterdir()
        if p.is_file() and p.name not in ("SHA256SUMS.txt", "ARTIFACT_APPROVAL_MANIFEST.json")
    )
    whls = [n for n in dist_files if n.endswith(".whl")]
    sds = [n for n in dist_files if n.endswith(".tar.gz")]
    if len(whls) != 1 or len(sds) != 1 or len(dist_files) != 2:
        _fail(f"Expected exactly 1 .whl and 1 .tar.gz in {dist_dir}, found {dist_files}")
    if sorted(expected_sums.keys()) != dist_files:
        _fail(f"SHA256SUMS.txt files {sorted(expected_sums.keys())} != dist_dir {dist_files}")

    whl_path = dist_dir / whls[0]
    sdist_path = dist_dir / sds[0]
    actual_whl_sha = _sha256_file(whl_path)
    actual_sdist_sha = _sha256_file(sdist_path)
    if actual_whl_sha != expected_sums[whls[0]]:
        _fail(f"Level-4 wheel archive SHA-256 mismatch vs SHA256SUMS.txt: {actual_whl_sha} != {expected_sums[whls[0]]}")
    if actual_sdist_sha != expected_sums[sds[0]]:
        _fail(f"Level-4 sdist archive SHA-256 mismatch vs SHA256SUMS.txt: {actual_sdist_sha} != {expected_sums[sds[0]]}")

    man = json.loads(man_file.read_text(encoding="utf-8"))
    if man.get("repo") != cfg["repo"] or man.get("dist_name") != cfg["dist_name"] or man.get("version") != cfg["version"]:
        _fail(f"ARTIFACT_APPROVAL_MANIFEST.json identity mismatch: {man.get('repo')}/{man.get('dist_name')}/{man.get('version')}")
    if man.get("approved_payload_manifest_sha256") != appr_sha:
        _fail(f"ARTIFACT_APPROVAL_MANIFEST.json approved_payload_manifest_sha256 {man.get('approved_payload_manifest_sha256')} != tracked {appr_sha}")
    if man.get("wheel_archive_sha256") != actual_whl_sha or man.get("sdist_archive_sha256") != actual_sdist_sha:
        _fail("Level-4 ARTIFACT_APPROVAL_MANIFEST.json archive SHA-256 disagrees with files in dist_dir")

    tc_id = man.get("toolchain_identity") or {}
    if tc_id.get("lockfile_sha256") != tc["lockfile_sha256"]:
        _fail(f"ARTIFACT_APPROVAL_MANIFEST.json lockfile_sha256 {tc_id.get('lockfile_sha256')} != tracked {tc['lockfile_sha256']}")
    if require_authoritative_archive_env and not bool(tc_id.get("authoritative_archive_env", False)):
        _fail(f"Level-4 authoritative_archive_env is False in ARTIFACT_APPROVAL_MANIFEST.json (zlib={tc_id.get('zlib_version')!r}); refusing non-authoritative compressed archive")

    actual_payload_sha, actual_di_sha, actual_gen = _verify_wheel_matches_approved(whl_path, appr, exp_gen)
    if man.get("wheel_installed_payload_sha256") != actual_payload_sha:
        _fail("Level-2 ARTIFACT_APPROVAL_MANIFEST.json wheel_installed_payload_sha256 disagrees with wheel payload")
    if man.get("wheel_dist_info_sha256") != actual_di_sha:
        _fail("Level-3 ARTIFACT_APPROVAL_MANIFEST.json wheel_dist_info_sha256 disagrees with wheel .dist-info")

    if expected_wheel_sha256.strip():
        if actual_whl_sha != expected_wheel_sha256.strip().lower():
            _fail(f"Level-4 operator expected_wheel_sha256 mismatch: actual {actual_whl_sha} != expected {expected_wheel_sha256.strip().lower()}")
    if expected_sdist_sha256.strip():
        if actual_sdist_sha != expected_sdist_sha256.strip().lower():
            _fail(f"Level-4 operator expected_sdist_sha256 mismatch: actual {actual_sdist_sha} != expected {expected_sdist_sha256.strip().lower()}")

    with zipfile.ZipFile(whl_path, "r") as zf:
        for zi in zf.infolist():
            if zi.date_time != CANONICAL_ZIP_DT or zi.create_system != 3 or zi.external_attr != (0o100644 << 16):
                _fail(f"Level-4 non-canonical ZipInfo metadata detected in {whl_path.name} member {zi.filename}: dt={zi.date_time} sys={zi.create_system} attr={oct(zi.external_attr)}")

    staged_files: list[str] = []
    if stage_publish_dir is not None:
        if stage_publish_dir.exists():
            shutil.rmtree(stage_publish_dir)
        stage_publish_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(whl_path, stage_publish_dir / whl_path.name)
        shutil.copy2(sdist_path, stage_publish_dir / sdist_path.name)
        staged_files = sorted(p.name for p in stage_publish_dir.iterdir() if p.is_file())

    res = {
        "ok": True,
        "repo": cfg["repo"],
        "wheel": whl_path.name,
        "wheel_archive_sha256": actual_whl_sha,
        "sdist": sdist_path.name,
        "sdist_archive_sha256": actual_sdist_sha,
        "wheel_installed_payload_sha256": actual_payload_sha,
        "wheel_dist_info_sha256": actual_di_sha,
        "wheel_generator": actual_gen,
        "approved_payload_manifest_sha256": appr_sha,
        "authoritative_archive_env": bool(tc_id.get("authoritative_archive_env", False)),
        "staged_publish_files": staged_files,
    }
    print("VERIFY_APPROVED_CONTINUITY_OK", json.dumps(res, sort_keys=True))
    return res


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Pass-5B metadata audit, split toolchain/twine lock verifier, deterministic builder, and 4-level continuity verifier.")
    ap.add_argument("--repo-root", default=".", help="Repository root directory")
    ap.add_argument("--verify-build-toolchain", action="store_true")
    ap.add_argument("--require-authoritative-archive-env", action="store_true")
    ap.add_argument("--check-source", action="store_true")
    ap.add_argument("--build-and-verify-dist", action="store_true")
    ap.add_argument("--skip-double-build", action="store_true")
    ap.add_argument("--outdir", default="release_dist")
    ap.add_argument("--verify-approved-continuity", action="store_true")
    ap.add_argument("--verify-checksums", action="store_true")
    ap.add_argument("--dist-dir", default="release_dist")
    ap.add_argument("--expected-wheel-sha256", default="")
    ap.add_argument("--expected-sdist-sha256", default="")
    ap.add_argument("--stage-publish-dir", default="")
    args = ap.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    ran = False
    if args.verify_build_toolchain:
        _verify_build_toolchain(repo_root, require_authoritative_archive_env=args.require_authoritative_archive_env)
        ran = True
    if args.check_source:
        _check_source(repo_root)
        ran = True
    if args.build_and_verify_dist:
        _build_and_verify_dist(
            repo_root,
            Path(args.outdir).resolve(),
            skip_double_build=args.skip_double_build,
            require_authoritative_archive_env=args.require_authoritative_archive_env,
        )
        ran = True
    if args.verify_approved_continuity or args.verify_checksums:
        stage_p = Path(args.stage_publish_dir).resolve() if args.stage_publish_dir else None
        _verify_approved_continuity(
            repo_root,
            Path(args.dist_dir).resolve(),
            expected_wheel_sha256=args.expected_wheel_sha256,
            expected_sdist_sha256=args.expected_sdist_sha256,
            require_authoritative_archive_env=args.require_authoritative_archive_env,
            stage_publish_dir=stage_p,
        )
        ran = True
    if not ran:
        _fail("Specify at least one of --verify-build-toolchain, --check-source, --build-and-verify-dist, --verify-approved-continuity")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
