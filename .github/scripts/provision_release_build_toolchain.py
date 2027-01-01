#!/usr/bin/env python3
"""Authoritative Hash-Locked Release-Build Toolchain & Dedicated Python-3.12 Twine Provisioner (Pass-5B).

Creates genuinely fresh isolated environments directly from tracked `.github/release_*`:
  1. `.build_venv` — installed strictly via `pip install --require-hashes --no-deps --only-binary=:all:
     --force-reinstall -r .github/release_build_toolchain.lock.txt` with build-only `PIP_CONSTRAINT`
     (`.github/release_build_toolchain.constraints.txt`, 100% Python 3.10-3.13 compatible, ZERO `--upgrade`!).
  2. `.twine_venv` (unless `--skip-twine`) — isolated verifier venv created from `--twine-base-python`
     (defaults to `sys.executable`), unconditionally refusing Python `< 3.11` (and enforcing exact `(3, 12)`
     when `--require-ci-twine-python` is set on CI/release jobs), installing `twine==7.0.0` constrained
     STRICTLY by `-c .github/release_twine_verifier.constraints.txt` (with `PIP_CONSTRAINT` overridden
     to `.github/release_twine_verifier.constraints.txt` for that command).
  3. Immediately invokes `.github/scripts/verify_release_metadata.py --verify-build-toolchain` inside
     `.build_venv` with `SOURCE_DATE_EPOCH=1798761600` and build-only `PIP_CONSTRAINT` exported!

Pure Python 3.10+ stdlib, zero bare `assert`s, UTF-8 NFC LF-only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any


def _fail(msg: str) -> None:
    raise SystemExit(f"PROVISION_TOOLCHAIN_FAIL: {msg}")


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _venv_python(venv_dir: Path) -> Path:
    win_py = venv_dir / "Scripts" / "python.exe"
    if win_py.is_file():
        return win_py
    nix_py = venv_dir / "bin" / "python"
    if nix_py.is_file():
        return nix_py
    _fail(f"Could not locate python executable inside venv {venv_dir}")
    return nix_py


def _query_python_version_tuple(py_exe: Path) -> tuple[int, int, int]:
    r = subprocess.run(
        [str(py_exe), "-B", "-c", "import json, sys; print(json.dumps(list(sys.version_info[:3])))"],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    if r.returncode != 0:
        _fail(f"Unable to query version of twine base python {py_exe}: {r.stderr}")
    ver = json.loads(r.stdout.strip().splitlines()[-1])
    return int(ver[0]), int(ver[1]), int(ver[2])


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Provision hash-locked .build_venv and dedicated .twine_venv (Pass-5B).")
    ap.add_argument("--repo-root", default=".")
    ap.add_argument("--build-venv", default=".build_venv")
    ap.add_argument("--twine-venv", default=".twine_venv")
    ap.add_argument("--twine-base-python", default="", help="Base Python interpreter for .twine_venv (defaults to sys.executable; must be >=3.11, exact 3.12 under --require-ci-twine-python)")
    ap.add_argument("--require-ci-twine-python", action="store_true", help="Enforce exact Python 3.12 for .twine_venv on CI/release verification jobs")
    ap.add_argument("--wheelhouse", default="", help="Optional offline wheelhouse dir (or env RELEASE_TOOLCHAIN_WHEELHOUSE)")
    ap.add_argument("--skip-twine", action="store_true")
    ap.add_argument("--require-authoritative-archive-env", action="store_true")
    args = ap.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    gh = repo_root / ".github"
    tc_json_p = gh / "release_build_toolchain.json"
    lock_p = gh / "release_build_toolchain.lock.txt"
    cons_p = gh / "release_build_toolchain.constraints.txt"
    tw_cons_p = gh / "release_twine_verifier.constraints.txt"
    vrm_p = gh / "scripts" / "verify_release_metadata.py"
    for p in (tc_json_p, lock_p, cons_p, tw_cons_p, vrm_p):
        if not p.is_file():
            _fail(f"Missing required toolchain contract file: {p}")

    tc = json.loads(tc_json_p.read_text(encoding="utf-8"))
    if _sha256_file(lock_p) != tc.get("lockfile_sha256"):
        _fail(f"Lockfile SHA-256 mismatch: {lock_p.name} was modified relative to release_build_toolchain.json")
    if _sha256_file(cons_p) != tc.get("constraints_sha256"):
        _fail(f"Build constraints SHA-256 mismatch: {cons_p.name} was modified relative to release_build_toolchain.json")
    if _sha256_file(tw_cons_p) != tc.get("twine_constraints_sha256"):
        _fail(f"Twine verifier constraints SHA-256 mismatch: {tw_cons_p.name} was modified relative to release_build_toolchain.json")

    # Validate Twine base interpreter BEFORE creating any venvs if --skip-twine is NOT passed
    twine_base_py = Path(args.twine_base_python).resolve() if args.twine_base_python else Path(sys.executable).resolve()
    twine_ver_tuple: tuple[int, int, int] | None = None
    if not args.skip_twine:
        twine_ver_tuple = _query_python_version_tuple(twine_base_py)
        if twine_ver_tuple[:2] < (3, 11):
            _fail(
                f"Twine 7.0.0 verifier requires Python >=3.11 (got {twine_ver_tuple[0]}.{twine_ver_tuple[1]}.{twine_ver_tuple[2]}): "
                f"pass --skip-twine on Python 3.10 runtime matrix jobs and run twine check on the dedicated Python 3.12 verification job"
            )
        if args.require_ci_twine_python:
            req_tw_str = str(tc.get("twine_verification_python_version", "3.12"))
            req_parts = tuple(int(x) for x in req_tw_str.split(".")[:2])
            if twine_ver_tuple[:2] != req_parts:
                _fail(
                    f"--require-ci-twine-python requires exact Python {req_tw_str}, "
                    f"got {twine_ver_tuple[0]}.{twine_ver_tuple[1]}.{twine_ver_tuple[2]} ({twine_base_py})"
                )

    wh_str = (args.wheelhouse or os.environ.get("RELEASE_TOOLCHAIN_WHEELHOUSE", "")).strip()
    index_args: list[str] = []
    if wh_str:
        wh_p = Path(wh_str).resolve()
        if not wh_p.is_dir():
            _fail(f"Specified toolchain wheelhouse does not exist: {wh_p}")
        index_args = ["--no-index", "--find-links", str(wh_p)]

    build_venv = Path(args.build_venv).resolve()
    r_v = subprocess.run([sys.executable, "-m", "venv", "--clear", str(build_venv)], capture_output=True, text=True, encoding="utf-8", check=False)
    if r_v.returncode != 0:
        _fail(f"Creating .build_venv failed:\n{r_v.stdout[-800:]}\n{r_v.stderr[-800:]}")
    build_py = _venv_python(build_venv)

    build_env = os.environ.copy()
    build_env["SOURCE_DATE_EPOCH"] = str(tc["source_date_epoch"])
    build_env["PIP_CONSTRAINT"] = str(cons_p)
    build_env["PYTHONDONTWRITEBYTECODE"] = "1"
    build_env["PYTHONUTF8"] = "1"

    cmd_install = [
        str(build_py),
        "-m",
        "pip",
        "install",
        "--disable-pip-version-check",
        "--no-cache-dir",
        "--require-hashes",
        "--no-deps",
        "--only-binary=:all:",
        "--force-reinstall",
        *index_args,
        "-r",
        str(lock_p),
    ]
    r_in = subprocess.run(cmd_install, env=build_env, capture_output=True, text=True, encoding="utf-8", check=False)
    if r_in.returncode != 0:
        _fail(f"Hash-locked build toolchain install failed:\n{r_in.stdout[-1200:]}\n{r_in.stderr[-1200:]}")

    cmd_ver = [
        str(build_py),
        "-I",
        "-B",
        "-O",
        "-X",
        "utf8",
        str(vrm_p),
        "--repo-root",
        str(repo_root),
        "--verify-build-toolchain",
    ]
    if args.require_authoritative_archive_env:
        cmd_ver.append("--require-authoritative-archive-env")
    r_chk = subprocess.run(cmd_ver, cwd=str(repo_root), env=build_env, capture_output=True, text=True, encoding="utf-8", check=False)
    if r_chk.returncode != 0:
        _fail(f"Build toolchain verification failed:\n{r_chk.stdout[-1000:]}\n{r_chk.stderr[-1000:]}")

    twine_py_str = ""
    if not args.skip_twine:
        twine_venv = Path(args.twine_venv).resolve()
        r_tv = subprocess.run([str(twine_base_py), "-m", "venv", "--clear", str(twine_venv)], capture_output=True, text=True, encoding="utf-8", check=False)
        if r_tv.returncode != 0:
            _fail(f"Creating .twine_venv failed:\n{r_tv.stdout[-800:]}\n{r_tv.stderr[-800:]}")
        twine_py = _venv_python(twine_venv)
        tw_ver = tc["twine_verifier"]["version"]
        tw_env = os.environ.copy()
        tw_env["PIP_CONSTRAINT"] = str(tw_cons_p)
        tw_env["PYTHONDONTWRITEBYTECODE"] = "1"
        tw_env["PYTHONUTF8"] = "1"
        cmd_tw = [
            str(twine_py),
            "-m",
            "pip",
            "install",
            "--disable-pip-version-check",
            "--no-cache-dir",
            "--only-binary=:all:",
            *index_args,
            "-c",
            str(tw_cons_p),
            f"twine=={tw_ver}",
        ]
        r_ti = subprocess.run(cmd_tw, env=tw_env, capture_output=True, text=True, encoding="utf-8", check=False)
        if r_ti.returncode != 0:
            _fail(f"Constrained twine=={tw_ver} install failed:\n{r_ti.stdout[-1000:]}\n{r_ti.stderr[-1000:]}")
        twine_py_str = str(twine_py)

    out: dict[str, Any] = {
        "ok": True,
        "build_venv": str(build_venv),
        "build_python": str(build_py),
        "twine_python": twine_py_str,
        "twine_skipped": bool(args.skip_twine),
        "twine_base_python_version": ".".join(str(x) for x in twine_ver_tuple) if twine_ver_tuple else "",
        "lockfile_sha256": tc["lockfile_sha256"],
        "constraints_sha256": tc["constraints_sha256"],
        "twine_constraints_sha256": tc["twine_constraints_sha256"],
        "source_date_epoch": tc["source_date_epoch"],
    }
    print("PROVISION_TOOLCHAIN_OK", json.dumps(out, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
