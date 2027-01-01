#!/usr/bin/env python3
"""Clean-Runner Transitive First-Party Upstream Wheelhouse Provisioner (Pass-5B).

Pure Python 3.10+ stdlib, zero bare `assert`s, UTF-8 NFC LF-only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile
from typing import Any


def _fail(msg: str) -> None:
    raise SystemExit(f"PROVISION_UPSTREAMS_FAIL: {msg}")


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    return _sha256_bytes(path.read_bytes())


def _wheel_installed_payload_sha256(whl: Path) -> str:
    installed: dict[str, str] = {}
    with zipfile.ZipFile(whl, "r") as zf:
        for name in sorted(zf.namelist()):
            if name.endswith("/") or ".dist-info/" in name:
                continue
            installed[name] = _sha256_bytes(zf.read(name))
    agg = json.dumps(installed, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return _sha256_bytes(agg)


def _resolve_git_remote(base_url: str, up_repo: str) -> str:
    base_p = Path(base_url)
    if base_p.is_dir():
        cands = [
            base_p / f"{up_repo}.git",
            base_p / "physis_family" / f"{up_repo}.git",
            base_p / "geodesic" / f"{up_repo}.git",
            base_p / up_repo,
        ]
        found = next((p for p in cands if p.is_dir()), None)
        if found is None:
            _fail(f"Upstream bare-Git repository {up_repo}.git not found under local base {base_p}")
        return str(found.resolve())
    return f"{base_url.rstrip('/')}/{up_repo}.git"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Provision verified transitive first-party upstream wheels from pinned Git commits using locked toolchain.")
    ap.add_argument("--config", default=".github/release_upstreams.json")
    ap.add_argument("--outdir", default=".provisioned_wheelhouse")
    ap.add_argument("--git-base-url", default="")
    ap.add_argument("--build-python", default="")
    args = ap.parse_args(argv)

    cfg = json.loads(Path(args.config).resolve().read_text(encoding="utf-8"))
    outdir = Path(args.outdir).resolve()
    outdir.mkdir(parents=True, exist_ok=True)
    base_url = (args.git_base_url or os.environ.get("OPEN_LIBRARY_GIT_BASE_URL") or f"https://github.com/{cfg['github_org']}").strip()
    build_py = Path(args.build_python).resolve() if args.build_python else Path(sys.executable).resolve()
    epoch = str(cfg.get("source_date_epoch", 1798761600))

    provisioned: list[dict[str, Any]] = []
    upstreams = cfg.get("first_party_upstreams", [])
    with tempfile.TemporaryDirectory(prefix="a2_provision_") as td:
        td_p = Path(td)
        for up in upstreams:
            up_repo = up["repo"]
            up_dist = up["dist_name"]
            up_ver = up["version"]
            up_rev = str(up.get("bare_git_rev", "")).strip()
            exp_payload = str(up.get("expected_installed_payload_sha256", "")).strip()
            if not re.fullmatch(r"[0-9a-f]{40}", up_rev):
                _fail(f"Missing or invalid 40-hex bare_git_rev for upstream {up_repo}: {up_rev!r}")
            if not re.fullmatch(r"[0-9a-f]{64}", exp_payload):
                _fail(f"Missing or invalid expected_installed_payload_sha256 for upstream {up_repo}: {exp_payload!r}")

            remote = _resolve_git_remote(base_url, up_repo)
            clone_dir = td_p / f"clone_{up_repo}"
            r_cl = subprocess.run(
                ["git", "-c", "core.autocrlf=false", "clone", "--no-checkout", remote, str(clone_dir)],
                capture_output=True, text=True, encoding="utf-8", check=False,
            )
            if r_cl.returncode != 0:
                _fail(f"git clone {remote} failed:\n{r_cl.stderr[-600:]}")
            r_co = subprocess.run(
                ["git", "-c", "core.autocrlf=false", "checkout", "--detach", up_rev],
                cwd=str(clone_dir), capture_output=True, text=True, encoding="utf-8", check=False,
            )
            if r_co.returncode != 0:
                _fail(f"git checkout {up_rev} in {up_repo} failed:\n{r_co.stderr[-600:]}")
            actual_rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=str(clone_dir), text=True).strip()
            if actual_rev != up_rev:
                _fail(f"Checked-out HEAD {actual_rev} != pinned {up_rev} for {up_repo}")

            up_appr_p = clone_dir / ".github" / "approved_payload_manifest.json"
            if not up_appr_p.is_file():
                _fail(f"Cloned upstream {up_repo}@{up_rev} missing .github/approved_payload_manifest.json")
            up_appr = json.loads(up_appr_p.read_text(encoding="utf-8"))
            if up_appr.get("wheel_installed_payload_sha256") != exp_payload:
                _fail(f"Cloned upstream {up_repo} approved_payload_manifest payload {up_appr.get('wheel_installed_payload_sha256')} != pinned {exp_payload}")

            up_vrm = clone_dir / ".github" / "scripts" / "verify_release_metadata.py"
            up_cons = clone_dir / ".github" / "release_build_toolchain.constraints.txt"
            if not up_vrm.is_file() or not up_cons.is_file():
                _fail(f"Cloned upstream {up_repo} missing verify_release_metadata.py or release_build_toolchain.constraints.txt")
            up_dist_out = td_p / f"dist_{up_repo}"
            env = os.environ.copy()
            env["SOURCE_DATE_EPOCH"] = epoch
            env["PIP_CONSTRAINT"] = str(up_cons)
            env["PYTHONDONTWRITEBYTECODE"] = "1"
            env["PYTHONUTF8"] = "1"
            r_bld = subprocess.run(
                [
                    str(build_py),
                    "-I",
                    "-B",
                    "-O",
                    "-X",
                    "utf8",
                    str(up_vrm),
                    "--repo-root",
                    str(clone_dir),
                    "--verify-build-toolchain",
                    "--build-and-verify-dist",
                    "--skip-double-build",
                    "--outdir",
                    str(up_dist_out),
                ],
                cwd=str(clone_dir), env=env, capture_output=True, text=True, encoding="utf-8", check=False,
            )
            if r_bld.returncode != 0:
                _fail(f"Building pinned upstream {up_repo}@{up_rev} failed:\n{r_bld.stdout[-800:]}\n{r_bld.stderr[-800:]}")
            whls = sorted(up_dist_out.glob("*.whl"))
            if len(whls) != 1:
                _fail(f"Expected 1 wheel from upstream {up_repo}, got {len(whls)}")
            whl = whls[0]
            built_payload = _wheel_installed_payload_sha256(whl)
            if built_payload != exp_payload:
                _fail(f"Built upstream {up_repo} wheel_installed_payload_sha256 {built_payload} != pinned {exp_payload}")

            dst = outdir / whl.name
            shutil.copy2(whl, dst)
            provisioned.append({
                "repo": up_repo,
                "dist_name": up_dist,
                "version": up_ver,
                "bare_git_rev": up_rev,
                "wheel": dst.name,
                "wheel_archive_sha256": _sha256_file(dst),
                "wheel_installed_payload_sha256": built_payload,
            })

    manifest = {
        "schema_version": "open-library-provisioned-wheelhouse/v2",
        "repo": cfg["repo"],
        "git_base_url": base_url,
        "build_python": str(build_py),
        "provisioned_count": len(provisioned),
        "upstreams": provisioned,
    }
    (outdir / "PROVISIONED_WHEELHOUSE_MANIFEST.json").write_bytes(
        (json.dumps(manifest, indent=2, ensure_ascii=False, sort_keys=True) + "\n").encode("utf-8")
    )
    print("PROVISION_UPSTREAMS_OK", json.dumps(manifest, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
