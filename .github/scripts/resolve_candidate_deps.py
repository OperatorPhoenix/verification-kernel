#!/usr/bin/env python3
"""Controlled Clean-Runner Candidate & TestPyPI Dependency Resolver (Pass-5B).

Pure Python 3.10+ stdlib, zero bare `assert`s, UTF-8 NFC LF-only.
"""
from __future__ import annotations

import argparse
from email.parser import Parser
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile
from typing import Any


def _fail(msg: str) -> None:
    raise SystemExit(f"RESOLVE_DEPS_FAIL: {msg}")


def _norm_dist(name: str) -> str:
    return re.sub(r"[-_.]+", "-", name.strip()).lower()


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    return _sha256_bytes(path.read_bytes())


def _parse_req_name(req_line: str) -> str:
    base = req_line.split(";", 1)[0].strip()
    m = re.match(r"^([A-Za-z0-9][A-Za-z0-9._-]*)", base)
    return _norm_dist(m.group(1)) if m else ""


def _read_wheel_metadata(whl: Path) -> tuple[dict[str, Any], list[str], str]:
    installed: dict[str, str] = {}
    with zipfile.ZipFile(whl, "r") as zf:
        names = [n for n in zf.namelist() if not n.endswith("/")]
        meta_files = [n for n in names if n.endswith(".dist-info/METADATA")]
        if len(meta_files) != 1:
            _fail(f"Expected 1 METADATA in {whl.name}, found {meta_files}")
        raw = zf.read(meta_files[0]).decode("utf-8", errors="replace")
        msg = Parser().parsestr(raw)
        tops = sorted({n.split("/", 1)[0] for n in names if ".dist-info/" not in n})
        for n in sorted(names):
            if ".dist-info/" not in n:
                installed[n] = _sha256_bytes(zf.read(n))
        agg_payload = _sha256_bytes(json.dumps(installed, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8"))
        info = {
            "name": _norm_dist(msg.get("Name", "")),
            "version": (msg.get("Version") or "").strip(),
            "license": (msg.get("License") or msg.get("License-Expression") or "").strip(),
            "home_page": (msg.get("Home-page") or "").strip(),
            "project_urls": list(msg.get_all("Project-URL") or []),
            "requires_dist": list(msg.get_all("Requires-Dist") or []),
        }
        return info, tops, agg_payload


def _verify_first_party_wheel(
    whl: Path,
    *,
    expected_dist: str,
    expected_version: str,
    expected_repo_url: str,
    expected_license: str,
    forbidden_tops: set[str],
    expected_installed_payload_sha256: str = "",
    expected_sha256_map: dict[str, str] | None = None,
) -> dict[str, Any]:
    meta, tops, agg_payload = _read_wheel_metadata(whl)
    if meta["name"] != _norm_dist(expected_dist):
        _fail(f"Wheel {whl.name} Name={meta['name']!r} != expected {_norm_dist(expected_dist)!r}")
    if meta["version"] != expected_version:
        _fail(f"Stale or mismatched version for {expected_dist}: wheel has {meta['version']!r}, expected {expected_version!r}")
    for bad_top in forbidden_tops:
        if bad_top in tops:
            _fail(f"COLLISION: wheel {whl.name} contains forbidden top-level directory {bad_top}/: {tops}")

    all_urls = [meta["home_page"], *meta["project_urls"]]
    if expected_repo_url not in " ".join(all_urls):
        _fail(f"Provenance mismatch / possible spoof for {expected_dist} ({whl.name}): expected {expected_repo_url!r} in {all_urls!r}")

    if expected_license and expected_license not in meta["license"]:
        with zipfile.ZipFile(whl, "r") as zf:
            meta_file = next(n for n in zf.namelist() if n.endswith(".dist-info/METADATA"))
            raw_meta = zf.read(meta_file).decode("utf-8", errors="replace")
        if expected_license not in raw_meta:
            _fail(f"License mismatch for {whl.name}: expected {expected_license!r}")

    if expected_installed_payload_sha256 and agg_payload != expected_installed_payload_sha256:
        _fail(f"Installed payload hash mismatch for {whl.name}: actual {agg_payload} != approved {expected_installed_payload_sha256}")

    sha = _sha256_file(whl)
    if expected_sha256_map:
        exp_sha = expected_sha256_map.get(whl.name)
        if exp_sha is None:
            _fail(f"Wheel {whl.name} not present in expected SHA256 lockfile")
        if sha != exp_sha:
            _fail(f"SHA-256 mismatch for upstream wheel {whl.name}: expected {exp_sha}, got {sha}")

    return {
        "dist": expected_dist,
        "version": meta["version"],
        "wheel": whl.name,
        "wheel_archive_sha256": sha,
        "wheel_installed_payload_sha256": agg_payload,
        "top_levels": tops,
        "repository_url": expected_repo_url,
    }


def _load_sha256_map(sha_file: Path | None) -> dict[str, str]:
    if sha_file is None:
        return {}
    if not sha_file.is_file():
        _fail(f"Missing --expected-sha256-file: {sha_file}")
    out: dict[str, str] = {}
    for line in sha_file.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        if len(parts) >= 2 and re.fullmatch(r"[0-9a-fA-F]{64}", parts[0]):
            out[Path(parts[1]).name] = parts[0].lower()
    return out


def _find_matching_wheels_in_dir(directory: Path, dist_name: str, exact_version: str | None = None) -> list[Path]:
    if not directory.is_dir():
        return []
    norm_prefix = _norm_dist(dist_name).replace("-", "_")
    matches: list[Path] = []
    for p in sorted(directory.glob("*.whl")):
        stem_parts = p.name.split("-")
        if len(stem_parts) < 3:
            continue
        if _norm_dist(stem_parts[0]).replace("-", "_") != norm_prefix:
            continue
        if exact_version is not None and stem_parts[1] != exact_version:
            continue
        matches.append(p)
    return matches


def _fetch_from_index(vpy: Path, dist_spec: str, index_arg: str, dest_dir: Path, *, no_deps: bool) -> Path:
    idx_path = Path(index_arg)
    if idx_path.is_dir():
        m = re.match(r"^([A-Za-z0-9._-]+)==([A-Za-z0-9._+-]+)$", dist_spec)
        if m:
            found = _find_matching_wheels_in_dir(idx_path, m.group(1), m.group(2))
            if not found:
                any_found = _find_matching_wheels_in_dir(idx_path, m.group(1), None)
                if any_found:
                    _fail(f"Only stale/mismatched wheels found in {idx_path} for {dist_spec}: {[p.name for p in any_found]}")
                _fail(f"Missing required wheel {dist_spec} in simulated index {idx_path}")
        else:
            found = _find_matching_wheels_in_dir(idx_path, _parse_req_name(dist_spec), None)
            if not found:
                _fail(f"Missing third-party wheel {dist_spec} in simulated index {idx_path}")
        dst = dest_dir / found[-1].name
        shutil.copy2(found[-1], dst)
        return dst

    cmd = [str(vpy), "-m", "pip", "download", "--only-binary=:all:", "--index-url", index_arg, "--dest", str(dest_dir)]
    if no_deps:
        cmd.append("--no-deps")
    cmd.append(dist_spec)
    res = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", check=False)
    if res.returncode != 0:
        _fail(f"pip download {dist_spec} from {index_arg} failed:\n{res.stdout[-800:]}\n{res.stderr[-800:]}")
    found = _find_matching_wheels_in_dir(dest_dir, _parse_req_name(dist_spec), None)
    if not found:
        _fail(f"pip download succeeded for {dist_spec} but no matching wheel found in {dest_dir}")
    return found[-1]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Controlled clean-runner dependency resolver (Pass-5B).")
    ap.add_argument("--mode", required=True, choices=("git-pinned", "wheelhouse", "testpypi", "pypi"))
    ap.add_argument("--isolated-no-deps", action="store_true")
    ap.add_argument("--target-wheel", required=True)
    ap.add_argument("--python", required=True)
    ap.add_argument("--build-python", default="")
    ap.add_argument("--config", default=".github/release_upstreams.json")
    ap.add_argument("--git-base-url", default="")
    ap.add_argument("--wheelhouse", default="")
    ap.add_argument("--third-party-wheelhouse", default="")
    ap.add_argument("--testpypi-index", default="https://test.pypi.org/simple/")
    ap.add_argument("--pypi-index", default="https://pypi.org/simple/")
    ap.add_argument("--expected-sha256-file", default="")
    ap.add_argument("--skip-third-party-if-installed", action="store_true")
    args = ap.parse_args(argv)

    cfg_path = Path(args.config).resolve()
    if not cfg_path.is_file():
        _fail(f"Missing config {cfg_path}")
    cfg = json.loads(cfg_path.read_text(encoding="utf-8"))
    target_whl = Path(args.target_wheel).resolve()
    vpy = Path(args.python).resolve()
    if not target_whl.is_file():
        _fail(f"Missing target wheel: {target_whl}")
    if not vpy.is_file():
        _fail(f"Missing target venv python: {vpy}")

    first_party_set = {_norm_dist(d) for d in cfg["all_first_party_dists"]}
    forbidden_dists = {_norm_dist(d) for d in cfg["forbidden_collision_dists"]}
    forbidden_tops = set(cfg["forbidden_top_level_dirs"])
    trusted_third_party = {_norm_dist(d) for d in cfg["trusted_third_party_dists"]}
    sha_map = _load_sha256_map(Path(args.expected_sha256_file).resolve() if args.expected_sha256_file else None)

    appr_target_payload = ""
    appr_p = cfg_path.parent / "approved_payload_manifest.json"
    if appr_p.is_file():
        appr_target_payload = str(json.loads(appr_p.read_text(encoding="utf-8")).get("wheel_installed_payload_sha256", ""))

    target_verified = _verify_first_party_wheel(
        target_whl,
        expected_dist=cfg["dist_name"],
        expected_version=cfg["version"],
        expected_repo_url=cfg["repository_url"],
        expected_license=cfg["license_spdx"],
        forbidden_tops=forbidden_tops,
        expected_installed_payload_sha256=appr_target_payload,
        expected_sha256_map=sha_map,
    )
    target_meta, _, _ = _read_wheel_metadata(target_whl)
    declared_upstreams = {_norm_dist(u["dist_name"]): u for u in cfg.get("first_party_upstreams", [])}
    needed_third_party: list[str] = []

    for req_line in target_meta["requires_dist"]:
        req_name = _parse_req_name(req_line)
        if not req_name:
            continue
        if req_name in forbidden_dists:
            _fail(f"FORBIDDEN COLLISION DEPENDENCY {req_name!r} in {target_whl.name}: {req_line!r}")
        if ";" in req_line and re.search(r"\bextra\s*==", req_line.split(";", 1)[1]):
            continue
        if req_name in first_party_set:
            if req_name not in declared_upstreams:
                _fail(f"Undeclared first-party dependency {req_name!r} in {target_whl.name}")
        elif req_name in trusted_third_party:
            needed_third_party.append(req_line.split(";", 1)[0].strip())
        else:
            _fail(f"Unclassified / untrusted dependency {req_name!r} in {target_whl.name}: {req_line!r}")

    with tempfile.TemporaryDirectory(prefix="a2_stage_") as td:
        td_p = Path(td)
        stage_dir = td_p / "verified_staging"
        stage_dir.mkdir(parents=True, exist_ok=True)
        staged_target = stage_dir / target_whl.name
        shutil.copy2(target_whl, staged_target)

        effective_wh = Path(args.wheelhouse).resolve() if args.wheelhouse else None
        if args.mode == "git-pinned" and cfg.get("first_party_upstreams"):
            prov_dir = td_p / "provisioned_wh"
            prov_script = cfg_path.parent / "scripts" / "provision_upstream_wheelhouse.py"
            if not prov_script.is_file():
                _fail(f"Missing {prov_script}")
            cmd_p = [sys.executable, "-I", "-B", "-O", "-X", "utf8", str(prov_script), "--config", str(cfg_path), "--outdir", str(prov_dir)]
            if args.git_base_url:
                cmd_p.extend(["--git-base-url", args.git_base_url])
            if args.build_python:
                cmd_p.extend(["--build-python", str(Path(args.build_python).resolve())])
            r_prov = subprocess.run(cmd_p, capture_output=True, text=True, encoding="utf-8", check=False)
            if r_prov.returncode != 0:
                _fail(f"git-pinned provisioning failed:\n{r_prov.stdout[-800:]}\n{r_prov.stderr[-800:]}")
            effective_wh = prov_dir

        staged_wheels_ordered: list[Path] = []
        resolved_upstreams: list[dict[str, Any]] = []
        for up in cfg.get("first_party_upstreams", []):
            up_dist = up["dist_name"]
            up_ver = up["version"]
            up_url = up["repository_url"]
            up_exp_payload = str(up.get("expected_installed_payload_sha256", ""))
            if args.mode in ("git-pinned", "wheelhouse"):
                if effective_wh is None or not effective_wh.is_dir():
                    _fail(f"Missing wheelhouse directory for mode={args.mode} (needed by {up_dist})")
                cands = _find_matching_wheels_in_dir(effective_wh, up_dist, up_ver)
                if not cands:
                    any_cands = _find_matching_wheels_in_dir(effective_wh, up_dist, None)
                    if any_cands:
                        _fail(f"Stale/mismatched upstream wheel in {effective_wh} for {up_dist}=={up_ver}: {[p.name for p in any_cands]}")
                    _fail(f"Missing upstream wheel {up_dist}=={up_ver} in {effective_wh}")
                cand_whl = stage_dir / cands[-1].name
                shutil.copy2(cands[-1], cand_whl)
            elif args.mode == "testpypi":
                cand_whl = _fetch_from_index(vpy, f"{up_dist}=={up_ver}", args.testpypi_index, stage_dir, no_deps=True)
            else:
                cand_whl = _fetch_from_index(vpy, f"{up_dist}=={up_ver}", args.pypi_index, stage_dir, no_deps=True)

            up_verif = _verify_first_party_wheel(
                cand_whl,
                expected_dist=up_dist,
                expected_version=up_ver,
                expected_repo_url=up_url,
                expected_license=cfg["license_spdx"],
                forbidden_tops=forbidden_tops,
                expected_installed_payload_sha256=up_exp_payload,
                expected_sha256_map=sha_map,
            )
            up_meta, _, _ = _read_wheel_metadata(cand_whl)
            for req_line in up_meta["requires_dist"]:
                r_nm = _parse_req_name(req_line)
                if r_nm in forbidden_dists:
                    _fail(f"FORBIDDEN COLLISION DEPENDENCY {r_nm!r} in upstream {cand_whl.name}")
                if ";" in req_line and re.search(r"\bextra\s*==", req_line.split(";", 1)[1]):
                    continue
                if r_nm in trusted_third_party and r_nm not in {_parse_req_name(x) for x in needed_third_party}:
                    needed_third_party.append(req_line.split(";", 1)[0].strip())
            resolved_upstreams.append(up_verif)
            staged_wheels_ordered.append(cand_whl)

        resolved_third_party: list[str] = []
        tp_dirs = [Path(d).resolve() for d in (args.third_party_wheelhouse, args.wheelhouse) if d]
        for tp_req in needed_third_party:
            tp_name = _parse_req_name(tp_req)
            if args.skip_third_party_if_installed:
                chk = subprocess.run(
                    [str(vpy), "-B", "-c", f"import importlib.metadata as m; print(m.version({tp_name!r}))"],
                    capture_output=True, text=True, check=False,
                )
                if chk.returncode == 0 and chk.stdout.strip():
                    resolved_third_party.append(f"{tp_name}=={chk.stdout.strip()} (preinstalled)")
                    continue
            found_local: list[Path] = []
            for td_dir in tp_dirs:
                found_local = _find_matching_wheels_in_dir(td_dir, tp_name, None)
                if found_local:
                    break
            if found_local:
                dst = stage_dir / found_local[-1].name
                shutil.copy2(found_local[-1], dst)
                resolved_third_party.append(dst.name)
                staged_wheels_ordered.insert(0, dst)
            else:
                tp_whl = _fetch_from_index(vpy, tp_req, args.pypi_index, stage_dir, no_deps=False)
                resolved_third_party.append(tp_whl.name)
                staged_wheels_ordered.insert(0, tp_whl)

        staged_wheels_ordered.append(staged_target)
        if args.isolated_no_deps:
            install_cmd = [str(vpy), "-m", "pip", "install", "--no-index", "--no-deps", *[str(p) for p in staged_wheels_ordered]]
        else:
            install_cmd = [str(vpy), "-m", "pip", "install", "--no-index", "--find-links", str(stage_dir), str(staged_target)]

        r_inst = subprocess.run(install_cmd, capture_output=True, text=True, encoding="utf-8", check=False)
        if r_inst.returncode != 0:
            _fail(f"pip install failed:\n{r_inst.stdout[-1000:]}\n{r_inst.stderr[-1000:]}")

        r_chk = subprocess.run([str(vpy), "-m", "pip", "check"], capture_output=True, text=True, encoding="utf-8", check=False)
        if r_chk.returncode != 0:
            _fail(f"pip check failed:\n{r_chk.stdout}\n{r_chk.stderr}")

    receipt = {
        "ok": True,
        "mode": args.mode,
        "isolated_no_deps": bool(args.isolated_no_deps),
        "target": target_verified,
        "first_party_upstreams": resolved_upstreams,
        "trusted_third_party": resolved_third_party,
        "pip_check": "PASS",
    }
    print("RESOLVE_DEPS_OK", json.dumps(receipt, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
