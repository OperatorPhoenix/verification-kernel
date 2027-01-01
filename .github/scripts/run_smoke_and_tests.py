#!/usr/bin/env python3
"""Installed-Package Collision Immunity, Outside-Checkout Smoke & Unit Test Runner (Pass-5B).

Pure Python 3.10+ stdlib, zero bare `assert`s, UTF-8 NFC LF-only.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any


def _fail(msg: str) -> None:
    raise SystemExit(f"SMOKE_TEST_FAIL: {msg}")


def _get_venv_info(vpy: Path) -> dict[str, Any]:
    code = (
        "import json, sys, sysconfig\n"
        "print(json.dumps({"
        "'major': sys.version_info[0], "
        "'minor': sys.version_info[1], "
        "'purelib': sysconfig.get_paths()['purelib'], "
        "'scripts': sysconfig.get_paths()['scripts']"
        "}))\n"
    )
    res = subprocess.run([str(vpy), "-B", "-X", "utf8", "-c", code], capture_output=True, text=True, encoding="utf-8", check=False)
    if res.returncode != 0:
        _fail(f"Failed inspecting venv python {vpy}: {res.stderr}")
    return json.loads(res.stdout.strip().splitlines()[-1])


def _py_flags(major: int, minor: int) -> list[str]:
    if (major, minor) >= (3, 11):
        return ["-I", "-P", "-B", "-O", "-X", "utf8"]
    return ["-I", "-B", "-O", "-X", "utf8"]


def _inject_poison(purelib: Path, forbidden_tops: list[str]) -> list[str]:
    injected: list[str] = []
    for bad_pkg in forbidden_tops:
        target = purelib / bad_pkg
        marker = target / "__init__.py"
        if target.exists():
            if marker.is_file() and "POISON_COLLISION_GUARD" in marker.read_text(encoding="utf-8", errors="ignore"):
                injected.append(str(target))
                continue
            _fail(f"COLLISION: top-level {target} already exists in site-packages!")
        target.mkdir(parents=True, exist_ok=True)
        err_msg = f"POISON_COLLISION_GUARD: WRONG PYPI {bad_pkg.upper()} PACKAGE IMPORTED"
        marker.write_bytes(f"raise RuntimeError({err_msg!r})\n".encode("utf-8"))
        injected.append(str(target))
    return injected


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Verify continuity, inject poison guards, and run installed smoke & unit tests outside checkout.")
    ap.add_argument("--python", required=True)
    ap.add_argument("--config", default=".github/release_upstreams.json")
    ap.add_argument("--tests-dir", default="tests")
    ap.add_argument("--dist-dir", default="")
    ap.add_argument("--repo-root", default=".")
    args = ap.parse_args(argv)

    vpy = Path(args.python).resolve()
    cfg_path = Path(args.config).resolve()
    cfg = json.loads(cfg_path.read_text(encoding="utf-8"))
    tests_dir = Path(args.tests_dir).resolve()
    repo_root = Path(args.repo_root).resolve()
    if not tests_dir.is_dir():
        _fail(f"Missing tests directory: {tests_dir}")

    if args.dist_dir:
        vrm = cfg_path.parent / "scripts" / "verify_release_metadata.py"
        r_v = subprocess.run(
            [sys.executable, "-I", "-B", "-O", "-X", "utf8", str(vrm), "--repo-root", str(repo_root), "--verify-approved-continuity", "--dist-dir", str(Path(args.dist_dir).resolve())],
            capture_output=True, text=True, encoding="utf-8", check=False,
        )
        if r_v.returncode != 0:
            _fail(f"Approved continuity check failed before smoke tests:\n{r_v.stdout}\n{r_v.stderr}")

    vinfo = _get_venv_info(vpy)
    flags = _py_flags(int(vinfo["major"]), int(vinfo["minor"]))
    purelib = Path(vinfo["purelib"]).resolve()
    scripts_dir = Path(vinfo["scripts"]).resolve()
    poison_paths = _inject_poison(purelib, list(cfg.get("forbidden_top_level_dirs", ("theia", "physis", "genesis"))))

    env = os.environ.copy()
    env.pop("PYTHONPATH", None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONUTF8"] = "1"

    pkgs_to_check = [(cfg["py_pkg"], cfg["version"])] + [
        (u["py_pkg"], u["version"]) for u in cfg.get("first_party_upstreams", [])
    ]

    with tempfile.TemporaryDirectory(prefix=f"outside_smoke_{cfg['repo']}_") as outside_cwd:
        probe_code = (
            "import importlib, importlib.util, json, pathlib, sys\n"
            f"pkgs = {pkgs_to_check!r}\n"
            f"purelib = pathlib.Path({str(purelib)!r}).resolve()\n"
            f"repo_root = pathlib.Path({str(repo_root)!r}).resolve()\n"
            "loaded = {}\n"
            "for pkg_name, exp_ver in pkgs:\n"
            "    spec = importlib.util.find_spec(pkg_name)\n"
            "    if spec is None or not spec.origin:\n"
            "        raise SystemExit(f'Cannot locate installed package {pkg_name}')\n"
            "    origin = pathlib.Path(spec.origin).resolve()\n"
            "    if not str(origin).lower().startswith(str(purelib).lower()):\n"
            "        raise SystemExit(f'Package {pkg_name} imported from {origin}, NOT site-packages {purelib}')\n"
            "    if str(origin).lower().startswith(str(repo_root).lower()) and not str(purelib).lower().startswith(str(repo_root).lower()):\n"
            "        raise SystemExit(f'Package {pkg_name} leaked from source checkout {repo_root}')\n"
            "    mod = importlib.import_module(pkg_name)\n"
            "    ver = getattr(mod, '__version__', None)\n"
            "    if ver != exp_ver:\n"
            "        raise SystemExit(f'Version mismatch for {pkg_name}: {ver!r} != {exp_ver!r}')\n"
            "    loaded[pkg_name] = {'version': ver, 'origin': str(origin)}\n"
            "bad_mods = [m for m in ('torch', 'scipy', 'sympy', 'transformers') if m in sys.modules]\n"
            "if bad_mods:\n"
            "    raise SystemExit(f'Forbidden heavy dependency imported: {bad_mods}')\n"
            "print(json.dumps(loaded, sort_keys=True))\n"
        )
        r_probe = subprocess.run(
            [str(vpy), *flags, "-c", probe_code],
            cwd=outside_cwd, env=env, capture_output=True, text=True, encoding="utf-8", check=False,
        )
        if r_probe.returncode != 0:
            _fail(f"Installed-package import probe failed:\n{r_probe.stdout}\n{r_probe.stderr}")
        probe_out = json.loads(r_probe.stdout.strip().splitlines()[-1])

        cli_ok = False
        cli_cmd_display = ""
        cli_script = cfg.get("cli_script")
        smoke_module = cfg.get("smoke_module")
        smoke_args = list(cfg.get("smoke_cli_args") or [])
        if cli_script:
            exe_cands = [scripts_dir / f"{cli_script}.exe", scripts_dir / cli_script]
            exe = next((p for p in exe_cands if p.is_file()), None)
            if exe is None:
                _fail(f"Expected console script {cli_script!r} not found in {scripts_dir}")
            r_cli = subprocess.run(
                [str(exe), *smoke_args],
                cwd=outside_cwd, env=env, capture_output=True, text=True, encoding="utf-8", check=False,
            )
            if r_cli.returncode != 0:
                _fail(f"CLI smoke {exe.name} {smoke_args} failed (rc={r_cli.returncode}):\n{r_cli.stdout[-600:]}\n{r_cli.stderr[-600:]}")
            cli_ok = True
            cli_cmd_display = f"{exe.name} {' '.join(smoke_args)}".strip()
        elif smoke_module:
            r_mod = subprocess.run(
                [str(vpy), *flags, "-m", smoke_module, *smoke_args],
                cwd=outside_cwd, env=env, capture_output=True, text=True, encoding="utf-8", check=False,
            )
            if r_mod.returncode != 0:
                _fail(f"Module smoke -m {smoke_module} failed (rc={r_mod.returncode}):\n{r_mod.stdout[-600:]}\n{r_mod.stderr[-600:]}")
            cli_ok = True
            cli_cmd_display = f"python {' '.join(flags)} -m {smoke_module}"

        runner_code = (
            "import json, sys, unittest\n"
            f"tdir = {str(tests_dir)!r}\n"
            "suite = unittest.TestLoader().discover(start_dir=tdir, pattern='test_*.py')\n"
            "discovered = suite.countTestCases()\n"
            "if discovered <= 0:\n"
            "    raise SystemExit(f'ZERO_TESTS_DISCOVERED in {tdir}')\n"
            "result = unittest.TextTestRunner(verbosity=2, stream=sys.stdout).run(suite)\n"
            "summary = {"
            "'tests_discovered': discovered, "
            "'tests_run': result.testsRun, "
            "'failures': len(result.failures), "
            "'errors': len(result.errors), "
            "'skipped': len(result.skipped), "
            "'was_successful': result.wasSuccessful()"
            "}\n"
            "print('UNITTEST_SUMMARY_JSON ' + json.dumps(summary, sort_keys=True))\n"
            "if not result.wasSuccessful() or result.testsRun <= 0:\n"
            "    raise SystemExit(1)\n"
        )
        r_ut = subprocess.run(
            [str(vpy), *flags, "-c", runner_code],
            cwd=outside_cwd, env=env, capture_output=True, text=True, encoding="utf-8", check=False,
        )
        if r_ut.returncode != 0:
            _fail(f"Outside-checkout unittest suite failed:\n{r_ut.stdout[-1500:]}\n{r_ut.stderr[-1500:]}")
        ut_summary: dict[str, Any] | None = None
        for line in reversed(r_ut.stdout.splitlines()):
            if line.startswith("UNITTEST_SUMMARY_JSON "):
                ut_summary = json.loads(line.split(" ", 1)[1])
                break
        if ut_summary is None or ut_summary["tests_discovered"] <= 0 or ut_summary["tests_run"] <= 0:
            _fail(f"Invalid or zero-test unittest summary: {ut_summary}")

    report = {
        "ok": True,
        "repo": cfg["repo"],
        "python_version": f"{vinfo['major']}.{vinfo['minor']}",
        "python_flags": flags,
        "poison_guards": poison_paths,
        "import_probe": probe_out,
        "cli_smoke_ok": cli_ok,
        "cli_smoke_cmd": cli_cmd_display,
        "unittest": ut_summary,
    }
    print("SMOKE_AND_TESTS_OK", json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
