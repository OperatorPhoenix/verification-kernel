"""Unified isolated package worker supporting oneshot and persistent JSON-line modes (DL1)."""
from __future__ import annotations

import argparse
from fractions import Fraction
from hashlib import sha256
import importlib
import json
from pathlib import Path
import sys
from typing import Any

from .isolation import IsolationPolicy, install_isolation_guard


def _plain(value: Any) -> Any:
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, set):
        return sorted(value)
    if isinstance(value, Path):
        return str(value)
    if hasattr(value, "tolist"):
        return value.tolist()
    raise TypeError(type(value).__name__)


def _verify_manifest_files(root: Path) -> None:
    manifest_path = root / "package-files.json"
    if not manifest_path.is_file():
        return
    files = json.loads(manifest_path.read_bytes())
    for rel_name, expected in files.items():
        path = (root / rel_name).resolve()
        if not path.is_relative_to(root) or not path.is_file():
            raise ValueError(f"Missing or escaped package file: {rel_name}")
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"Exported package file differs: {rel_name}")


def _load_package_target(root: Path) -> Any:
    spec_path = root / "PACKAGE_SPEC.json"
    if not spec_path.is_file():
        raise ValueError(f"Missing PACKAGE_SPEC.json in {root}")
    spec = json.loads(spec_path.read_bytes())
    for candidate in (root / "engine", root, root / "source"):
        if candidate.is_dir() and str(candidate) not in sys.path:
            sys.path.insert(0, str(candidate))
    module = importlib.import_module(spec["entry_module"])
    symbol = getattr(module, spec["entry_symbol"])
    if callable(symbol):
        try:
            return symbol(root)
        except TypeError:
            return symbol()
    return symbol


def _dispatch(target: Any, request: dict[str, Any]) -> Any:
    if hasattr(target, "request"):
        return target.request(request)
    if hasattr(target, "dispatch"):
        return target.dispatch(request)
    if callable(target):
        return target(request)
    raise TypeError("Package entry target exposes neither request(), dispatch(), nor __call__()")


def run_persistent_worker(package_root: Path | str, *, policy: IsolationPolicy) -> None:
    """Run a persistent JSON-line worker bound to one self-contained package directory."""
    root = Path(package_root).resolve()
    runtime_file = root / "RUNTIME.json"
    runtime_meta = json.loads(runtime_file.read_bytes()) if runtime_file.is_file() else {}
    guard = install_isolation_guard(policy, package_root=root, runtime_meta=runtime_meta)
    if policy.verify_package_files_sha256:
        _verify_manifest_files(root)
    if policy.single_thread_torch and "torch" in sys.modules:
        torch_mod = sys.modules["torch"]
        torch_mod.set_num_threads(1)
        torch_mod.set_flush_denormal(False)
    guard["state"]["booting"] = True
    try:
        target = _load_package_target(root)
    finally:
        guard["state"]["booting"] = False
    print(
        json.dumps(
            {
                "ready": True,
                "root": str(root),
                "isolation_probes": guard["controls"],
                "forbidden_attempts": guard["attempts"],
            }
        ),
        flush=True,
    )
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        try:
            result = _dispatch(target, json.loads(line))
            receipt = {"status": "complete", "result": result, "forbidden_attempts": guard["attempts"]}
        except (ValueError, TypeError, KeyError) as exc:
            receipt = {"status": "refused", "reason": str(exc), "forbidden_attempts": guard["attempts"]}
        print(json.dumps(receipt, default=_plain, allow_nan=False), flush=True)


def _run_oneshot() -> int:
    config = json.load(sys.stdin)
    root = Path(config["root"]).resolve()
    policy = IsolationPolicy.from_dict(config.get("policy", {}))
    runtime_file = root / "RUNTIME.json"
    runtime_meta = json.loads(runtime_file.read_bytes()) if runtime_file.is_file() else {}
    guard = install_isolation_guard(policy, package_root=root, runtime_meta=runtime_meta)
    if policy.verify_package_files_sha256:
        _verify_manifest_files(root)
    guard["state"]["booting"] = True
    try:
        target = _load_package_target(root)
    finally:
        guard["state"]["booting"] = False
    answers = []
    for req in config.get("requests", []):
        try:
            answers.append({"status": "complete", "result": _dispatch(target, req)})
        except (ValueError, TypeError, KeyError) as exc:
            answers.append({"status": "refused", "reason": str(exc), "error_type": type(exc).__name__})
    response = {
        "protocol": "atlas-delivery-worker/v1",
        "answers": answers,
        "isolation": {
            "controls": guard["controls"],
            "forbidden_attempts": guard["attempts"],
            "allowed_local_metadata": sorted(set(guard["local_metadata"])),
            "blocked_runtime_probes": guard["blocked_runtime_probes"],
        },
    }
    print(json.dumps(response, default=_plain, allow_nan=False), flush=True)
    if guard["attempts"]:
        return 2
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oneshot", action="store_true")
    parser.add_argument("--root", type=Path)
    parser.add_argument("--deny", action="append", default=[])
    args = parser.parse_args()
    if args.oneshot:
        return _run_oneshot()
    root = (args.root or Path.cwd()).resolve()
    policy = IsolationPolicy(denied_roots=tuple(Path(p) for p in args.deny))
    run_persistent_worker(root, policy=policy)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
