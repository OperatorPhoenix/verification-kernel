"""Unified isolated package client replacing per-family automatic_*client/reader templates (DL1)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any, Mapping

import hashlib


def _verify_package_manifest(root: Path) -> dict[str, Any]:
    """Fail-closed stdlib SHA-256 verification for optional `package-files.json`."""
    manifest_path = root / "package-files.json"
    raw = json.loads(manifest_path.read_text(encoding="utf-8"))
    files_map = raw.get("files", raw) if isinstance(raw, dict) else {}
    verified: dict[str, str] = {}
    if isinstance(files_map, dict):
        for rel, expected in sorted(files_map.items()):
            if not isinstance(expected, str):
                continue
            fp = (root / rel).resolve()
            if not fp.is_file():
                raise ValueError(f"Missing declared package file: {rel}")
            actual = hashlib.sha256(fp.read_bytes()).hexdigest()
            if actual != expected:
                raise ValueError(f"Package file digest mismatch for {rel}: {actual} != {expected}")
            verified[str(rel)] = actual
    return {"manifest": str(manifest_path), "verified_files": len(verified)}
from .isolation import IsolationPolicy, invoke_isolated


class PackageClient:
    """Client for self-contained ATLAS packages supporting persistent or oneshot isolated execution."""

    def __init__(
        self,
        root: Path | str,
        *,
        policy: IsolationPolicy | None = None,
        persistent: bool = False,
        verify_on_open: bool = True,
    ):
        self.root = Path(root).resolve()
        self.policy = policy or IsolationPolicy()
        self.persistent = persistent
        self._proc: subprocess.Popen[str] | None = None
        self.custody = _verify_package_manifest(self.root) if (verify_on_open and (self.root / "package-files.json").is_file()) else None

    def __enter__(self) -> "PackageClient":
        if self.persistent:
            self._start_worker()
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        self.close()

    def _start_worker(self) -> None:
        if self._proc is not None:
            return
        worker_path = Path(__file__).with_name("worker.py")
        cmd = [sys.executable, "-B", "-I", str(worker_path), "--root", str(self.root)]
        for denied in self.policy.denied_roots:
            cmd.extend(["--deny", str(Path(denied).resolve())])
        env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "PYTHONSTARTUP")}
        env["PYTHONNOUSERSITE"] = "1"
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        self._proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(self.root),
            env=env,
        )
        if not (self._proc.stdout is not None):
            raise AssertionError('self._proc.stdout is not None')
        ready_line = self._proc.stdout.readline()
        if not ready_line:
            err = self._proc.stderr.read() if self._proc.stderr else ""
            self.close()
            raise RuntimeError(f"Persistent package worker exited during startup: {err}")
        ready = json.loads(ready_line)
        if not ready.get("ready"):
            self.close()
            raise RuntimeError(f"Persistent package worker not ready: {ready}")

    def close(self) -> None:
        if self._proc is not None:
            try:
                if self._proc.stdin:
                    self._proc.stdin.close()
                self._proc.wait(timeout=5.0)
            finally:
                if self._proc.poll() is None:
                    self._proc.kill()
                self._proc = None

    def request(self, payload: Mapping[str, Any], *, audit_store: Any | None = None) -> dict[str, Any]:
        """Dispatch a single request, optionally recording a content-addressed custody receipt."""

        def _exec(req: Mapping[str, Any]) -> dict[str, Any]:
            if self.persistent:
                self._start_worker()
                if not (self._proc is not None and self._proc.stdin is not None and self._proc.stdout is not None):
                    raise AssertionError('self._proc is not None and self._proc.stdin is not None and self._proc.stdout is not None')
                self._proc.stdin.write(json.dumps(dict(req), allow_nan=False) + "\n")
                self._proc.stdin.flush()
                reply = json.loads(self._proc.stdout.readline())
                if reply.get("status") == "refused":
                    raise ValueError(reply.get("reason", "Refused by package worker"))
                return reply["result"]
            out = invoke_isolated(self.root, [dict(req)], policy=self.policy)
            answer = out["answers"][0]
            if answer["status"] == "refused":
                raise ValueError(answer.get("reason", "Refused by isolated package"))
            return answer["result"]

        if audit_store is not None:
            return audit_store.record(_exec, dict(payload))
        return _exec(payload)

    def read_blind(
        self,
        raw_source: Path | str,
        *,
        action: str = "recover",
        requirements: Mapping[str, Any] | None = None,
        audit_store: Any | None = None,
    ) -> dict[str, Any]:
        """Execute a blind readback request against a raw source path with optional receipt custody."""
        req: dict[str, Any] = {"action": action, "source": str(Path(raw_source).resolve())}
        if requirements is not None:
            req["requirements"] = dict(requirements)
        return self.request(req, audit_store=audit_store)
