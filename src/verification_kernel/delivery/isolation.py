"""Unified process-isolation policy, audit hook, MetaPathFinder, and fresh-process runner (DL1)."""
from __future__ import annotations

from dataclasses import dataclass, field
from hashlib import sha256
import importlib.abc
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any, Mapping, Sequence

PINNED_URLLIB3_SHA256 = "2633bbdb69731e5ccb5cf4e4afd65605d86c7979cc5633126f50c92d5ad74a74"


class Denied(RuntimeError):
    """Raised when isolated execution attempts a forbidden import, read, socket, or spawn."""


@dataclass(frozen=True)
class IsolationPolicy:
    """Declarative sandbox policy replacing the six duplicated isolation harnesses."""

    denied_roots: tuple[Path, ...] = ()
    denied_import_prefixes: tuple[str, ...] = (
        "atlas_tools",
        "transformers",
        "safetensors",
        "causal_array_source",
        "language_program",
    )
    deny_network: bool = True
    deny_subprocess: bool = True
    activation_only: bool = False
    allow_pinned_urllib3_ipv6_probe: bool = False
    verify_package_files_sha256: bool = True
    single_thread_torch: bool = True
    int_max_str_digits: int = 0
    positive_control_probes: tuple[str, ...] = ("import", "socket", "denied_root")
    extra_allowed_roots: tuple[Path, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "denied_roots": [str(Path(p).resolve()) for p in self.denied_roots],
            "denied_import_prefixes": list(self.denied_import_prefixes),
            "deny_network": self.deny_network,
            "deny_subprocess": self.deny_subprocess,
            "activation_only": self.activation_only,
            "allow_pinned_urllib3_ipv6_probe": self.allow_pinned_urllib3_ipv6_probe,
            "verify_package_files_sha256": self.verify_package_files_sha256,
            "single_thread_torch": self.single_thread_torch,
            "int_max_str_digits": self.int_max_str_digits,
            "positive_control_probes": list(self.positive_control_probes),
            "extra_allowed_roots": [str(Path(p).resolve()) for p in self.extra_allowed_roots],
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "IsolationPolicy":
        return cls(
            denied_roots=tuple(Path(p) for p in data.get("denied_roots", ())),
            denied_import_prefixes=tuple(data.get("denied_import_prefixes", cls.denied_import_prefixes)),
            deny_network=bool(data.get("deny_network", True)),
            deny_subprocess=bool(data.get("deny_subprocess", True)),
            activation_only=bool(data.get("activation_only", False)),
            allow_pinned_urllib3_ipv6_probe=bool(data.get("allow_pinned_urllib3_ipv6_probe", False)),
            verify_package_files_sha256=bool(data.get("verify_package_files_sha256", True)),
            single_thread_torch=bool(data.get("single_thread_torch", True)),
            int_max_str_digits=int(data.get("int_max_str_digits", 0)),
            positive_control_probes=tuple(data.get("positive_control_probes", cls.positive_control_probes)),
            extra_allowed_roots=tuple(Path(p) for p in data.get("extra_allowed_roots", ())),
        )


def _is_under(path: Path, roots: Sequence[Path]) -> bool:
    return any(path == r or path.is_relative_to(r) for r in roots)


def install_isolation_guard(
    policy: IsolationPolicy,
    *,
    package_root: Path,
    runtime_meta: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Install MetaPathFinder + sys.addaudithook + positive controls in the current child process."""
    root = Path(package_root).resolve()
    denied = [Path(p).resolve() for p in policy.denied_roots]
    denied_prefixes = tuple(policy.denied_import_prefixes)
    attempts: list[str] = []
    local_metadata: list[str] = []
    blocked_runtime_probes: list[dict[str, Any]] = []
    state = {"booting": False}

    allowed_roots: list[Path] = []
    if policy.activation_only:
        allowed_roots.extend([root, Path(sys.base_prefix).resolve(), Path(tempfile.gettempdir()).resolve()])
        allowed_roots.extend(Path(p).resolve() for p in policy.extra_allowed_roots)
        if runtime_meta and isinstance(runtime_meta.get("dependencies"), dict):
            for dep in runtime_meta["dependencies"].values():
                if isinstance(dep, dict) and dep.get("parent"):
                    allowed_roots.append(Path(dep["parent"]).resolve())

    # Strip any denied path from sys.path before installing hooks.
    sys.path[:] = [
        entry
        for entry in sys.path
        if entry and not _is_under(Path(entry).resolve(), denied)
    ]

    class _ImportBlocker(importlib.abc.MetaPathFinder):
        def find_spec(self, fullname, path=None, target=None):
            top = fullname.split(".")[0]
            if policy.activation_only:
                blocked = fullname.startswith(("transformers.models.", "transformers.modeling_utils"))
            else:
                blocked = top in denied_prefixes or any(
                    fullname == p or fullname.startswith(p + ".") for p in denied_prefixes
                )
            if blocked:
                attempts.append("import:" + fullname)
                raise Denied(f"Forbidden import in isolated package: {fullname}")
            return None

    sys.meta_path.insert(0, _ImportBlocker())

    def _audit(event, values):
        if event in ("open", "os.listdir", "os.scandir") and values and isinstance(values[0], (str, bytes, os.PathLike)):
            path = Path(os.fsdecode(values[0])).resolve()
            if _is_under(path, denied):
                attempts.append(f"{event}:{path}")
                raise Denied("Undeclared worktree/repository access denied")
            if policy.activation_only:
                if path.suffix.lower() in (".safetensors", ".pt", ".pth", ".ckpt"):
                    attempts.append(f"checkpoint:{path}")
                    raise Denied("Original checkpoint access denied")
                special = path == Path(os.devnull).resolve() or (path.name.startswith("<") and path.name.endswith(">"))
                if not special and not _is_under(path, allowed_roots):
                    attempts.append(f"outside-runtime:{path}")
                    raise Denied("Undeclared activation/runtime dependency")
        if event == "socket.gethostname":
            local_metadata.append(event)
        elif policy.deny_network and event in ("socket.__new__", "socket.getaddrinfo", "socket.connect"):
            if (
                policy.allow_pinned_urllib3_ipv6_probe
                and state["booting"]
                and event == "socket.__new__"
                and tuple(values[1:]) == (23, 1, 0)
            ):
                frame = sys._getframe(1)
                while frame is not None:
                    file_path = Path(frame.f_code.co_filename)
                    if (
                        frame.f_code.co_name == "_has_ipv6"
                        and frame.f_locals.get("host") == "::1"
                        and file_path.as_posix().endswith("urllib3/util/connection.py")
                        and sha256(file_path.read_bytes()).hexdigest() == PINNED_URLLIB3_SHA256
                    ):
                        blocked_runtime_probes.append(
                            {
                                "event": event,
                                "function": "_has_ipv6",
                                "host": "::1",
                                "module_sha256": PINNED_URLLIB3_SHA256,
                                "outcome": "socket creation denied before network access",
                            }
                        )
                        raise Denied("Pinned import-time IPv6 probe remains blocked")
                    frame = frame.f_back
            attempts.append(event)
            raise Denied("Network access denied")
        if policy.deny_subprocess and event in ("subprocess.Popen", "os.system", "os.posix_spawn"):
            attempts.append(event)
            raise Denied("Subprocess execution denied")

    sys.addaudithook(_audit)

    # Run positive isolation controls before clearing attempts.
    controls: list[str] = []
    if "import" in policy.positive_control_probes and denied_prefixes:
        probe_mod = "transformers.models.denied" if policy.activation_only else denied_prefixes[0]
        try:
            __import__(probe_mod)
        except (Denied, ImportError):
            controls.append("import")
        else:
            raise AssertionError("Isolation import positive control failed")
    if "socket" in policy.positive_control_probes and policy.deny_network:
        try:
            __import__("socket").socket()
        except Denied:
            controls.append("socket")
        else:
            raise AssertionError("Isolation socket positive control failed")
    if "denied_root" in policy.positive_control_probes and denied:
        try:
            (denied[0] / "never-read").read_bytes()
        except Denied:
            controls.append("denied_root")
        else:
            raise AssertionError("Isolation denied_root positive control failed")
    attempts.clear()

    if policy.int_max_str_digits == 0:
        sys.set_int_max_str_digits(0)
    elif policy.int_max_str_digits > 0:
        sys.set_int_max_str_digits(policy.int_max_str_digits)

    return {
        "controls": controls,
        "attempts": attempts,
        "local_metadata": local_metadata,
        "blocked_runtime_probes": blocked_runtime_probes,
        "state": state,
    }


def invoke_isolated(
    package_root: Path | str,
    requests: Sequence[Mapping[str, Any]],
    *,
    policy: IsolationPolicy = IsolationPolicy(),
    timeout: float | None = 120.0,
) -> dict[str, Any]:
    """Execute one or more requests against a self-contained package in an isolated fresh child."""
    root = Path(package_root).resolve()
    payload = {
        "root": str(root),
        "policy": policy.to_dict(),
        "requests": list(requests),
    }
    worker_path = Path(__file__).with_name("worker.py")
    env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "PYTHONSTARTUP")}
    env["PYTHONNOUSERSITE"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        [sys.executable, "-B", "-I", str(worker_path), "--oneshot"],
        input=json.dumps(payload),
        text=True,
        capture_output=True,
        cwd=str(root),
        env=env,
        timeout=timeout,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Isolated package invocation failed (rc={proc.returncode}): {proc.stderr or proc.stdout}")
    return json.loads(proc.stdout)
