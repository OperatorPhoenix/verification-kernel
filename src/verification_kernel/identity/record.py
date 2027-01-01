"""identity/record.py — the typed run-identity record (CERT-IDENTITY, run-queue rank 1).

The identity fields required by `FORWARD_MECHANICS_RUN_QUEUE.md` §2 rank 1 (FM §19.1/§19.9/§52/§62)
already exist scattered across `protocol/stamps.py` (the s27 code-scoped stamp), `protocol/manifest.py`
(sha256 provenance), `atoms.emit_json_report` (env/checkpoint hashes), and `mechanisms/bf16*` (§62 dtype),
but no single record BINDS them with each identity kept SEPARATE (FM §5 contract item 9). This module is
that record. It LIFTS `stamps.engine_stamp` for the executable-source fields and `manifest.manifest_digest`
for the canonical freeze; it does NOT re-hash. Nothing in stamps.py/manifest.py/atoms.py is edited.

The record is frozen and JSON-serializable; every load-bearing field carries a `bindings[field]` status:
  BOUND    recomputed and verified
  PINNED   declared irrelevant, identity + irrelevance recorded
  UNBOUND  load-bearing but unverified — a refusal at compile time
  NA       not applicable to this grade of run
The compiler (`identity/coverage.py`) is a pure function of a RECORDED record — `engine_identity` reads
live git only to PRODUCE one, so a historical record re-scores identically forever (FM §5 item 10).
"""
from __future__ import annotations

import os
import platform
import subprocess
from dataclasses import asdict, dataclass, field
from typing import Mapping

from ..protocol.stamps import engine_stamp          # LIFT: the s27 code-scoped stamp
from ..protocol.manifest import manifest_digest      # LIFT: canonical-JSON sha256 freeze

# The identity-certificate member universe = the variable-map's split of FM.767 (proof book §55.13:
# "Source frame, consumer, committee, metric, branch, reference object, artifact, and policy identity
# carry an independent r_identity"). NINE members. `reference` (the truth/reference-object identity,
# also §61.7 guard 11's "truth identities") is sourced from FM.767's PRIMARY enumeration pending the
# map lane's amendment — the landed identity.binding node currently drops it; `controller` is NOT a
# member (it is state: controller.memory / selector.state). Shared VERBATIM with the lifts/ lane.
IDENTITY_MEMBERS = ("source", "frame", "consumer", "committee", "branch",
                    "metric", "artifact", "reference", "policy")
IDENTITY_SCHEMA_VERSION = "fm767-1"                  # the member-set's own lifecycle, not the map registry version


@dataclass(frozen=True)
class PrecisionContext:
    """§62 / E49 — stored vs read vs native-deployment dtype; attn_impl is the kernel identity (napkin 0)."""
    stored_dtype: str
    read_dtype: str
    deployed_dtype: str | None = None
    attn_impl: str = "eager"


@dataclass(frozen=True)
class NumericalEnvironment:
    """napkin 31 class 2 (numerical environment) + napkin 4 (fp32 TRAINING determinism is thread-local)."""
    python: str
    torch: str | None
    numpy: str | None
    transformers: str | None
    platform: str
    device: str = "cpu"
    omp_num_threads: int | None = None
    mkl_num_threads: int | None = None


@dataclass(frozen=True)
class InvariantSummary:
    """napkin 31 class 3 — a rounded canonical summary with a DECLARED tolerance contract.

    `tolerance == 0.0` is legal ONLY when `code_path_identical` (napkin 10 / [211] A1: a byte-identical
    code path ties at 0.0; a cross-path tie floors at ~1e-9 and a 0.0 bar HALTs falsely)."""
    name: str
    kind: str                       # "spectral" | "projector" | "scalar"
    values: tuple
    tolerance: float
    code_path_identical: bool


@dataclass(frozen=True)
class IdentityRecord:
    # (A) repository / DOCUMENT identity — moves on ANY commit incl. docs
    repo_head: str
    repo_dirty: bool
    # (B) executable-SOURCE identity — fixed by doc-only commits (LIFTED from stamps.engine_stamp)
    code_tree: str
    code_dirty: bool
    # (F) runtime / device / kernel / dtype (§62)
    numerical_env: NumericalEnvironment
    precision: PrecisionContext
    # per-field binding status (FM §5 item 9 — separateness is enforced by the compiler)
    bindings: Mapping[str, str]
    # (C) model / weights — §62.1: a name WITHOUT a hash is not an identity
    model_id: str | None = None
    weights_sha256: str | None = None
    revision: str | None = None
    # (D) corpus / checkpoint
    corpus_digest: str | None = None
    checkpoint_ids: tuple = ()
    # (E) optimizer / RNG (threads live in NumericalEnvironment)
    optimizer_spec: str | None = None
    rng_semantics: str | None = None
    # (G) the FM.767 identity family — a member -> identity digest map keyed by IDENTITY_MEMBERS
    #     (caller metadata, UNBOUND until independently bound: FM.477). Names bind VERBATIM to the
    #     variable-map identity.binding vocabulary so the lifts/ lane can carry identity digests here.
    identity_binding: Mapping[str, str] = field(default_factory=dict)
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    # (H) the three napkin-31 equivalence classes made explicit
    invariants: tuple = ()
    # discriminators / snapshots
    grade: str = "read"                       # "read" | "trained" | "deployment"
    dirty_paths: tuple = ()                   # the carried porcelain snapshot (pure-function compiler, Q5)
    reexec_tie: Mapping[str, float] | None = None   # a RECORDED [182] byte-tie; never computed here (Q3)
    recorded_result: str | None = None        # "green" | "red" | None (FM §5 item 10 historical pinning)

    def digest(self) -> str:
        """The canonical-JSON sha256 freeze (LIFTS protocol.manifest.manifest_digest)."""
        return manifest_digest(asdict(self))


# ── producer: recompute a record from live git + supplied artifacts ────────────────────────────────
def _versions():
    def _v(mod):
        try:
            return __import__(mod).__version__
        except Exception:
            return None
    return _v("torch"), _v("numpy"), _v("transformers")


def _numerical_env(device="cpu"):
    """Mirrors atoms.emit_json_report's env capture (those helpers are nested-in-fn, not importable),
    plus the OMP/MKL thread config napkin 4 requires and atoms omits."""
    torch_v, numpy_v, tf_v = _versions()
    omp = os.environ.get("OMP_NUM_THREADS")
    mkl = os.environ.get("MKL_NUM_THREADS")
    return NumericalEnvironment(
        python=platform.python_version(), torch=torch_v, numpy=numpy_v, transformers=tf_v,
        platform=platform.platform(), device=device,
        omp_num_threads=int(omp) if omp else None,
        mkl_num_threads=int(mkl) if mkl else None,
    )


def _porcelain_paths(repo):
    """The dirty-path snapshot, carried on the record so the compiler stays a pure function (Q5)."""
    out = subprocess.run(["git", "-C", repo, "status", "--porcelain"],
                         capture_output=True, text=True).stdout
    paths = []
    for line in out.splitlines():
        if not line.strip():
            continue
        p = line[3:]                              # strip the two-char XY status + separator
        if " -> " in p:                           # a rename: take the new path
            p = p.split(" -> ", 1)[1]
        paths.append(p.strip().strip('"'))
    return tuple(paths)


def engine_identity(repo, *, model_id=None, weights_sha256=None, revision=None,
                    corpus_digest=None, checkpoint_ids=(), optimizer_spec=None, rng_semantics=None,
                    identity_binding=None, invariants=(),
                    stored_dtype="fp32", read_dtype="fp64", deployed_dtype=None, attn_impl="eager",
                    grade="read", recorded_result=None, reexec_tie=None, device="cpu") -> IdentityRecord:
    """Recompute the record from live git + supplied artifacts. Unsupplied load-bearing bindings are
    stamped UNBOUND; absent optional fields NA — never silently omitted."""
    st = engine_stamp(repo)                        # LIFT: repo head/dirty + code_tree/code_dirty
    bindings = {}
    if model_id is None:
        bindings["model_id"] = "NA"
        bindings["weights_sha256"] = "NA"
    elif weights_sha256:
        bindings["model_id"] = "BOUND"
        bindings["weights_sha256"] = "BOUND"
    else:                                          # §62.1: a name without a hash is not an identity
        bindings["model_id"] = "UNBOUND"
        bindings["weights_sha256"] = "UNBOUND"
    bindings["precision"] = "BOUND"                # a typed record records the full §62 triple => drift acknowledged
    if grade == "read":
        bindings["threads"] = "BOUND"              # fp64 reads are thread-invariant (napkin 4)
    else:
        bindings["threads"] = "BOUND" if os.environ.get("OMP_NUM_THREADS") else "UNBOUND"
    identity_binding = dict(identity_binding or {})
    for k in identity_binding:                     # FM.477: identity-family members are caller metadata
        bindings.setdefault(k, "UNBOUND")
    return IdentityRecord(
        repo_head=st["head"], repo_dirty=st["dirty"], code_tree=st["code_tree"], code_dirty=st["code_dirty"],
        numerical_env=_numerical_env(device),
        precision=PrecisionContext(stored_dtype, read_dtype, deployed_dtype, attn_impl),
        bindings=bindings, model_id=model_id, weights_sha256=weights_sha256, revision=revision,
        corpus_digest=corpus_digest, checkpoint_ids=tuple(checkpoint_ids), optimizer_spec=optimizer_spec,
        rng_semantics=rng_semantics, identity_binding=identity_binding,
        invariants=tuple(invariants), grade=grade, dirty_paths=_porcelain_paths(repo),
        reexec_tie=reexec_tie, recorded_result=recorded_result,
    )
