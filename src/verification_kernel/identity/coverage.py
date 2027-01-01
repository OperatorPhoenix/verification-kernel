"""identity/coverage.py — the coverage compiler + dirt classifier (CERT-COVERAGE, the r_identity half).

`compile_coverage` recomputes the applicable FM §19.9 `r_identity` residual from a FROZEN record and
refuses missing / conflated / unbound load-bearing dirt while recording pinned/unrelated dirt (FM §5
contract items 9–12). It composes the E/T/C census by FLAG (`--fm-coverage-check`), never by import —
that census is `_check_fm_coverage.py`'s and lives in another gate module.

The compiler is a PURE FUNCTION of the record (it reads the carried `dirty_paths` snapshot, never live
git), which is what makes item 10 (historical-green pinning) enforceable.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Mapping

from .record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION, IdentityRecord

# napkin 10: a dirty-window re-execution tie is a cross-run tie; the sanctioned floor is 1e-9
# (a byte-identical tie is 0.0; [182] tied the science fields at exactly 0). <= this clears the window.
_REEXEC_FLOOR = 1e-9


@dataclass(frozen=True)
class DirtReport:
    load_bearing: tuple
    unrelated: tuple
    pinned: tuple
    refusals: tuple


@dataclass(frozen=True)
class CoverageReport:
    ok: bool
    r_identity: Mapping
    refusals: tuple
    pinned: tuple
    void: object = None

    def has(self, code: str) -> bool:
        return any(code == r or r.startswith(code) for r in self.refusals)


def stamps_equivalent(a: IdentityRecord, b: IdentityRecord) -> bool:
    """The record-grain scorer check (LIFTS protocol.stamps.stamps_equivalent): equivalent iff code_tree
    identical and neither code_dirty. A doc-only commit between the two records is equivalent by
    construction — the native default that retires the --allow-stamps ceremony."""
    if not getattr(a, "code_tree", None) or not getattr(b, "code_tree", None):
        return False
    return a.code_tree == b.code_tree and not a.code_dirty and not b.code_dirty


def invariants_equivalent(a: IdentityRecord, b: IdentityRecord) -> bool:
    """napkin 31 class 3: bind two records by their InvariantSummary within the declared tolerance,
    ACROSS a numerical-environment difference (threads/BLAS). Raw-byte identity (digest equality) is the
    wrong equivalence class here and would falsely refuse."""
    ia = {inv.name: inv for inv in a.invariants}
    ib = {inv.name: inv for inv in b.invariants}
    if not ia or set(ia) != set(ib):
        return False
    for name, va in ia.items():
        vb = ib[name]
        tol = max(va.tolerance, vb.tolerance)
        if len(va.values) != len(vb.values):
            return False
        if any(abs(p - q) > tol for p, q in zip(va.values, vb.values)):
            return False
    return True


def _under_atlas(path):
    return path == "atlas_tools" or path.startswith("atlas_tools/")


def _imported(path, imported_paths):
    for ip in imported_paths:
        ip = ip.rstrip("/")
        if path == ip or path.startswith(ip + "/"):
            return True
    return False


def classify_dirt(record, imported_paths=()) -> DirtReport:
    """napkin 7e mechanized. load-bearing = dirty AND under atlas_tools/ AND imported by the run: it must
    be clean or carry a RECORDED reexec_tie (proof b). unrelated (docs/, non-imported) passes with its
    path recorded as the identity + irrelevance. Committed head movement (proof a) is resolved at the
    record grain by stamps_equivalent (equal code_tree ⇒ equivalent regardless of repo_head)."""
    tie = record.reexec_tie or {}
    load_bearing, unrelated, pinned, refusals = [], [], [], []
    for path in record.dirty_paths:
        if _under_atlas(path) and _imported(path, imported_paths):
            load_bearing.append(path)
            t = tie.get(path)
            if t is None or t > _REEXEC_FLOOR:
                refusals.append(f"load_bearing_dirt:{path}")
            else:
                pinned.append(path)               # a recorded re-execution tie clears the window
        else:
            unrelated.append(path)                # recorded identity + irrelevance = PASS
    return DirtReport(tuple(load_bearing), tuple(unrelated), tuple(pinned), tuple(refusals))


def _conflation_refusals(m: Mapping):
    """A raw-dict serialization must keep the load-bearing identities SEPARATE (FM §5 item 9). A merged
    `commit` (repo/source) or `dtype` (stored/read) field is a conflation refusal."""
    r = []
    if "commit" in m and not ("repo_head" in m and "code_tree" in m):
        r.append("conflated_repo_source_identity")
    if "dtype" in m and not ("stored_dtype" in m and "read_dtype" in m):
        r.append("conflated_precision_identity")
    return r


def compile_coverage(record, *, imported_paths=(), prior=None) -> CoverageReport:
    """Recompute r_identity and refuse conflated/unbound/load-bearing-dirt records. `prior` supplies the
    parent record for the thread-drift check; `imported_paths` scopes load-bearing dirt."""
    r_identity = {}

    # (0) a raw-dict serialization: enforce SEPARATE identities (item 9) before anything else
    if isinstance(record, Mapping):
        conf = _conflation_refusals(record)
        if conf:
            for c in conf:
                r_identity[c] = "CONFLATED"
            return CoverageReport(False, r_identity, tuple(conf), (), void=None)
        return CoverageReport(False, {"malformed": "not_an_IdentityRecord"},
                              ("malformed_record",), (), void="VOID(malformed_record)")
    if not isinstance(record, IdentityRecord):
        return CoverageReport(False, {"malformed": type(record).__name__},
                              ("malformed_record",), (), void="VOID(malformed_record)")

    refusals, pinned = [], []

    # (0b) identity-family vocabulary + schema agreement (shared authority with lifts/; FM.767 §55.13).
    # A member name outside IDENTITY_MEMBERS is a silent divergence from the shared certificate universe.
    for k in record.identity_binding:
        if k not in IDENTITY_MEMBERS:
            refusals.append(f"unknown_identity_member:{k}")
            r_identity[f"unknown_identity_member:{k}"] = k
    if record.identity_schema_version != IDENTITY_SCHEMA_VERSION:
        refusals.append("identity_schema_version_mismatch")
        r_identity["identity_schema_version_mismatch"] = record.identity_schema_version

    # (1) UNBOUND load-bearing fields (item 9) — incl. name-without-hash and value-closed/identity-open
    for fname, status in record.bindings.items():
        if status == "UNBOUND":
            refusals.append(f"unbound:{fname}")
            r_identity[f"unbound:{fname}"] = "UNBOUND"

    # (2) dtype / kernel (§62 / E49)
    if record.precision.deployed_dtype is not None and record.grade == "read":
        refusals.append("deployed_dtype_on_read")
        r_identity["deployed_dtype_on_read"] = record.precision.deployed_dtype

    # (3) thread-config drift (napkin 4) — a TRAINED artifact against its prior only
    if prior is not None and record.grade == "trained":
        a_env, p_env = record.numerical_env, prior.numerical_env
        if (a_env.omp_num_threads, a_env.mkl_num_threads) != (p_env.omp_num_threads, p_env.mkl_num_threads):
            refusals.append("thread_config_drift_trained")
            r_identity["thread_config_drift_trained"] = (
                (p_env.omp_num_threads, p_env.mkl_num_threads),
                (a_env.omp_num_threads, a_env.mkl_num_threads))

    # (4) byte-tie vs cross-path tolerance contract (napkin 10)
    for inv in record.invariants:
        if inv.tolerance == 0.0 and not inv.code_path_identical:
            refusals.append(f"zero_tolerance_cross_path:{inv.name}")
            r_identity[f"zero_tolerance_cross_path:{inv.name}"] = inv.name

    # (5) load-bearing dirt (napkin 7e)
    dirt = classify_dirt(record, imported_paths)
    refusals.extend(dirt.refusals)
    pinned.extend(dirt.pinned)
    pinned.extend(dirt.unrelated)
    for d in dirt.refusals:
        r_identity[d] = "DIRTY_LOAD_BEARING"

    # (6) historical-green pinning (item 10) — pinned iff a weights hash or an `artifact` identity is bound
    if (record.recorded_result == "green" and record.weights_sha256 is None
            and not record.identity_binding.get("artifact")):
        refusals.append("historical_green_unpinned")
        r_identity["historical_green_unpinned"] = "HISTORICAL"

    ok = not refusals
    if ok:
        r_identity.setdefault("r_identity", 0.0)
    return CoverageReport(ok, r_identity, tuple(refusals), tuple(pinned), void=None)
