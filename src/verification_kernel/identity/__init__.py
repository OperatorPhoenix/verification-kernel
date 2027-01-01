"""atlas_tools.identity — the run-identity record + coverage compiler (CERT-IDENTITY / CERT-COVERAGE).

Run-queue rank 1 (FORWARD_MECHANICS_RUN_QUEUE.md §2; FM §19.1/§19.9/§52/§62). A typed, serializable
record that keeps repository/document, executable-source, model/weights, corpus/checkpoint,
optimizer/RNG/thread, runtime/device/kernel/dtype (§62/E49), and frame/consumer/artifact (FM.477)
identities as SEPARATE fields, plus a compiler that refuses conflated/unbound load-bearing dirt while
recording pinned/unrelated dirt. Lifts protocol/stamps + protocol/manifest; see docs/IDENTITY_PLAN.md.
Gate: `python -m atlas_tools._check_identity` (--identity-check, INFRA).
"""
from .record import (
    IDENTITY_MEMBERS,
    IDENTITY_SCHEMA_VERSION,
    IdentityRecord,
    InvariantSummary,
    NumericalEnvironment,
    PrecisionContext,
    engine_identity,
)
from .coverage import (
    CoverageReport,
    DirtReport,
    classify_dirt,
    compile_coverage,
    invariants_equivalent,
    stamps_equivalent,
)

__all__ = [
    "IdentityRecord", "PrecisionContext", "NumericalEnvironment", "InvariantSummary", "engine_identity",
    "IDENTITY_MEMBERS", "IDENTITY_SCHEMA_VERSION",
    "CoverageReport", "DirtReport", "compile_coverage", "classify_dirt", "stamps_equivalent",
    "invariants_equivalent",
]
