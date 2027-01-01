"""Finite-system crystallization, exact rational linear packets, and constructed atlas schemas."""
from __future__ import annotations

from . import compiler, crystallize, linear_packets, refusal, schema
from .crystallize import (
    CrystalRecord,
    PartialTransitionRefusal,
    brute_force_blocks,
    crystallize as crystallize_system,
    reachable_closure,
)
from .linear_packets import LinearSystem, QMatrix, SolutionSet, identity_matrix, matrix_rank, qmatrix, zero_matrix
from .refusal import AtlasIntegrityError, AtlasRefusal, VerificationRefusal

__all__ = [
    "compiler",
    "crystallize",
    "linear_packets",
    "refusal",
    "schema",
    "CrystalRecord",
    "PartialTransitionRefusal",
    "reachable_closure",
    "crystallize_system",
    "brute_force_blocks",
    "QMatrix",
    "qmatrix",
    "zero_matrix",
    "identity_matrix",
    "matrix_rank",
    "SolutionSet",
    "LinearSystem",
    "AtlasIntegrityError",
    "AtlasRefusal",
    "VerificationRefusal",
]
