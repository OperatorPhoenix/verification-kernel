"""Tests for verification-kernel v0.1.1 Semantic C14 v3, exact Gauss-Jordan, B4 hardening, and C15 consistency."""
from __future__ import annotations

from fractions import Fraction
import math
import unittest

import numpy as np

import verification_kernel as vk
from verification_kernel.certificates.semantic_applicability import (
    build_semantic_c14_v3_envelope,
    exact_dyadic,
    exact_fraction_gauss_jordan_solve,
    exact_fraction_least_squares,
    validate_matrix_2d,
    validate_vector_1d,
    verify_semantic_c14_v3_envelope,
)


class TestVerificationKernelV011Hardening(unittest.TestCase):
    def test_version_is_0_1_1(self) -> None:
        self.assertEqual(vk.__version__, "0.1.6")

    def test_exact_dyadic_and_dimensional_admission(self) -> None:
        self.assertEqual(exact_dyadic(0.25), Fraction(1, 4))
        self.assertEqual(exact_dyadic(2.0 ** -44), Fraction(1, 2 ** 44))
        for bad in (True, False, float("nan"), float("inf"), float("-inf"), None, ""):
            with self.assertRaises(vk.Refusal):
                exact_dyadic(bad)
        with self.assertRaises(vk.Refusal):
            validate_vector_1d([], min_len=1)
        with self.assertRaises(vk.Refusal):
            validate_vector_1d([[1, 2]])
        with self.assertRaises(vk.Refusal):
            validate_matrix_2d([[1, 2], [3]])
        with self.assertRaises(vk.Refusal):
            validate_matrix_2d(np.ones((1, 3)), expected_rows=2, expected_cols=3)

    def test_exact_fraction_gauss_jordan_and_least_squares(self) -> None:
        A = [[1, 0], [0, 1], [1, 1]]
        b = [1, 2, 4]
        x_star, res, rank = exact_fraction_least_squares(A, b)
        self.assertEqual(rank, 2)
        self.assertEqual(x_star, (Fraction(4, 3), Fraction(7, 3)))
        self.assertEqual(res, (Fraction(-1, 3), Fraction(-1, 3), Fraction(1, 3)))
        # Exact orthogonality A^T res == 0
        for j in range(2):
            dot = sum(Fraction(A[i][j]) * res[i] for i in range(3))
            self.assertEqual(dot, Fraction(0))
        # Exact subnormal-scale separation (B4 class #7 / #10)
        eps = Fraction(1, 2 ** 600)
        x_s, r_s = exact_fraction_gauss_jordan_solve([[1, 0], [0, 1]], [eps, -eps])
        self.assertEqual(x_s, (eps, -eps))
        self.assertEqual(r_s, 2)

    def test_semantic_c14_v3_envelope_and_tamper_rejection(self) -> None:
        env = build_semantic_c14_v3_envelope(
            package="verification-kernel",
            callable_name="exact_identity",
            theorem_fqn="VerificationKernel.Kernel.Semantics.Decision.exact_decision",
            interpretation_tier="algebraic_identity",
            verdict_kind="exact-identity",
            emitted={"residual": Fraction(0)},
            predicates=[vk.Predicate("zero_residual", "residual", "==", Fraction(0), True)],
            premise_discharge={"exact_inputs": {"provenance": "verified", "discharged": True, "detail": "exact Q"}},
            summary={"residual": Fraction(0)},
        )
        self.assertTrue(env["holds"])
        self.assertEqual(env["certificate_status"], "exact")
        self.assertTrue(verify_semantic_c14_v3_envelope(env, expected_emitted_keys={"residual": "residual"}))

        # Tamper summary -> must fail verification
        bad = dict(env)
        bad["summary"] = {"residual": "1"}
        with self.assertRaises(vk.Refusal):
            verify_semantic_c14_v3_envelope(bad)

        # Algebraic identity overclaim must fail at build time
        with self.assertRaises(vk.Refusal):
            build_semantic_c14_v3_envelope(
                package="verification-kernel",
                callable_name="exact_identity",
                theorem_fqn="VerificationKernel.Kernel.Semantics.Decision.exact_decision",
                interpretation_tier="algebraic_identity",
                verdict_kind="exact-identity",
                emitted={"residual": Fraction(0)},
                predicates=[vk.Predicate("zero_residual", "residual", "==", Fraction(0), True)],
                premise_discharge={"p": {"provenance": "verified", "discharged": True, "detail": "ok"}},
                summary={"var_total": "0"},
            )

    def test_verdict_immutability_and_empty_generator_refusal(self) -> None:
        v = vk.exact_identity([Fraction(1, 2)], Fraction(1, 2), theorem="VerificationKernel.Demo")
        with self.assertRaises(TypeError):
            v.emitted["residual"] = Fraction(99)  # type: ignore[index]
        with self.assertRaises(vk.Refusal):
            vk.Verdict("exact-identity", "VerificationKernel.Demo", (p for p in ()), {"x": Fraction(0)})

    def test_residue_rejects_nonfinite(self) -> None:
        with self.assertRaises(ValueError):
            vk.cycle_residue([0, 1, 2], [(0, 1), (1, 2), (2, 0)], np.array([[1.0, float("nan"), 0.0]]))


if __name__ == "__main__":
    unittest.main()
