"""Standalone `-I -P -B -O`-safe `unittest` suite for `verification-kernel` (`v0.1.0`).

Zero bare `assert` statements; uses `unittest.TestCase` assertions exclusively.
Covers all 4 decision-certificate modes, exact `certificates.core` + refusals,
outward-rounded `enclosures`, `deciding` (`Fan`/`PathGame`/`Lattice`/`Transducer`/
`program_agreement`), `FM.507` `CycleResidue`, `identity`, `protocol`, `lifts`,
`policy`, `terminal`, `atlas`, `admission`, `delivery`, `discovery_assembly`, CLI,
and full clean-import sweep across every exported module (`0` torch, `0` sympy).
"""
from __future__ import annotations

from fractions import Fraction
import importlib
import io
import json
import pkgutil
import sys
import unittest
from contextlib import redirect_stdout

import numpy as np
import verification_kernel as vk


class TestDecisionCertificates(unittest.TestCase):
    def test_normalized_radius_interior_sharp_tie_and_perp_flip(self) -> None:
        base = {
            "mode": "normalized-radius",
            "direction": ["1", "0"],
            "writes": [["3", "0"], ["-1", "1"]],
            "bias_gap": "0",
            "D": "2",
            "epsilon": "1/100",
            "budget": "1/4",
        }
        r_int = vk.certify(base)
        self.assertEqual(r_int["projected_radius"], "1/2")
        self.assertEqual(r_int["strict_positive_for_all_admitted_changes"], "guaranteed")
        self.assertTrue(r_int["sharp_for_equal_bias"])

        r_tie = vk.certify({**base, "budget": "1/2"})
        self.assertEqual(r_tie["strict_positive_for_all_admitted_changes"], "counterexample_exists")

        r_neg = vk.certify({**base, "bias_gap": "-1/10", "budget": "1/10"})
        self.assertEqual(r_neg["strict_positive_for_all_admitted_changes"], "counterexample_exists")
        self.assertTrue(r_neg["nonzero_orthogonal_direction_exists"])

    def test_rounded_tree_binary32_and_refusals(self) -> None:
        r_ok = vk.certify({
            "mode": "rounded-tree",
            "tree": [1000, [2000, 3000]],
            "mantissa_bits": 23,
            "binary32": True,
        })
        self.assertTrue(r_ok["strict_positive_certified"])
        self.assertEqual(r_ok["arithmetic"], "finite_binary32_ticks")
        self.assertEqual(r_ok["exact_ticks"], 6000)

        # Order cancellation: exact sum = 1, huge gross = 2 * 2^25 + 1 -> not certified
        big = 1 << 25
        r_cancel = vk.certify({
            "mode": "rounded-tree",
            "tree": [[big, 1], -big],
            "mantissa_bits": 23,
            "binary32": True,
        })
        self.assertFalse(r_cancel["strict_positive_certified"])
        self.assertEqual(r_cancel["rounded_ticks"], 0)
        self.assertEqual(r_cancel["exact_ticks"], 1)

        # Unrepresentable binary32 leaf (25-bit odd integer) must raise ValueError
        with self.assertRaises(ValueError):
            vk.certify({
                "mode": "rounded-tree",
                "tree": (1 << 24) + 1,
                "mantissa_bits": 23,
                "binary32": True,
            })

        # Overflowing binary32 intermediate must raise ValueError
        max_ticks = ((1 << 24) - 1) << 253
        with self.assertRaises(ValueError):
            vk.certify({
                "mode": "rounded-tree",
                "tree": [max_ticks, max_ticks],
                "mantissa_bits": 23,
                "binary32": True,
            })

    def test_channel_modulus_exact_intervals(self) -> None:
        r = vk.certify({"mode": "channel-modulus", "alphabet_size": 4, "row_tv": "1/2"})
        iv = r["ideal_normalized_score_change"]
        self.assertIn("lower", iv)
        self.assertIn("upper", iv)
        self.assertLessEqual(Fraction(iv["lower"]), Fraction(iv["upper"]))
        self.assertGreater(Fraction(iv["lower"]), Fraction(4, 5))

    def test_two_quadratics_common_null_pencil_planar_and_refusals(self) -> None:
        # Definite pencil (d = 3)
        r_pen = vk.certify({
            "mode": "two-quadratics",
            "first": [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "0"]],
            "second": [["0", "0", "0"], ["0", "0", "0"], ["0", "0", "1"]],
            "base": ["0", "0", "0"],
            "basis": [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]],
            "pencil": ["1", "1"],
        })
        self.assertTrue(r_pen["valid_certificate"])
        self.assertTrue(r_pen["real_alternative_complete"])
        self.assertEqual(r_pen["conclusion"], "no_nonzero_direction")

        # Common null direction (d = 3)
        r_dir = vk.certify({
            "mode": "two-quadratics",
            "first": [["1", "0", "0"], ["0", "-1", "0"], ["0", "0", "0"]],
            "second": [["0", "0", "0"], ["0", "0", "0"], ["0", "0", "1"]],
            "base": ["0", "0", "0"],
            "basis": [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]],
            "direction": ["1", "1", "0"],
        })
        self.assertTrue(r_dir["valid_certificate"])
        self.assertEqual(r_dir["conclusion"], "all_strength_direction")

        # Planar d = 2: real_alternative_complete is False (VK-B03)
        r_d2 = vk.certify({
            "mode": "two-quadratics",
            "first": [["1", "0"], ["0", "-1"]],
            "second": [["0", "1"], ["1", "0"]],
            "base": ["0", "0"],
            "basis": [["1", "0"], ["0", "1"]],
            "pencil": ["1", "0"],
        })
        self.assertFalse(r_d2["real_alternative_complete"])
        self.assertFalse(r_d2["valid_certificate"])

        # Cross-term violation & linearly dependent basis refusals
        with self.assertRaises(ValueError):
            vk.certify({
                "mode": "two-quadratics",
                "first": [["1", "0"], ["0", "1"]],
                "second": [["1", "0"], ["0", "1"]],
                "base": ["1", "0"],
                "basis": [["1", "0"]],
                "pencil": ["1", "0"],
            })
        with self.assertRaises(ValueError):
            vk.certify({
                "mode": "two-quadratics",
                "first": [["1", "0"], ["0", "1"]],
                "second": [["1", "0"], ["0", "1"]],
                "base": ["0", "0"],
                "basis": [["1", "0"], ["2", "0"]],
                "pencil": ["1", "0"],
            })


class TestCoreCertificatesAndEnclosures(unittest.TestCase):
    def test_core_certificates_and_refusals(self) -> None:
        v = vk.exact_identity([vk.q("1/3"), vk.q("1/6")], vk.q("1/2"), theorem="sum-half")
        self.assertTrue(v.holds)

        # Float input refusal
        with self.assertRaises(vk.Refusal) as ctx_f:
            vk.q(0.25)
        self.assertEqual(ctx_f.exception.code, "float-input")

        # Empty predicate refusal
        with self.assertRaises(vk.Refusal) as ctx_e:
            vk.decide("exact-identity", "thm", {"v": vk.q(1)}, [])
        self.assertEqual(ctx_e.exception.code, "no-decisive-predicate")

        # Violated predicate verdict holds=False
        v_bad = vk.decide("exact-identity", "thm", {"v": vk.q(1)}, [("gt", "v", ">", 2)])
        self.assertFalse(v_bad.holds)

        # Bernstein / polynomial / rational / cone / triangular_full_rank
        vp = vk.polynomial_enclosure([vk.q(0), vk.q(0), vk.q(1)], vk.q(0), vk.q(1))
        self.assertTrue(vp.holds)
        self.assertLessEqual(vp.emitted["lo"], Fraction(0))
        self.assertGreaterEqual(vp.emitted["hi"], Fraction(1))

        vr = vk.rational_enclosure([vk.q(1)], [vk.q(1), vk.q(1)], vk.q(0), vk.q(1))
        self.assertTrue(vr.holds)
        self.assertLessEqual(vr.emitted["lo"], Fraction(1, 2))
        self.assertGreaterEqual(vr.emitted["hi"], Fraction(1))

        vc = vk.cone_membership(vk.q(2), vk.q("1/2"), vk.q("1/4"), vk.q(1))
        self.assertTrue(vc.holds)

        vt = vk.certificates.core.triangular_full_rank([vk.q(2), vk.q(-3)], True, 2)
        self.assertTrue(vt.holds)

    def test_fail_closed_admission_immutability_and_verdict_consistency(self) -> None:
        # 1. Exact rational string vs int comparison: "0" != 0 MUST evaluate False
        v_str_zero = vk.decide("exact-identity", "str-zero", {"x": "0"}, [("neq", "x", "!=", 0)])
        self.assertFalse(v_str_zero.holds)
        self.assertIs(type(v_str_zero.emitted["x"]), Fraction)
        self.assertEqual(v_str_zero.emitted["x"], Fraction(0))

        # 2. Non-exact / invalid emitted values MUST raise typed Refusal
        bad_values = [
            float("nan"),
            float("inf"),
            float("-inf"),
            0.5,
            True,
            False,
            "nan",
            "inf",
            "1/0",
            "abc",
        ]
        for bad in bad_values:
            with self.assertRaises(vk.Refusal):
                vk.q(bad)
            with self.assertRaises(vk.Refusal):
                vk.decide("exact-identity", "bad-emitted", {"x": bad}, [("nz", "x", "!=", 0)])

        with self.assertRaises(vk.Refusal) as ctx_em_type:
            vk.decide("exact-identity", "bad-em-map", [("x", 0)], [("eq", "x", "==", 0)])
        self.assertEqual(ctx_em_type.exception.code, "invalid-emitted")

        with self.assertRaises(vk.Refusal) as ctx_em_key:
            vk.decide("exact-identity", "bad-em-key", {1: 0}, [("eq", "1", "==", 0)])
        self.assertEqual(ctx_em_key.exception.code, "invalid-emitted")

        # 3. Empty iterators, exhausted generators, and non-sequence claims MUST refuse
        for empty_claims in (iter(()), (c for c in ()), []):
            with self.assertRaises(vk.Refusal) as ctx_empty:
                vk.decide("exact-identity", "empty-claims", {"x": 0}, empty_claims)
            self.assertEqual(ctx_empty.exception.code, "no-decisive-predicate")

        for bad_claims in ("abcd", b"abcd", {"a": 1}, 123):
            with self.assertRaises(vk.Refusal) as ctx_bad_claims:
                vk.decide("exact-identity", "bad-claims", {"x": 0}, bad_claims)
            self.assertEqual(ctx_bad_claims.exception.code, "invalid-claims")

        # Non-empty generator is admitted cleanly
        v_gen = vk.decide("exact-identity", "gen-ok", {"x": "0"}, (c for c in [("eq", "x", "==", 0)]))
        self.assertTrue(v_gen.holds)

        # 4. Immutable Verdict.emitted + caller-dict mutation isolation
        v_id = vk.exact_identity([1], 1)
        with self.assertRaises(TypeError):
            v_id.emitted["residual"] = 1  # type: ignore[index]
        self.assertEqual(v_id.emitted["residual"], Fraction(0))

        caller_em = {"x": Fraction(0)}
        v_iso = vk.decide("exact-identity", "caller-iso", caller_em, [("z", "x", "==", 0)])
        caller_em["x"] = Fraction(99)
        self.assertEqual(v_iso.emitted["x"], Fraction(0))

        # Direct forged Verdict / Predicate construction MUST refuse
        with self.assertRaises(vk.Refusal) as ctx_forged:
            vk.Verdict(
                "exact-identity",
                "forged",
                (vk.Predicate("p", "x", "==", Fraction(0), True),),
                {"x": Fraction(1)},
            )
        self.assertEqual(ctx_forged.exception.code, "inconsistent-verdict")

        with self.assertRaises(vk.Refusal):
            vk.Predicate("p", "x", "==", Fraction(0), 1)  # type: ignore[arg-type]

        # 5. Verdict.verify_consistency(), to_dict(), from_dict(), verify_verdict(), is_consistent_verdict_payload()
        self.assertIs(v_id.verify_consistency(), v_id)
        payload = v_id.to_dict()
        self.assertEqual(payload["schema"], "verification-kernel-verdict/v1")
        self.assertTrue(payload["holds"])
        self.assertEqual(len(payload["verdict_sha256"]), 64)
        self.assertTrue(vk.is_consistent_verdict_payload(payload))

        reloaded = vk.Verdict.from_dict(payload)
        self.assertTrue(reloaded.holds)
        self.assertEqual(reloaded.emitted["residual"], Fraction(0))
        self.assertEqual(reloaded.to_dict()["verdict_sha256"], payload["verdict_sha256"])
        self.assertEqual(vk.verify_verdict(payload).to_dict()["verdict_sha256"], payload["verdict_sha256"])
        self.assertIs(vk.verify_verdict(v_id), v_id)

        # Every tamper vector on serialized Verdict MUST fail closed
        t_emitted = json.loads(json.dumps(payload))
        t_emitted["emitted"]["residual"] = "1"
        t_holds = json.loads(json.dumps(payload))
        t_holds["holds"] = False
        t_pred_holds = json.loads(json.dumps(payload))
        t_pred_holds["predicates"][0][4] = False
        t_sha = json.loads(json.dumps(payload))
        t_sha["verdict_sha256"] = "0" * 64
        t_nan = json.loads(json.dumps(payload))
        t_nan["emitted"]["residual"] = "nan"

        for tampered in (t_emitted, t_holds, t_pred_holds, t_sha, t_nan):
            self.assertFalse(vk.is_consistent_verdict_payload(tampered))
            with self.assertRaises(vk.Refusal) as ctx_tamp:
                vk.Verdict.from_dict(tampered)
            self.assertEqual(ctx_tamp.exception.code, "inconsistent-verdict")
            with self.assertRaises(vk.Refusal) as ctx_tamp2:
                vk.verify_verdict(tampered)
            self.assertEqual(ctx_tamp2.exception.code, "inconsistent-verdict")

        # 6. Datasheet-shaped "kernel-verdict" payload (exact v1 keys, no verdict_sha256)
        kv_ref = {
            "id": "v0",
            "type": "kernel-verdict",
            "kind": v_id.kind,
            "theorem": v_id.theorem,
            "holds": bool(v_id.holds),
            "establishes": "iff",
            "role": "exact identity check",
            "predicates": [[p.name, p.lhs, p.op, str(p.rhs), bool(p.holds)] for p in v_id.predicates],
            "emitted": {k: str(val) for k, val in v_id.emitted.items()},
        }
        self.assertTrue(vk.is_consistent_verdict_payload(kv_ref))
        kv_reloaded = vk.verify_verdict(kv_ref)
        self.assertTrue(kv_reloaded.holds)

        kv_bad_em = json.loads(json.dumps(kv_ref))
        kv_bad_em["emitted"]["residual"] = "1"
        kv_bad_holds = json.loads(json.dumps(kv_ref))
        kv_bad_holds["holds"] = False
        for kv_bad in (kv_bad_em, kv_bad_holds):
            self.assertFalse(vk.is_consistent_verdict_payload(kv_bad))
            with self.assertRaises(vk.Refusal) as ctx_kv:
                vk.verify_verdict(kv_bad)
            self.assertEqual(ctx_kv.exception.code, "inconsistent-verdict")

    def test_outward_rounded_enclosures(self) -> None:
        v_pi = vk.constant_enclosure("pi", bits=40)
        self.assertTrue(v_pi.holds)
        self.assertLess(Fraction(314159, 100000), v_pi.emitted["lo"])
        self.assertLess(v_pi.emitted["hi"], Fraction(314160, 100000))

        for fn in (vk.exp_enclosure, vk.tanh_enclosure, vk.logistic_enclosure, vk.erf_enclosure, vk.gelu_tanh_enclosure, vk.gelu_erf_enclosure):
            vd = fn(vk.q("-1/2"), vk.q("1/2"), bits=32)
            self.assertTrue(vd.holds)
            self.assertLessEqual(vd.emitted["lo"], vd.emitted["hi"])

        v_rs = vk.rsqrt_enclosure(vk.q(1), vk.q(4), eps=vk.q(0), bits=32)
        self.assertTrue(v_rs.holds)
        self.assertLessEqual(v_rs.emitted["lo"], Fraction(1, 2))
        self.assertGreaterEqual(v_rs.emitted["hi"], Fraction(1))

        v_sm = vk.softmax_row_enclosure([vk.q(0), vk.q(0)], [vk.q(0), vk.q(0)], bits=32)
        self.assertTrue(v_sm.holds)
        self.assertLessEqual(v_sm.emitted["lo[0]"], Fraction(1, 2))
        self.assertGreaterEqual(v_sm.emitted["hi[0]"], Fraction(1, 2))


class TestDecidingAlgebraAndResidue(unittest.TestCase):
    def test_fan_pathgame_lattice_transducer(self) -> None:
        fan = vk.Fan.of({"a": 5, "b": -2, "c": 1})
        self.assertTrue(vk.decides(fan, ["a"]).holds)
        self.assertFalse(vk.decides(fan, ["c"]).holds)
        self.assertTrue(vk.minimal(fan, ["a"]))
        self.assertTrue(vk.necessary(fan, "a"))
        self.assertTrue(vk.redundant(fan, "c"))
        with self.assertRaises(vk.Refusal) as ctx:
            vk.Fan.of({"a": 5, "b": -2}, margin=10)
        self.assertEqual(ctx.exception.code, "fan-does-not-close")

        pg = vk.PathGame.of(["p1", "p2", "p3"], [(["p1"], 4), (["p2"], -1), (["p3"], 2)])
        lo, hi = pg.bounds(["p1"])
        self.assertLessEqual(lo, hi)
        self.assertGreater(lo, 0)

        lat = vk.Lattice.of(["x", "y"], {(0, 0): 0, (0, 1): 1, (1, 0): 1, (1, 1): 2})
        self.assertEqual(len(lat.switches), 2)

        t_a = vk.Transducer.of(
            states=[0, 1],
            events=[0, 1],
            step=lambda s, e: (s + e) % 2,
            out=lambda s, e: (s + e) % 2,
            obs=lambda s: s,
        )
        end_state = t_a.run(0, [1, 1, 0])
        self.assertEqual(end_state, 0)
        final_st, outs = t_a.full_trace(0, [1, 1, 0])
        self.assertEqual(final_st, 0)
        self.assertEqual(outs, ((1, 1), (0, 0), (0, 0)))

    def test_cycle_residue_fm507(self) -> None:
        # Exact (zero holonomy around 2-cycle)
        r0 = vk.cycle_residue(
            vertices=[0, 1],
            edges=[(0, 1), (1, 0)],
            increments=[[1.0, -1.0]],
            consumers={"c0": [[1.0]]},
        )
        self.assertEqual(r0.rank, 0)

        # Non-Markovian cycle (rank >= 1)
        r1 = vk.cycle_residue(
            vertices=[0, 1],
            edges=[(0, 1), (1, 0)],
            increments=[[1.0, 0.0]],
            consumers={"c0": [[1.0]]},
        )
        self.assertGreaterEqual(r1.rank, 1)

    def test_telescope_step_fn_refusal(self) -> None:
        raw = [{"event_type": "segment", "start_state": [0.0], "end_state": [1.0], "chart_id": "c0"}]
        tape = vk.telescope.build_tape(None, raw, path_id="p0")
        self.assertEqual(len(tape.events), 1)
        with self.assertRaises(vk.VerificationRefusal):
            vk.telescope.build_tape(None, raw, path_id="p0", step_fn=lambda s, r: None)


class TestDrawersCliAndImportSweep(unittest.TestCase):
    def test_crystallize_linear_packets_identity_protocol_lifts_and_discovery(self) -> None:
        cryst = vk.crystallize(
            x0=[0],
            challenges=["a", "b"],
            delta=lambda x, a: (x + (1 if a == "a" else 0)) % 2,
            b=lambda x, a: int(x == 0 and a == "a"),
            c=lambda x: x,
        )
        self.assertEqual(len(cryst.blocks_B), 2)

        qm = vk.atlas.qmatrix([[1, 0], [0, 1]])
        self.assertEqual(vk.atlas.matrix_rank(qm), 2)

        ident = vk.identity.engine_identity("verification-kernel")
        self.assertEqual(ident.identity_schema_version, "fm767-1")

        d1 = vk.manifest_digest({"a": 1, "b": 2})
        d2 = vk.manifest_digest({"b": 2, "a": 1})
        self.assertEqual(d1, d2)

        self.assertAlmostEqual(vk.lifts.total_variation({"a": 0.5, "b": -0.5}), 1.0)
        from verification_kernel.discovery_assembly.runtime import Runtime
        self.assertIsNotNone(Runtime)

    def test_cli_subcommands(self) -> None:
        from verification_kernel.cli import main as cli_main

        for argv in (["self-check"], ["inspect"], ["boundary"]):
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli_main(argv)
            self.assertEqual(rc, 0)
            parsed = json.loads(buf.getvalue())
            self.assertIsInstance(parsed, dict)

        req = json.dumps({"mode": "channel-modulus", "alphabet_size": 4, "row_tv": "1/2"})
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli_main(["certify", "--request", req])
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(buf.getvalue())["mode"], "channel-modulus")

    def test_full_module_import_sweep_zero_torch_zero_sympy(self) -> None:
        imported = []
        for modinfo in pkgutil.walk_packages(vk.__path__, prefix="verification_kernel."):
            if modinfo.name.endswith(".__main__"):
                continue
            importlib.import_module(modinfo.name)
            imported.append(modinfo.name)
        self.assertGreaterEqual(len(imported), 100)
        self.assertNotIn("torch", sys.modules)
        self.assertNotIn("sympy", sys.modules)
        self.assertFalse(any(m == "tools" or m.startswith("tools.") for m in sys.modules))


if __name__ == "__main__":
    unittest.main()
