"""Command-line interface for `verification-kernel` (`python -m verification_kernel`).

Subcommands:
  - `self-check`: execute exact rational certificate, enclosure, deciding-set, and residue checks.
  - `certify`: evaluate a JSON decision-certificate request (`normalized-radius`, `rounded-tree`,
    `channel-modulus`, or `two-quadratics`) from `--request`, `--file`, or stdin.
  - `inspect`: report package version, subpackages, and zero-torch/zero-sympy runtime status.
  - `boundary`: print the formal mathematical boundaries (`VK-B01..VK-B04`).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any

from .certificates import (
    Fan,
    Refusal,
    Verdict,
    certify as certify_decision,
    decide,
    decides,
    exact_identity,
    exp_enclosure,
    is_consistent_verdict_payload,
    minimal,
    q,
    softmax_row_enclosure,
    verify_verdict,
)
from .protocol.manifest import manifest_digest
from .sufficiency.residue import cycle_residue

VERSION = "0.1.0"
BOUNDARIES: list[dict[str, Any]] = [
  {
    "boundary_id": "VK-B01",
    "title": "Certificate Premise Binding vs. Instance Source Correspondence",
    "statement": "Certificate verdicts (two-sided, one-sided, and decision-mode certificates) verify exact rational predicates over the numbers supplied to them; binding those numbers to a specific machine program or checkpoint is a separate source-correspondence obligation checked by downstream consumers (`exact-numerics`, `atlas-whitebox`).",
    "witness_stable_ids": [
      "VerificationKernel.Kernel.Witnesses.DecisionCertificates"
    ],
    "severity": "regime_condition"
  },
  {
    "boundary_id": "VK-B02",
    "title": "Stage-Chain Re-Encoding Strictness (`widen_not_image` / `widen_strict`)",
    "statement": "An abstract stage chain (`StageChain.run_mem`) is a sound outer enclosure of the realized image (`image_mem`), not necessarily equal to the exact realized image when per-stage re-encoding widens intervals (`StageChain.widen_not_image`).",
    "witness_stable_ids": [
      "VerificationKernel.Mechanics.Recovered.StageChain.widen_not_image"
    ],
    "severity": "sharp_wall"
  },
  {
    "boundary_id": "VK-B03",
    "title": "Planar vs. Dimension >= 3 Definite-Pencil Converse (`DefiniteQuadraticPencil`)",
    "statement": "A definite linear combination of two symmetric forms always excludes nonzero common nulls; the real-alternative converse (`real_alternative_complete`) requires allowed subspace dimension d >= 3 and fails in dimension d = 2.",
    "witness_stable_ids": [
      "VerificationKernel.Kernel.Consumer.DefiniteQuadraticPencil"
    ],
    "severity": "sharp_wall"
  },
  {
    "boundary_id": "VK-B04",
    "title": "Real-Function Enclosures vs. Deployed IEEE-754 Word Semantics",
    "statement": "`verification_kernel.certificates.enclosures` encloses real mathematical primitives (exp, logistic, rsqrt, softmax, GELU) in outward-rounded rationals; bit-exact machine-word IEEE-754 binary32/binary64 Galois DBMs and RNE preimages live downstream in `exact-numerics`.",
    "witness_stable_ids": [
      "VerificationKernel.Kernel.Numerics.FloatFormat"
    ],
    "severity": "scope_boundary"
  }
]


def run_self_check() -> dict[str, Any]:
    """Run deterministic exact-rational self-checks across core verification-kernel drawers."""
    checks: dict[str, Any] = {}

    # 1. Decision certificates (4 modes)
    nr = certify_decision({
        "mode": "normalized-radius",
        "direction": ["1", "0"],
        "writes": [["3", "0"], ["-1", "1"]],
        "bias_gap": "0",
        "D": "2",
        "epsilon": "1/100",
        "budget": "1/4",
    })
    if nr["strict_positive_for_all_admitted_changes"] != "guaranteed":
        raise RuntimeError(f"normalized-radius unexpected verdict: {nr}")
    checks["normalized_radius"] = nr["strict_positive_for_all_admitted_changes"]

    rt = certify_decision({
        "mode": "rounded-tree",
        "tree": [1000, [2000, 3000]],
        "mantissa_bits": 23,
        "binary32": True,
    })
    if not rt["strict_positive_certified"]:
        raise RuntimeError(f"rounded-tree unexpected verdict: {rt}")
    checks["rounded_tree"] = rt["strict_positive_certified"]

    cm = certify_decision({
        "mode": "channel-modulus",
        "alphabet_size": 4,
        "row_tv": "1/2",
    })
    checks["channel_modulus"] = cm["ideal_normalized_score_change"]

    tq = certify_decision({
        "mode": "two-quadratics",
        "first": [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "0"]],
        "second": [["0", "0", "0"], ["0", "0", "0"], ["0", "0", "1"]],
        "base": ["0", "0", "0"],
        "basis": [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]],
        "pencil": ["1", "1"],
    })
    if not tq["valid_certificate"] or tq["conclusion"] != "no_nonzero_direction":
        raise RuntimeError(f"two-quadratics unexpected verdict: {tq}")
    checks["two_quadratics"] = tq["conclusion"]

    # 2. Core certificates, fail-closed float refusal & verdict consistency
    ev = exact_identity([q("1/2"), q("1/3")], q("5/6"), theorem="self-check-sum")
    if not ev.holds:
        raise RuntimeError("exact_identity failed")
    ev.verify_consistency()
    ev_payload = ev.to_dict()
    ev_reloaded = verify_verdict(ev_payload)
    if not (ev_reloaded.holds and is_consistent_verdict_payload(ev_payload)):
        raise RuntimeError("verdict serialization round-trip consistency failed")
    float_refused = False
    try:
        q(0.5)
    except Refusal as exc:
        float_refused = (exc.code == "float-input")
    if not float_refused:
        raise RuntimeError("float-input refusal did not trigger")
    checks["exact_identity"] = ev.holds
    checks["float_refusal_code"] = "float-input"
    checks["verdict_consistency_sha256"] = ev_payload["verdict_sha256"]

    # 3. Enclosures
    e_v = exp_enclosure(q(0), q(1), bits=32)
    if not (e_v.holds and e_v.emitted["lo"] <= Fraction(1) and e_v.emitted["hi"] >= Fraction(27, 10)):
        raise RuntimeError("exp_enclosure failed")
    s_v = softmax_row_enclosure([q(0), q(0)], [q(0), q(0)], bits=32)
    if not (s_v.holds and s_v.emitted["lo[0]"] <= Fraction(1, 2) <= s_v.emitted["hi[0]"]):
        raise RuntimeError("softmax_row_enclosure failed")
    checks["enclosures"] = True

    # 4. Deciding-set algebra
    fan = Fan.of({"a": 5, "b": -2, "c": 1})
    dv = decides(fan, ["a"])
    if not (dv.holds and minimal(fan, ["a"]).holds):
        raise RuntimeError("Fan decides/minimal failed")
    checks["deciding_fan"] = True

    # 5. FM.507 cycle residue & manifest digest
    cr = cycle_residue(
        vertices=[0, 1],
        edges=[(0, 1), (1, 0)],
        increments=[[1.0, 0.0]],
        consumers={"c0": [[1.0]]},
    )
    if cr.rank < 1:
        raise RuntimeError(f"Expected nontrivial cycle residue rank >= 1, got {cr.rank}")
    checks["cycle_residue_rank"] = int(cr.rank)
    checks["manifest_digest"] = manifest_digest({"kernel": "verification-kernel", "version": VERSION})

    return {"status": "PASS", "version": VERSION, "checks": checks}


def cmd_inspect() -> dict[str, Any]:
    return {
        "package": "verification-kernel",
        "import_name": "verification_kernel",
        "version": VERSION,
        "runtime_dependencies": ["numpy>=1.24"],
        "zero_torch": True,
        "zero_sympy": True,
        "subpackages": [
            "certificates",
            "sufficiency",
            "telescope",
            "admission",
            "atlas",
            "delivery",
            "discovery_assembly",
            "identity",
            "lifts",
            "policy",
            "protocol",
            "terminal",
        ],
        "decision_modes": ["normalized-radius", "rounded-tree", "channel-modulus", "two-quadratics"],
        "boundary_ids": [b["boundary_id"] for b in BOUNDARIES],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="verification-kernel",
        description="Exact rational certificates, deciding-set algebra, and forward-mechanics verification CLI.",
    )
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("self-check", help="Run exact rational self-checks across core drawers.")
    p_cert = sub.add_parser("certify", help="Evaluate a JSON decision-certificate request.")
    p_cert.add_argument("--request", type=str, default=None, help="Inline JSON request string.")
    p_cert.add_argument("--file", type=Path, default=None, help="Path to JSON request file.")
    sub.add_parser("inspect", help="Inspect package version, subpackages, and runtime boundary.")
    sub.add_parser("boundary", help="Display formal mathematical boundaries (VK-B01..VK-B04).")

    args = parser.parse_args(argv)
    if args.command == "self-check":
        print(json.dumps(run_self_check(), indent=2, sort_keys=True))
        return 0
    if args.command == "inspect":
        print(json.dumps(cmd_inspect(), indent=2, sort_keys=True))
        return 0
    if args.command == "boundary":
        print(json.dumps({"version": VERSION, "boundaries": BOUNDARIES}, indent=2, sort_keys=True))
        return 0
    if args.command == "certify":
        if args.request is not None:
            payload = json.loads(args.request)
        elif args.file is not None:
            payload = json.loads(args.file.read_text(encoding="utf-8"))
        else:
            payload = json.loads(sys.stdin.read())
        print(json.dumps(certify_decision(payload), indent=2, sort_keys=True))
        return 0
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
