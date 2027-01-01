#!/usr/bin/env python3
"""Standalone verification showcase for `verification-kernel` (`import verification_kernel as vk`).

Runs cleanly under `python -I -P -B -O` using stdlib + numpy only (`0` torch, `0` sympy).
"""
from __future__ import annotations

from fractions import Fraction
import json
import verification_kernel as vk


def main() -> int:
    # 1. Exact decision certificates across all 4 modes
    nr = vk.certify({
        "mode": "normalized-radius",
        "direction": ["1", "0"],
        "writes": [["3", "0"], ["-1", "1"]],
        "bias_gap": "0",
        "D": "2",
        "epsilon": "1/100",
        "budget": "1/4",
    })
    rt = vk.certify({
        "mode": "rounded-tree",
        "tree": [1024, [2048, 4096]],
        "mantissa_bits": 23,
        "binary32": True,
    })
    cm = vk.certify({"mode": "channel-modulus", "alphabet_size": 4, "row_tv": "1/2"})
    tq = vk.certify({
        "mode": "two-quadratics",
        "first": [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "0"]],
        "second": [["0", "0", "0"], ["0", "0", "0"], ["0", "0", "1"]],
        "base": ["0", "0", "0"],
        "basis": [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]],
        "pencil": ["1", "1"],
    })

    # 2. Outward-rounded rational enclosures & verdict round-trip consistency
    v_exp = vk.exp_enclosure(vk.q(0), vk.q(1), bits=32)
    v_exp.verify_consistency()
    v_exp_payload = v_exp.to_dict()
    v_exp_reloaded = vk.verify_verdict(v_exp_payload)
    v_sm = vk.softmax_row_enclosure([vk.q(0), vk.q(1)], [vk.q(0), vk.q(1)], bits=32)

    # 3. Deciding-set algebra
    fan = vk.Fan.of({"driver": 7, "opposer": -3, "helper": 2})
    v_dec = vk.decides(fan, ["driver"])

    # 4. Non-Markovian loop residue (FM.507)
    res = vk.cycle_residue(
        vertices=[0, 1],
        edges=[(0, 1), (1, 0)],
        increments=[[1.0, 0.0]],
        consumers={"c0": [[1.0]]},
    )

    # 5. Finite-system crystallization (Myhill-Nerode quotient)
    cryst = vk.crystallize(
        x0=[0],
        challenges=["a", "b"],
        delta=lambda x, a: (x + (1 if a == "a" else 0)) % 2,
        b=lambda x, a: int(x == 0 and a == "a"),
        c=lambda x: x,
    )

    summary = {
        "version": vk.__version__,
        "normalized_radius": nr["strict_positive_for_all_admitted_changes"],
        "rounded_tree_certified": rt["strict_positive_certified"],
        "channel_modulus": cm["ideal_normalized_score_change"],
        "two_quadratics": tq["conclusion"],
        "exp_enclosure_holds": v_exp.holds and v_exp.emitted["lo"] <= Fraction(1) and v_exp.emitted["hi"] >= Fraction(27, 10),
        "verdict_roundtrip_consistent": bool(v_exp_reloaded.holds and vk.is_consistent_verdict_payload(v_exp_payload)),
        "softmax_enclosure_holds": v_sm.holds and v_sm.emitted["lo[1]"] > v_sm.emitted["hi[0]"],
        "fan_decides_minimal": bool(v_dec.holds and vk.minimal(fan, ["driver"]).holds),
        "cycle_residue_rank": int(res.rank),
        "crystal_blocks": len(cryst.blocks_B),
        "manifest_digest": vk.manifest_digest({"example": "verify_kernel", "version": vk.__version__}),
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
