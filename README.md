# verification-kernel

**Build fail-closed verifiers on a small exact-rational decision engine with immutable receipts.**

Automated verification scripts break in predictable ways. A floating-point rounding glitch lets a false comparison pass. An empty list of checks evaluates to `True`. A summary prints one inequality while the code checks a weaker proxy, or downstream formatting mutates an evidence dictionary after certification. `verification-kernel` gives verification engineers a compact Python and Lean 4 core that rejects floats, empty check lists, unemitted claims, and post-hoc edits at construction time.

> API signatures, receipt schemas, Lean 4 theorem tables, and extended recipes live in [REFERENCE.md](REFERENCE.md).

---

## Why Automated Checkers Pass Broken Claims

| Bug in Typical Checkers | What Goes Wrong | What `verification-kernel` Enforces |
| :--- | :--- | :--- |
| **Floats, `NaN`, and `±Inf`** | `0.1 + 0.2` drifts or `NaN` breaks ordering without raising an exception. | Refuses every raw Python float. Only integers, exact fractions, or exact rational strings enter. |
| **Empty check lists** | `all([])` returns `True`, so a skipped check prints `PASS`. | Refuses any verdict without at least one explicit comparison. |
| **Proxy-vs.-report drift** | Code tests a helper metric while the summary cites a stronger inequality. | Requires every predicate to compare a key present in the emitted evidence payload. |
| **Mutable evidence dicts** | Logging or serialization code alters the result map after the check finishes. | Locks emitted evidence read-only at runtime and seals JSON payloads with SHA-256. |
| **One-sided vs. `iff` confusion** | A failed conservative bound gets misread as refuting the target claim. | Tags every verdict kind as two-sided, one-sided, or sampled evidence at registration time. |

Exactness also depends on the operation grain at which error is bounded. Take two rounding operations whose errors oppose each other across two inputs (`+1/4, -1/4` on input A and `-1/4, +1/4` on input B). Bounding each operation separately forces a worst-case floor of `1/4 + 1/4 = 1/2`. Grouping both operations into one block lets the opposing errors cancel first and drops the floor to `0`. `verification-kernel` proves this coarsening law in Lean 4 so callers do not extrapolate a certificate proved at one grain onto another.

---

## Quickstart

```bash
pip install verification-kernel
python -m verification_kernel self-check
```

```python
from fractions import Fraction
import verification_kernel as vk

verdict = vk.exact_identity([vk.q("1/3"), vk.q("1/6")], vk.q("1/2"), theorem="rational-sum")
payload = verdict.to_dict()
if not (verdict.holds and vk.verify_verdict(payload).holds):
    raise RuntimeError("Exact identity receipt verification failed")

try:
    vk.q(0.5)  # Raw floats are refused unless lifted into exact rationals
    raise RuntimeError("Float input should have been refused")
except vk.Refusal as exc:
    print("refused_float:", exc.code)

box = vk.softmax_row_enclosure([vk.q(0), vk.q(1)], [vk.q(0), vk.q(1)], bits=32)
print("exact_holds:", verdict.holds, "softmax_certified:", box.emitted["lo[1]"] > box.emitted["hi[0]"])
```

---

## What the Kernel Certifies and What It Leaves Downstream

The built-in decision modes (normalized fan radius, rounded summation trees, channel modulus, and definite quadratic pencils) and real-function enclosures (`exp`, `softmax`, logistic, `rsqrt`, `GELU`) run in exact rational arithmetic backed by zero-`sorry` Lean 4 proofs. Formal theorems also prove that no sound certificate can beat the error floor of its declared operation partition, and that Higham's forward-error bounds hold whenever the denominator hypothesis $d \cdot u < 1$ is satisfied.

Every verdict has a deliberate blind class. It certifies exact rational inequalities about the numbers handed to it, while proving that those numbers match a live neural checkpoint or compiled binary remains the downstream package's job.

Three structural walls bound what the kernel asserts. Abstract stage chains are guaranteed outer enclosures of realized images, so per-stage re-encoding can widen them past the exact image. Definite-pencil real-alternative converses require subspace dimension at least `3` and fail in the plane (`d = 2`). Bit-exact IEEE-754 machine-word semantics live downstream in `exact-numerics`. See [REFERENCE.md](REFERENCE.md) for theorem names and formal boundary IDs.

---

## Wider Context

Unchecked premise drops, grain mismatches, and mutable receipts cause silent verification failures across floating-point compilers, neural decision audits, financial clearing networks, and optimization pipelines. `verification-kernel` provides the shared zero-trust foundation underneath those packages so downstream verifiers inherit uniform refusal rules and immutable receipt custody.

- Companion paper: `P05A` (*Fail-Closed Exact Numerical Verification*) and `P05` in [`open-library`](https://github.com/OperatorPhoenix/open-library).
- Downstream consumers: [`exact-numerics`](https://github.com/OperatorPhoenix/exact-numerics), [`atlas-whitebox`](https://github.com/OperatorPhoenix/atlas-whitebox), [`algebraic-inference`](https://github.com/OperatorPhoenix/algebraic-inference), [`sequence-optim`](https://github.com/OperatorPhoenix/sequence-optim), and [`economic-networks`](https://github.com/OperatorPhoenix/economic-networks).
- Technical specification: [REFERENCE.md](REFERENCE.md) (CLI, Lean 4 `lakefile.toml`, boundary IDs, theorem anchors, and extended recipes).
- License: MITNC-1.1 (`LicenseRef-MITNC-1.1`) ([LICENSE](LICENSE) · [CITATION.cff](CITATION.cff)).
