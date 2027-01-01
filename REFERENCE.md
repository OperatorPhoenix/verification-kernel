# verification-kernel: Technical Reference (v0.1.6)

Complete API, CLI, Lean 4 build coordinates, formal mathematical boundaries, compiled theorem anchors, and extended runnable verification recipes for coding agents and specialist readers. For the plain-English overview, see [README.md](README.md).

---

## 1. Package & Build Coordinates

| Field | Value |
| :--- | :--- |
| **PyPI Distribution** | `verification-kernel` (`v0.1.6`) |
| **Python Import** | `import verification_kernel as vk` |
| **GitHub Repository** | `https://github.com/OperatorPhoenix/verification-kernel` |
| **Python Runtime Dependencies** | Python `>=3.10` standard library, `numpy>=1.24` (`0` `torch`, `0` `sympy`, `0` `scipy`, `0` native DLLs) |
| **Lean 4 Package & Root** | `«verification-kernel»` / `VerificationKernel` (`376` compiled modules, `12,753` primary declarations: `7,136` `law` + `741` `point` explicit primary theorems, `5,307` compiler auxiliaries) |
| **Lean 4 Toolchain & Axioms** | `leanprover/lean4:v4.32.1`, `Mathlib@v4.32.1`, `0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]` only |
| **Canonical Source Revision** | `ATLAS-CORE@fdb340297d252e009f5072e03f47374f91f3f429` (`2026-12-29`) |
| **License** | `MITNC-1.1` (`LicenseRef-MITNC-1.1`) (`LICENSE`, `CITATION.cff` CFF `v1.2.0`) |

### Installation & Lean Consumer Coordinates

```bash
pip install verification-kernel
python -I -B -O -m verification_kernel self-check
python -I -B -O -m verification_kernel inspect
python -I -B -O -m verification_kernel boundary
```

*(Note: Use `-I -B -O` on Python `3.10+`, or `-B -O` inside `--system-site-packages` virtual environments where `numpy` resides in user site-packages.)*

```toml
[[require]]
name = "verification-kernel"
git = "https://github.com/OperatorPhoenix/verification-kernel.git"
rev = "<release-tag-or-commit>"
```

```bash
lake build VerificationKernel --wfail
```

---

## 2. Public CLI, Python API & Zero-Trust Refusal Semantics

### Core Input & Verdict Custody (`verification_kernel.certificates.core`)

`vk.q(x) -> Fraction` and `vk.qvec(xs) -> tuple[Fraction, ...]` accept only exact inputs (`int`, `Fraction`, or exact decimal/rational strings `"p/q"`, `"-3"`, `"0.25"`). Invalid inputs raise typed `vk.Refusal(code, detail)`:

- `Refusal("float-input")`: any Python `float` (`0.5`, `float("nan")`, `float("inf")`).
- `Refusal("bool-input")`: any `bool` (`True`, `False`) passed as an integer.
- `Refusal("non-exact-input")`: empty strings, `"nan"`, `"approx"`, or unsupported types.

`vk.Verdict(kind, theorem, predicates, emitted, notes="")` wraps `emitted` inside `types.MappingProxyType` and checks every predicate at construction time. Violation codes:

- `Refusal("unknown-kind")`: `kind` not registered in `CLASSIFICATION` (`two-sided`, `one-sided`, or `evidence`).
- `Refusal("no-decisive-predicate")`: empty `predicates` sequence (`all([]) == True` guard).
- `Refusal("invalid-claims")` / `Refusal("invalid-predicate")`: strings or dicts passed as predicate sequences, bad operators, or non-`bool` `holds`.
- `Refusal("predicate-on-unemitted-value")`: predicate referencing a `lhs` key absent from `emitted`.
- `Refusal("inconsistent-verdict")`: forged `holds` flag disagreeing with exact `Fraction` evaluation.

`verdict.to_dict()`, `vk.verify_verdict(payload)`, and `vk.is_consistent_verdict_payload(payload)` produce and verify canonical sorted-key JSON (`schema = "verification-kernel-verdict/v1"`) sealed by `verdict_sha256`.

### Decision Certificates, Enclosures, Deciding Sets & Mechanics

| Layer | Namespace / Module | Key Public Entry Points |
| :--- | :--- | :--- |
| **Exact Decision Modes** | `verification_kernel.certificates.decisions` | `vk.certify(spec)` supporting 4 exact rational modes: `normalized-radius`, `rounded-tree`, `channel-modulus`, `two-quadratics` |
| **Outward Rational Enclosures** | `verification_kernel.certificates.enclosures` | `vk.exp_enclosure`, `vk.softmax_row_enclosure`, logistic, `rsqrt`, and GELU outward-rounded `Fraction` intervals |
| **Deciding-Set Algebra** | `verification_kernel.certificates.deciding` | `vk.Fan`, `vk.decides`, `vk.minimal`, `vk.necessary`, `vk.redundant`, `vk.PathGame` (exact *selectope* interval bounds), `Lattice`, `Transducer` |
| **Forward Mechanics & Custody** | `verification_kernel.{sufficiency,telescope,atlas,policy,terminal,lifts,admission,protocol,identity,delivery,discovery_assembly}` | `vk.cycle_residue` (non-Markovian `FM.507` loop residue), `vk.crystallize` (quotient blocks), `vk.manifest_digest` (key-order-invariant SHA-256), `semantic_applicability` (4-state `unconditionally_applicable` / `conditionally_applicable` / `unresolved` / `refuted` envelope) |
| **Lean 4 Kernel / Mechanics / Foundations** | `VerificationKernel.{Kernel,Mechanics,Foundations}.*` | Exact rational algebra, stage chains, `FloatFormat`, decision/fiber/sufficiency laws, `BOX_RepairGrain`, `LoopedFunnel`, `W2_RecogNCext`, `ScaleSplittingPurification` |

---

## 3. Formal Mathematical Boundaries (`VK-B01`..`VK-B04`)

| ID | Boundary | Severity | Statement |
| :--- | :--- | :--- | :--- |
| **`VK-B01`** | **Certificate Premise Binding vs. Instance Source Correspondence** | `regime_condition` | Certificate verdicts (`two-sided`, `one-sided`, and decision-mode certificates) verify exact rational predicates over the numbers supplied to them; binding those numbers to a specific machine program or checkpoint is a separate source-correspondence obligation checked by downstream consumers (`exact-numerics`, `atlas-whitebox`). (`VerificationKernel.Kernel.Witnesses.DecisionCertificates`) |
| **`VK-B02`** | **Stage-Chain Re-Encoding Strictness (`widen_not_image` / `widen_strict`)** | `sharp_wall` | An abstract stage chain (`StageChain.run_mem`) is a sound outer enclosure of the realized image (`image_mem`), not necessarily equal to the exact realized image when per-stage re-encoding widens intervals (`VerificationKernel.Mechanics.Recovered.StageChain.widen_not_image`). |
| **`VK-B03`** | **Planar vs. Dimension $\ge 3$ Definite-Pencil Converse** | `sharp_wall` | A definite linear combination of two symmetric forms always excludes nonzero common nulls; the real-alternative converse (`finsler_lemma` / Calabi–Finsler theorem) requires allowed subspace dimension $d \ge 3$ and fails in dimension $d = 2$. (`VerificationKernel.Foundations.Editing.SProcedureCalabi.finsler_lemma`) |
| **`VK-B04`** | **Real-Function Enclosures vs. Deployed IEEE-754 Word Semantics** | `scope_boundary` | `verification_kernel.certificates.enclosures` encloses real mathematical primitives (`exp`, logistic, `rsqrt`, `softmax`, GELU) in outward-rounded rationals; bit-exact machine-word IEEE-754 `binary32`/`binary64` Galois DBMs and RNE preimages live downstream in [`exact-numerics`](https://github.com/OperatorPhoenix/exact-numerics). (`VerificationKernel.Kernel.FloatFormat`) |

---

## 4. Compiled Lean 4 Theorem Anchors & Manuscript Crosswalk

All declarations below are verified primary Lean 4 declarations inside `verification-kernel`'s compiled `public_theorem_index.json` (`0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]` only):

| Concept / Capability | Compiled Lean 4 Declaration FQN |
| :--- | :--- |
| Operation-grain no-certificate-below-floor | `Grain.no_certificate_below_floor` |
| Operation-grain floor bounded by charge | `Grain.floor_le_charge` |
| Operation-grouping coarsening inequality ($\mathrm{floor}_{\text{coarse}} \le \mathrm{floor}_{\text{fine}}$) | `Grain.coarsen_le` |
| Lower-envelope soundness | `VerificationKernel.Mechanics.Recovered.lower_envelope_le_certificate` |
| Normalized read ball sub-chart restriction | `VerificationKernel.Mechanics.Recovered.NormalizedReadBall.sub_chart` |
| Sharp normalized read ball threshold `iff` | `VerificationKernel.Mechanics.Recovered.NormalizedReadBall.strict_threshold_iff` |
| Deliberation-tree branch closure & stopping | `VerificationKernel.Mechanics.Recovered.DeliberationTree.all_resolved`, `VerificationKernel.Mechanics.Recovered.DeliberationTree.actual_stopping` |
| Stage-chain strict widening counterexample | `VerificationKernel.Mechanics.Recovered.StageChain.widen_not_image` |
| Higham Lemma 3.1 scalar, product, and summation-tree bounds ($n u < 1$) | `VerificationKernel.Foundations.Numerics.FloatCancellationFlipLaw.higham_lemma_3_1`, `higham_prod_bound`, `roundedEval_higham_bound` |
| Quadratic pencil Finsler/S-procedure lemma | `VerificationKernel.Foundations.Editing.SProcedureCalabi.finsler_lemma`, `restrictQuadForm_pencil_apply` |
| Certified decision witnesses | `VerificationKernel.Kernel.Witnesses.DecisionCertificates.{binaryOnePercent,diagonalSteering,normalizedTwoCoordinates,roundedPositivePair}` |
| IEEE-754 double-rounding format bridge | `VerificationKernel.Kernel.FloatFormat.{double_round_add,double_round_sharp,bfloat16_add_through_binary32}` |

Companion manuscripts: `P05A` (*Fail-Closed Exact Numerical Verification*) and integrated `P05` in [`open-library`](https://github.com/OperatorPhoenix/open-library).

Provenance: Research questions, verification architecture, and adversarial falsification standards were directed by Phoenix. Lean 4 formalizations and executable verifiers were co-developed with AI research agents and checked independently by the Lean 4 kernel (`0 sorry`, standard axioms only).




### Citation and External Literature

Cite this repository via [`CITATION.cff`](CITATION.cff) (or GitHub's *Cite this repository* sidebar) as `Phoenix (2027), verification-kernel, https://github.com/OperatorPhoenix/verification-kernel`. Primary external literature engaged across this package and companion manuscript P05A (and integrated P05) includes Cousot and Cousot (1977, DOI `10.1145/512950.512973`), Higham (2002, DOI `10.1137/1.9780898718027`), and Boldo and Melquiond (2011, DOI `10.1109/ARITH.2011.40`). Full bibliographic records and BibTeX templates live in [`open-library/REFERENCES.md`](https://github.com/OperatorPhoenix/open-library/blob/main/REFERENCES.md).

---

## 5. Extended Verification Recipes

All four standalone blocks below execute under `python -B -O` (and `python -I -B -O` in isolated installs):

### Recipe 1: Exact Decision Certificates (`normalized-radius`, `rounded-tree`, `two-quadratics`)

```python
import verification_kernel as vk

nr = vk.certify({
    "mode": "normalized-radius",
    "direction": ["1", "0"],
    "writes": [["3", "0"], ["-1", "1"]],
    "bias_gap": "0",
    "D": "2",
    "epsilon": "1/100",
    "budget": "1/4",
})
if nr["strict_positive_for_all_admitted_changes"] != "guaranteed":
    raise RuntimeError(f"Expected guaranteed verdict, got {nr}")

rt = vk.certify({
    "mode": "rounded-tree",
    "tree": [1000, [2000, 3000]],
    "mantissa_bits": 23,
    "binary32": True,
})
if not rt["strict_positive_certified"]:
    raise RuntimeError(f"Expected certified binary32 tree, got {rt}")

tq = vk.certify({
    "mode": "two-quadratics",
    "first": [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "0"]],
    "second": [["0", "0", "0"], ["0", "0", "0"], ["0", "0", "1"]],
    "base": ["0", "0", "0"],
    "basis": [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]],
    "pencil": ["1", "1"],
})
if not tq["valid_certificate"] or tq["conclusion"] != "no_nonzero_direction":
    raise RuntimeError(f"Expected definite pencil obstruction, got {tq}")
print("Recipe 1 PASS")
```

### Recipe 2: Fail-Closed Exact Certificates & Outward-Rounded Rational Enclosures

```python
from fractions import Fraction
import verification_kernel as vk

verdict = vk.exact_identity([vk.q("1/3"), vk.q("1/6")], vk.q("1/2"), theorem="rational-sum")
if not verdict.holds:
    raise RuntimeError("exact_identity failed")
verdict.verify_consistency()
verdict_payload = verdict.to_dict()
if not (vk.verify_verdict(verdict_payload).holds and vk.is_consistent_verdict_payload(verdict_payload)):
    raise RuntimeError("verdict consistency round-trip failed")

refused_float = False
try:
    vk.q(0.5)
except vk.Refusal as exc:
    refused_float = (exc.code == "float-input")
if not refused_float:
    raise RuntimeError("Expected float-input refusal")

e_verdict = vk.exp_enclosure(vk.q(0), vk.q(1), bits=32)
if not (e_verdict.holds and e_verdict.emitted["lo"] <= Fraction(1) and e_verdict.emitted["hi"] >= Fraction(27, 10)):
    raise RuntimeError("exp_enclosure failed")

s_verdict = vk.softmax_row_enclosure([vk.q(0), vk.q(1)], [vk.q(0), vk.q(1)], bits=32)
if not (s_verdict.holds and s_verdict.emitted["lo[1]"] > s_verdict.emitted["hi[0]"]):
    raise RuntimeError("softmax_row_enclosure failed")
print("Recipe 2 PASS")
```

### Recipe 3: Deciding-Set Algebra (`Fan`, `PathGame`, Selectope Bounds)

```python
import verification_kernel as vk

fan = vk.Fan.of({"driver": 5, "opposer": -2, "helper": 1})
if not (vk.decides(fan, ["driver"]).holds and vk.minimal(fan, ["driver"]).holds):
    raise RuntimeError("Expected driver to be a minimal deciding set")
if not (vk.necessary(fan, "driver").holds and vk.redundant(fan, "helper").holds):
    raise RuntimeError("Expected driver necessary and helper redundant")

pg = vk.PathGame.of(["p1", "p2", "p3"], [(["p1"], 4), (["p2"], -1), (["p3"], 2)])
lo, hi = pg.bounds(["p1"])
if not (0 < lo <= hi):
    raise RuntimeError(f"Expected strictly positive PathGame selectope, got ({lo}, {hi})")
print("Recipe 3 PASS:", lo, hi)
```

### Recipe 4: Non-Markovian Cycle Residue (`FM.507`), Crystallization & Manifest Custody

```python
import verification_kernel as vk

res = vk.cycle_residue(
    vertices=[0, 1],
    edges=[(0, 1), (1, 0)],
    increments=[[1.0, 0.0]],
    consumers={"c0": [[1.0]]},
)
if res.rank < 1:
    raise RuntimeError(f"Expected non-Markovian loop residue rank >= 1, got {res.rank}")

cryst = vk.crystallize(
    x0=[0],
    challenges=["a", "b"],
    delta=lambda x, a: (x + (1 if a == "a" else 0)) % 2,
    b=lambda x, a: int(x == 0 and a == "a"),
    c=lambda x: x,
)
if len(cryst.blocks_B) != 2:
    raise RuntimeError(f"Expected 2 quotient blocks, got {len(cryst.blocks_B)}")

d1 = vk.manifest_digest({"kernel": "verification-kernel", "version": vk.__version__})
d2 = vk.manifest_digest({"version": vk.__version__, "kernel": "verification-kernel"})
if d1 != d2:
    raise RuntimeError("manifest_digest must be key-order invariant")
print("Recipe 4 PASS:", res.rank, len(cryst.blocks_B))
```
