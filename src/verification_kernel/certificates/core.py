"""recovered/certificates.py -- THE RECOVERED-COMPUTATION CERTIFICATE KERNEL (2026-10-31).

One owner for the exact checking methods that Codex's recovered-computation proofs re-implement run by run
(229 checker scripts on `codex/full-model-topology-recovery`, 71 of them with their own `sha()`, none run by a
gate). The mathematics these methods instantiate lives in ATLAS-MECHANICS
(`mechanics/developments/RECOVERED_COMPUTATION_FORMALIZATION.md`, units `RC-G-*`); this module is the executable
side, and `--recovered-certificates-check` gates it on planted ground truth.

THE ONE RULE THE KERNEL ENFORCES. A certificate is a set of DECISIVE PREDICATES over exact values, and its verdict
EMITS every value it compares (ATLAS-MECHANICS, CONSTITUTION §7: "Correct values that are hand-computed but not
emitted by the named probe remain incomplete executable receipts"). A verdict with no decisive predicate is refused,
so a run cannot report PASS while the inequality its findings quote was never compared -- the defect found in
`retained-value-slack-01/CHECKER.py`, which asserts only `cone_slack >= 0` while the findings quote `4KF > 63^2`
and `(delta_raw - J)^2 < 1`.

Every certificate is TYPED by what it establishes: its kind, declared once in `CLASSIFICATION` below with what a
REFUSAL of it means, which is what a consumer may claim from it (`KINDS`, `ONE_SIDED`, `EVIDENCE_KINDS` and
`REVERSE_KINDS`, which `datasheet` and `behaviors` import, are read from that one table; `--recovered-certificates-check`
cell 8 fails on any kind it does not classify).
The rule's statement and reason: `mechanics/developments/RECOVERED_COMPUTATION_CORE_PROOFS.md` T1.

Inputs are exact: int, Fraction, or a decimal/rational STRING ("p/q", "-3", "0.25"). A Python float is refused
(`Refusal('float-input')`): a float bound enters only through an explicit, typed lift by its caller.

BLIND CLASS. A verdict proves its predicates about the numbers it was handed. It cannot see whether those numbers
are the declared object's (that the coefficients are the net's, that the box contains the actual operands, that a
contact vector is the native one) -- that is the instance's binding, checked by its caller against its source, and
the premise of every L4 unit that cites this kernel.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
from math import comb
import types
from typing import Mapping, Sequence

# THE KINDS, CLASSIFIED: every verdict kind with what a refusal of it means, and its family where one is declared.
#   TWO       two-sided: the verdict compares the claimed property itself (exact arithmetic, or exhaustively over a
#             declared finite set), so HOLDS proves it and a refusal refutes it for the objects handed in;
#   ONE       one-sided: an enclosure, a bound or a sufficient condition (or a premise check whose conclusion is not
#             recomputed): HOLDS proves the claim, a refusal decides nothing; it may establish "sufficient", never "iff"
#             or "necessary";
#   EVIDENCE  a sample: a failure refutes, HOLDS proves nothing.
# REVERSE is the reverse decision bound's family: an every-token margin enclosure read as one logit box
# (`behaviors.behavior_from_reverse`), every generation and both semantics.
TWO, ONE, EVIDENCE = "two-sided", "one-sided", "evidence"
SIDEDNESS = (TWO, ONE, EVIDENCE)
REVERSE = "reverse-decision-bound"
FAMILIES = (None, REVERSE)
CLASSIFICATION = {
    "exact-identity": (TWO, None),
    "bernstein-enclosure": (ONE, None),
    "rational-enclosure": (ONE, None),
    "monotone-dc-enclosure": (ONE, None),
    "cone-membership": (TWO, None),
    "premise-check+written-theorem": (ONE, None),
    "series-enclosure": (ONE, None),
    "monotone-enclosure": (ONE, None),
    "squaring-verified-enclosure": (ONE, None),
    "softmax-enclosure": (ONE, None),
    "unimodal-enclosure": (ONE, None),
    "interval-extension-enclosure": (ONE, None),
    "composed-enclosure": (ONE, None),
    "native-class-enclosure": (ONE, None),
    "affine-form-enclosure": (ONE, None),
    "native-affine-form-enclosure": (ONE, None),
    "noncommutative-identity": (ONE, None),          # under a non-confluent system a nonzero residual refutes nothing
    "deciding-set": (TWO, None),
    "selectope-enclosure": (ONE, None),              # `owned_refutes` issues it from a bound
    "exhaustive-premise-check": (TWO, None),
    "executed-membership-check": (TWO, None),
    "sampled-premise-evidence": (EVIDENCE, None),
    "logit-box-predicate": (ONE, None),
    "behavior-predicate": (ONE, None),
    "native-behavior-predicate": (ONE, None),
    "subcube-sufficiency": (TWO, None),
    "regrouping-ceiling": (TWO, None),
    "cut-separability": (TWO, None),
    "recovered-program": (TWO, None),
    "finite-path": (TWO, None),
    "readout-elimination": (ONE, None),
    "readout-witness": (TWO, None),
    "readout-tie-elimination": (TWO, None),
    "readout-interior": (ONE, None),
    "readout-mass-bound": (ONE, None),
    "blockwise-block-contract": (ONE, None),
    "native-blockwise-block-contract": (ONE, None),
    "blockwise-composed-enclosure": (ONE, None),
    "native-blockwise-composed-enclosure": (ONE, None),
    "contract-license": (ONE, None),
    "reverse-decision-bound": (ONE, REVERSE),
    "native-reverse-decision-bound": (ONE, REVERSE),
    "readout-edit": (ONE, None),
    "readout-edit-mass-cap": (ONE, None),
    "readout-edit-preservation": (ONE, None),
    "reverse-decision-bound-ii": (ONE, REVERSE),
    "native-reverse-decision-bound-ii": (ONE, REVERSE),
    "datasheet-entry": (TWO, None),
    "readout-destination-witness": (TWO, None),
    "readout-destination-exclusion": (ONE, None),
    "readout-adjacency-exclusion": (ONE, None),
    "readout-routing": (ONE, None),
    "readout-routing-obstruction": (ONE, None),
    "readout-projected-destination-witness": (ONE, None),   # `projected_witnesses`: uncertified tokens refute nothing
    "reverse-decision-bound-llama": (ONE, REVERSE),
    "native-reverse-decision-bound-llama": (ONE, REVERSE),
    "program-agreement": (TWO, None),
    "nuisance-count": (TWO, None),
    "behavior-member-record": (TWO, None),
    "behavior-family-verdict": (ONE, None),
    "readout-funnel-ball": (ONE, None),
    "native-readout-funnel-ball": (ONE, None),
    "funnel-landing": (TWO, None),
    "activation-lipschitz": (ONE, None),
    "prompt-reachable-ball": (ONE, None),
    "program-agreement-n": (TWO, None),
    "reverse-decision-bound-iii": (ONE, REVERSE),
    "native-reverse-decision-bound-iii": (ONE, REVERSE),
    "reverse-decision-bound-llama-iii": (ONE, REVERSE),
    "native-reverse-decision-bound-llama-iii": (ONE, REVERSE),
}
KINDS = tuple(CLASSIFICATION)
ONE_SIDED = frozenset(k for k, (s, _) in CLASSIFICATION.items() if s != TWO)
EVIDENCE_KINDS = frozenset(k for k, (s, _) in CLASSIFICATION.items() if s == EVIDENCE)
REVERSE_KINDS = tuple(k for k, (_, f) in CLASSIFICATION.items() if f == REVERSE)

_OPS = {
    "<": lambda a, b: a < b,
    "<=": lambda a, b: a <= b,
    ">": lambda a, b: a > b,
    ">=": lambda a, b: a >= b,
    "==": lambda a, b: a == b,
    "!=": lambda a, b: a != b,
}


class Refusal(ValueError):
    """A typed refusal: the kernel declines to issue a verdict, and says why (`code`)."""

    def __init__(self, code: str, detail: str = ""):
        self.code = code
        super().__init__(f"{code}: {detail}" if detail else code)


VERDICT_SCHEMA = "verification-kernel-verdict/v1"


def q(x) -> Fraction:
    """Coerce one exact value. Floats and booleans are refused; strings are parsed strictly as exact rationals."""
    if isinstance(x, bool):
        raise Refusal("bool-input", repr(x))
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    if isinstance(x, str):
        s = x.strip()
        if not s:
            raise Refusal("non-exact-input", repr(x))
        try:
            return Fraction(s)
        except (ValueError, ZeroDivisionError) as exc:
            raise Refusal("non-exact-input", repr(x)) from exc
    if isinstance(x, float):
        raise Refusal("float-input", f"{x!r}: lift a float bound explicitly before it enters the kernel")
    raise Refusal("non-exact-input", f"{type(x).__name__}: {x!r}")


def qvec(xs: Sequence) -> tuple:
    return tuple(q(x) for x in xs)


def _verdict_payload_sha256(payload: Mapping) -> str:
    body = {k: v for k, v in payload.items() if k != "verdict_sha256"}
    canonical = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


@dataclass(frozen=True)
class Predicate:
    name: str
    lhs: str
    op: str
    rhs: Fraction
    holds: bool

    def __post_init__(self) -> None:
        if not isinstance(self.name, str) or not self.name:
            raise Refusal("invalid-predicate", f"predicate name must be a non-empty str, got {self.name!r}")
        if not isinstance(self.lhs, str):
            raise Refusal("invalid-predicate", f"predicate lhs must be str, got {type(self.lhs).__name__}")
        if not isinstance(self.op, str) or self.op not in _OPS:
            raise Refusal("unknown-operator", repr(self.op))
        object.__setattr__(self, "rhs", q(self.rhs))
        if type(self.holds) is not bool:
            raise Refusal("invalid-predicate", f"predicate holds must be bool, got {type(self.holds).__name__}")


@dataclass(frozen=True)
class Verdict:
    """The outcome of one certificate. `emitted` is an immutable mapping of exact `Fraction` values holding every value
    the predicates compare (and any other value the method computed); `holds` is the conjunction of the decisive
    predicates."""

    kind: str
    theorem: str
    predicates: tuple
    emitted: Mapping[str, Fraction] = field(default_factory=dict)
    notes: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.kind, str) or self.kind not in KINDS:
            raise Refusal("unknown-kind", repr(self.kind))
        if not isinstance(self.theorem, str):
            raise Refusal("inconsistent-verdict", f"theorem must be str, got {type(self.theorem).__name__}")
        if not isinstance(self.notes, str):
            raise Refusal("inconsistent-verdict", f"notes must be str, got {type(self.notes).__name__}")
        if not isinstance(self.emitted, Mapping):
            raise Refusal("invalid-emitted", f"emitted must be a mapping, got {type(self.emitted).__name__}")
        priv: dict[str, Fraction] = {}
        for k, v in self.emitted.items():
            if not isinstance(k, str):
                raise Refusal("invalid-emitted", f"emitted key must be str, got {type(k).__name__}")
            priv[k] = q(v)
        object.__setattr__(self, "emitted", types.MappingProxyType(priv))

        if isinstance(self.predicates, (str, bytes, Mapping)):
            raise Refusal("invalid-claims", f"predicates must be a sequence of Predicate, got {type(self.predicates).__name__}")
        try:
            preds_t = tuple(self.predicates)
        except TypeError as exc:
            raise Refusal("invalid-claims", f"predicates must be iterable, got {type(self.predicates).__name__}") from exc
        object.__setattr__(self, "predicates", preds_t)
        if not preds_t:
            raise Refusal("no-decisive-predicate", f"{self.theorem}: a verdict must compare at least one emitted value")
        for p in preds_t:
            if not isinstance(p, Predicate):
                raise Refusal("invalid-predicate", f"expected Predicate, got {type(p).__name__}")
            if p.lhs not in priv:
                raise Refusal("predicate-on-unemitted-value", f"{p.name}: {p.lhs}")
            actual = bool(_OPS[p.op](priv[p.lhs], p.rhs))
            if actual != p.holds:
                raise Refusal(
                    "inconsistent-verdict",
                    f"{p.name}: {p.lhs} ({priv[p.lhs]}) {p.op} {p.rhs} evaluates to {actual}, not {p.holds}",
                )

    @property
    def holds(self) -> bool:
        return all(p.holds for p in self.predicates)

    def verify_consistency(self) -> "Verdict":
        """Re-verify kind, exact emitted values, predicate evaluations, and conjunction `holds` fail-closed."""
        if not isinstance(self.kind, str) or self.kind not in KINDS:
            raise Refusal("inconsistent-verdict", f"unknown kind {self.kind!r}")
        if not isinstance(self.theorem, str) or not isinstance(self.notes, str):
            raise Refusal("inconsistent-verdict", "theorem and notes must be str")
        if not isinstance(self.emitted, Mapping):
            raise Refusal("inconsistent-verdict", f"emitted must be a mapping, got {type(self.emitted).__name__}")
        norm_em: dict[str, Fraction] = {}
        for k, v in self.emitted.items():
            if not isinstance(k, str):
                raise Refusal("inconsistent-verdict", f"emitted key must be str, got {type(k).__name__}")
            try:
                norm_em[k] = q(v)
            except Refusal as exc:
                raise Refusal("inconsistent-verdict", f"non-exact emitted value for {k!r}: {exc}") from exc
        if not isinstance(self.predicates, tuple) or not self.predicates:
            raise Refusal("inconsistent-verdict", "verdict must carry a non-empty tuple of Predicate")
        for p in self.predicates:
            if not isinstance(p, Predicate):
                raise Refusal("inconsistent-verdict", f"expected Predicate, got {type(p).__name__}")
            if not isinstance(p.op, str) or p.op not in _OPS:
                raise Refusal("inconsistent-verdict", f"unknown operator {p.op!r}")
            if type(p.holds) is not bool:
                raise Refusal("inconsistent-verdict", f"predicate holds must be bool, got {type(p.holds).__name__}")
            if p.lhs not in norm_em:
                raise Refusal("inconsistent-verdict", f"predicate references unemitted key {p.lhs!r}")
            try:
                rhs_q = q(p.rhs)
            except Refusal as exc:
                raise Refusal("inconsistent-verdict", f"non-exact predicate rhs for {p.name!r}: {exc}") from exc
            actual = bool(_OPS[p.op](norm_em[p.lhs], rhs_q))
            if actual != p.holds:
                raise Refusal(
                    "inconsistent-verdict",
                    f"{p.name}: {p.lhs} ({norm_em[p.lhs]}) {p.op} {rhs_q} evaluates to {actual}, not {p.holds}",
                )
        if self.holds != all(p.holds for p in self.predicates):
            raise Refusal("inconsistent-verdict", "verdict holds disagrees with predicates")
        return self

    def to_dict(self) -> dict:
        """Serialize a verified verdict with canonical SHA-256 `verdict_sha256`."""
        self.verify_consistency()
        payload = {
            "schema": VERDICT_SCHEMA,
            "kind": self.kind,
            "theorem": self.theorem,
            "holds": bool(self.holds),
            "predicates": [[p.name, p.lhs, p.op, str(p.rhs), bool(p.holds)] for p in self.predicates],
            "emitted": {k: str(v) for k, v in self.emitted.items()},
            "notes": self.notes,
        }
        payload["verdict_sha256"] = _verdict_payload_sha256(payload)
        return payload

    @classmethod
    def from_dict(cls, payload: Mapping) -> "Verdict":
        """Reconstruct and fail-closed verify a verdict from `Verdict.to_dict()` or `datasheet.ref_verdict()`."""
        if not isinstance(payload, Mapping):
            raise Refusal("inconsistent-verdict", f"payload must be a mapping, got {type(payload).__name__}")
        if "schema" in payload and payload["schema"] != VERDICT_SCHEMA:
            raise Refusal("inconsistent-verdict", f"unexpected verdict schema {payload['schema']!r}")
        if "verdict_sha256" in payload:
            expected_sha = payload["verdict_sha256"]
            if not isinstance(expected_sha, str) or expected_sha != _verdict_payload_sha256(payload):
                raise Refusal("inconsistent-verdict", "verdict_sha256 digest mismatch")
        kind = payload.get("kind")
        theorem = payload.get("theorem")
        notes = payload.get("notes", "")
        if not isinstance(kind, str) or kind not in KINDS:
            raise Refusal("inconsistent-verdict", f"unknown kind {kind!r}")
        if not isinstance(theorem, str):
            raise Refusal("inconsistent-verdict", f"theorem must be str, got {type(theorem).__name__}")
        if not isinstance(notes, str):
            raise Refusal("inconsistent-verdict", f"notes must be str, got {type(notes).__name__}")
        raw_emitted = payload.get("emitted")
        if not isinstance(raw_emitted, Mapping):
            raise Refusal("inconsistent-verdict", "emitted must be a mapping")
        norm_em: dict[str, Fraction] = {}
        for k, v in raw_emitted.items():
            if not isinstance(k, str):
                raise Refusal("inconsistent-verdict", f"emitted key must be str, got {type(k).__name__}")
            try:
                norm_em[k] = q(v)
            except Refusal as exc:
                raise Refusal("inconsistent-verdict", f"invalid emitted value for {k!r}: {exc}") from exc
        raw_preds = payload.get("predicates")
        if isinstance(raw_preds, (str, bytes, Mapping)) or not isinstance(raw_preds, (list, tuple)) or not raw_preds:
            raise Refusal("inconsistent-verdict", "predicates must be a non-empty list/tuple")
        preds: list[Predicate] = []
        for idx, row in enumerate(raw_preds):
            if isinstance(row, (str, bytes, Mapping)) or not isinstance(row, (list, tuple)) or len(row) != 5:
                raise Refusal("inconsistent-verdict", f"predicate[{idx}] must be a 5-element sequence")
            p_name, p_lhs, p_op, p_rhs, p_holds = row
            if not isinstance(p_name, str) or not p_name:
                raise Refusal("inconsistent-verdict", f"predicate[{idx}] name must be non-empty str")
            if not isinstance(p_lhs, str) or p_lhs not in norm_em:
                raise Refusal("inconsistent-verdict", f"predicate[{idx}] lhs {p_lhs!r} not emitted")
            if not isinstance(p_op, str) or p_op not in _OPS:
                raise Refusal("inconsistent-verdict", f"predicate[{idx}] unknown operator {p_op!r}")
            if type(p_holds) is not bool:
                raise Refusal("inconsistent-verdict", f"predicate[{idx}] holds must be bool")
            try:
                rhs_q = q(p_rhs)
            except Refusal as exc:
                raise Refusal("inconsistent-verdict", f"predicate[{idx}] invalid rhs {p_rhs!r}: {exc}") from exc
            actual = bool(_OPS[p_op](norm_em[p_lhs], rhs_q))
            if actual != p_holds:
                raise Refusal(
                    "inconsistent-verdict",
                    f"predicate[{idx}] ({p_name}): {p_lhs} ({norm_em[p_lhs]}) {p_op} {rhs_q} is {actual}, not {p_holds}",
                )
            preds.append(Predicate(p_name, p_lhs, p_op, rhs_q, p_holds))
        try:
            verdict = cls(kind, theorem, tuple(preds), norm_em, notes).verify_consistency()
        except Refusal as exc:
            raise Refusal("inconsistent-verdict", str(exc)) from exc
        if "holds" in payload:
            if type(payload["holds"]) is not bool or payload["holds"] != verdict.holds:
                raise Refusal(
                    "inconsistent-verdict",
                    f"payload holds {payload['holds']!r} disagrees with evaluated holds {verdict.holds!r}",
                )
        return verdict

    def report(self) -> str:
        lines = [f"[{self.kind}] {self.theorem}: {'HOLDS' if self.holds else 'FAILS'}"]
        for p in self.predicates:
            lines.append(f"  {p.name}: {p.lhs} {p.op} {p.rhs}  ({self.emitted.get(p.lhs)})  -> {p.holds}")
        if self.notes:
            lines.append(f"  note: {self.notes}")
        return "\n".join(lines)


def verify_verdict(v_or_dict: Verdict | Mapping) -> Verdict:
    """Verify a live `Verdict` or serialized verdict mapping fail-closed, returning a verified `Verdict`."""
    if isinstance(v_or_dict, Verdict):
        return v_or_dict.verify_consistency()
    if isinstance(v_or_dict, Mapping):
        return Verdict.from_dict(v_or_dict)
    raise Refusal("inconsistent-verdict", f"expected Verdict or Mapping, got {type(v_or_dict).__name__}")


def is_consistent_verdict_payload(payload: Mapping) -> bool:
    """Return True iff `payload` is a self-consistent serialized verdict (`Verdict.from_dict` succeeds)."""
    if not isinstance(payload, Mapping):
        return False
    try:
        Verdict.from_dict(payload)
        return True
    except Refusal:
        return False


def decide(kind: str, theorem: str, emitted: Mapping[str, Fraction], claims: Sequence[tuple], notes: str = "") -> Verdict:
    """Evaluate decisive predicates `(name, emitted_key, op, rhs)` over exact emitted values. Refuses an empty claim
    set or empty iterator, non-exact emitted values (floats, bools, NaN/inf, bad strings), an unknown kind or operator,
    and a predicate on a value the method did not emit."""
    if not isinstance(kind, str) or kind not in KINDS:
        raise Refusal("unknown-kind", repr(kind))
    if not isinstance(emitted, Mapping):
        raise Refusal("invalid-emitted", f"{type(emitted).__name__}: emitted must be a mapping")
    if isinstance(claims, (str, bytes, Mapping)):
        raise Refusal("invalid-claims", f"{type(claims).__name__}: claims must be an iterable of 4-tuples")
    try:
        claims_list = list(claims)
    except TypeError as exc:
        raise Refusal("invalid-claims", f"{type(claims).__name__}: claims must be iterable") from exc
    if not claims_list:
        raise Refusal("no-decisive-predicate", f"{theorem}: a verdict must compare at least one emitted value")
    norm_em: dict[str, Fraction] = {}
    for k, v in emitted.items():
        if not isinstance(k, str):
            raise Refusal("invalid-emitted", f"emitted key must be str, got {type(k).__name__}")
        norm_em[k] = q(v)
    preds = []
    for idx, claim in enumerate(claims_list):
        if isinstance(claim, (str, bytes, Mapping)) or not isinstance(claim, (list, tuple)) or len(claim) != 4:
            raise Refusal("invalid-claims", f"claim[{idx}] must be a 4-tuple (name, key, op, rhs)")
        name, key, op, rhs = claim
        if not isinstance(name, str) or not name:
            raise Refusal("invalid-predicate", f"claim[{idx}] name must be non-empty str")
        if not isinstance(key, str):
            raise Refusal("invalid-predicate", f"claim[{idx}] key must be str")
        if not isinstance(op, str) or op not in _OPS:
            raise Refusal("unknown-operator", repr(op))
        if key not in norm_em:
            raise Refusal("predicate-on-unemitted-value", f"{name}: {key}")
        r = q(rhs)
        preds.append(Predicate(name, key, op, r, bool(_OPS[op](norm_em[key], r))))
    return Verdict(kind, theorem, tuple(preds), norm_em, notes)


# ---- exact identity ---------------------------------------------------------------------------------------------

def exact_identity(terms: Sequence, total, theorem: str = "exact identity", claims: Sequence[tuple] = ()) -> Verdict:
    """sum(terms) == total exactly; emits `sum`, `total` and `residual` (= sum - total)."""
    s = sum(qvec(terms), Fraction(0))
    t = q(total)
    em = {"sum": s, "total": t, "residual": s - t}
    return decide("exact-identity", theorem, em, [("residual zero", "residual", "==", 0), *claims])


# ---- Bernstein and rational enclosures (RC-G-BERN, RC-G-RAT) -----------------------------------------------------

def bernstein_coefficients(power: Sequence, a, b, degree: int | None = None) -> tuple:
    """Bernstein coefficients on [a, b] of p(x) = sum_i power[i] x^i, at `degree` >= deg p (default deg p).

    x = a + h t with h = b - a gives power coefficients p_j = sum_{i>=j} c_i C(i,j) a^(i-j) h^j in t, and then
    b_k = sum_{j<=k} C(k,j)/C(n,j) p_j."""
    c = list(qvec(power))
    a, b = q(a), q(b)
    if not a < b:
        raise Refusal("empty-interval", f"[{a}, {b}]")
    n = len(c) - 1 if degree is None else degree
    if n < len(c) - 1:
        raise Refusal("degree-below-polynomial", f"{n} < {len(c) - 1}")
    c += [Fraction(0)] * (n + 1 - len(c))
    h = b - a
    pt = [sum((c[i] * comb(i, j) * a ** (i - j) for i in range(j, n + 1)), Fraction(0)) * h ** j for j in range(n + 1)]
    return tuple(sum((Fraction(comb(k, j), comb(n, j)) * pt[j] for j in range(k + 1)), Fraction(0)) for k in range(n + 1))


def polynomial_eval(power: Sequence, x) -> Fraction:
    x = q(x)
    return sum((ci * x ** i for i, ci in enumerate(qvec(power))), Fraction(0))


def polynomial_enclosure(power: Sequence, a, b, degree: int | None = None, claims: Sequence[tuple] = ()) -> Verdict:
    """min_k b_k <= p(x) <= max_k b_k on [a, b] (the convex-hull property of the Bernstein basis). Emits `lo`, `hi`
    and the endpoint values `p(a)` = b_0, `p(b)` = b_n."""
    bc = bernstein_coefficients(power, a, b, degree)
    em = {"lo": min(bc), "hi": max(bc), "p(a)": bc[0], "p(b)": bc[-1]}
    return decide("bernstein-enclosure", "RC-G-BERN", em,
                  [("endpoint a", "p(a)", "==", polynomial_eval(power, a)),
                   ("endpoint b", "p(b)", "==", polynomial_eval(power, b)), *claims])


def rational_enclosure(num: Sequence, den: Sequence, a, b, degree: int | None = None, claims: Sequence[tuple] = ()) -> Verdict:
    """N/D on [a, b] lies in [min_k bN_k/bD_k, max_k bN_k/bD_k] when every Bernstein coefficient bD_k > 0 (then N/D is
    a convex combination of the ratios). A positive denominator does NOT make its Bernstein coefficients positive:
    a nonpositive coefficient is refused (`denominator-bernstein-nonpositive`); raising `degree` may cure it."""
    n = max(len(num), len(den)) - 1 if degree is None else degree
    bn = bernstein_coefficients(num, a, b, n)
    bd = bernstein_coefficients(den, a, b, n)
    bad = [k for k, v in enumerate(bd) if v <= 0]
    if bad:
        raise Refusal("denominator-bernstein-nonpositive", f"degree {n}: coefficients {bad} <= 0")
    ratios = [x / y for x, y in zip(bn, bd)]
    em = {"lo": min(ratios), "hi": max(ratios), "min_den_coefficient": min(bd), "degree": Fraction(n)}
    return decide("rational-enclosure", "RC-G-RAT", em,
                  [("denominator coefficients positive", "min_den_coefficient", ">", 0), *claims])


# ---- the two-layer ReLU readout as a monotone difference of convex functions (RC-G-DC) --------------------------

@dataclass(frozen=True)
class ReluReadout:
    """raw(z) = b0 + sum_j q_j ReLU(t_j),  t_j = sum_i A[j][i] ReLU(z_i) + d_j  -- exact rationals throughout.

    `d` carries every outer offset (bias plus contact, e.g. a0 + e2); `b0` every final offset (bias plus contact).
    Splitting A = A+ - A-, d = d+ - d- gives t_j = u_j - v_j with u_j, v_j nondecreasing in h = ReLU(z), and
    ReLU(t_j) = max(u_j, v_j) - v_j, so raw = b0 + h_P(z) - h_N(z) with

      h_P = sum_{q_j>0} q_j max(u_j, v_j) + sum_{q_j<0} |q_j| v_j,
      h_N = sum_{q_j>0} q_j v_j          + sum_{q_j<0} |q_j| max(u_j, v_j),

    both convex and nondecreasing in every z_i."""

    A: tuple
    d: tuple
    q: tuple
    b0: Fraction

    @staticmethod
    def of(A: Sequence[Sequence], d: Sequence, qv: Sequence, b0) -> "ReluReadout":
        Aq = tuple(qvec(row) for row in A)
        dq, qq = qvec(d), qvec(qv)
        if not Aq or len(Aq) != len(dq) or len(Aq) != len(qq) or len({len(r) for r in Aq}) != 1:
            raise Refusal("shape", "A rows, d and q must agree and A must be rectangular")
        return ReluReadout(Aq, dq, qq, q(b0))

    def _uv(self, z: Sequence):
        h = [max(Fraction(0), zi) for zi in qvec(z)]
        if len(h) != len(self.A[0]):
            raise Refusal("shape", "z width")
        us, vs = [], []
        for row, dj in zip(self.A, self.d):
            us.append(sum((aji * hi for aji, hi in zip(row, h) if aji > 0), Fraction(0)) + max(dj, Fraction(0)))
            vs.append(sum((-aji * hi for aji, hi in zip(row, h) if aji < 0), Fraction(0)) + max(-dj, Fraction(0)))
        return us, vs

    def raw(self, z: Sequence) -> Fraction:
        us, vs = self._uv(z)
        return self.b0 + sum((qj * max(Fraction(0), u - v) for qj, u, v in zip(self.q, us, vs)), Fraction(0))

    def parts(self, z: Sequence) -> tuple:
        us, vs = self._uv(z)
        hp = hn = Fraction(0)
        for qj, u, v in zip(self.q, us, vs):
            m = max(u, v)
            if qj > 0:
                hp += qj * m
                hn += qj * v
            elif qj < 0:
                hp += -qj * v
                hn += -qj * m
        return hp, hn


def dc_identity(readout: ReluReadout, z: Sequence) -> Verdict:
    """raw(z) == b0 + h_P(z) - h_N(z) exactly at one point (the decomposition, not a bound)."""
    hp, hn = readout.parts(z)
    raw = readout.raw(z)
    em = {"raw": raw, "h_P": hp, "h_N": hn, "residual": raw - (readout.b0 + hp - hn)}
    return decide("exact-identity", "RC-G-DC", em, [("dc residual zero", "residual", "==", 0)])


def dc_box_enclosure(readout: ReluReadout, z_lo: Sequence, z_hi: Sequence, claims: Sequence[tuple] = ()) -> Verdict:
    """On the box z_lo <= z <= z_hi: b0 + h_P(z_lo) - h_N(z_hi) <= raw(z) <= b0 + h_P(z_hi) - h_N(z_lo), because
    h_P and h_N are nondecreasing in every coordinate. Emits `lo`, `hi`. Exact; the box is the caller's binding."""
    lo_v, hi_v = qvec(z_lo), qvec(z_hi)
    if len(lo_v) != len(hi_v) or any(l > h for l, h in zip(lo_v, hi_v)):
        raise Refusal("bad-box", "z_lo must be coordinatewise <= z_hi")
    hp_lo, hn_lo = readout.parts(lo_v)
    hp_hi, hn_hi = readout.parts(hi_v)
    em = {"lo": readout.b0 + hp_lo - hn_hi, "hi": readout.b0 + hp_hi - hn_lo}
    return decide("monotone-dc-enclosure", "RC-G-DC", em, [("ordered", "hi", ">=", em["lo"]), *claims])


# ---- the capacity cone and its slack (RC-G-ELL, RC-G-SLACK) -----------------------------------------------------

def cone_membership(K, F, J, delta, claims: Sequence[tuple] = (), rho=None) -> Verdict:
    """The cone (delta - J)^2 <= 4 K F with F >= 0, K > 0. Emits `radius_squared` = 4KF, `actual_residual` = delta - J,
    `actual_residual_squared`, `cone_slack` = 4KF - (delta - J)^2, and, given `rho` > 0, the square-completion
    identity's two sides: (rho F + K/rho)^2 - 4 K F and (rho F - K/rho)^2. Callers state the inequalities their
    findings quote as `claims`; the kernel compares them."""
    K, F, J, delta = q(K), q(F), q(J), q(delta)
    if not K > 0 or F < 0:
        raise Refusal("cone-forms", f"need K > 0 and F >= 0 (K={K}, F={F})")
    r = delta - J
    em = {"K": K, "F": F, "J": J, "delta": delta, "radius_squared": 4 * K * F, "actual_residual": r,
          "actual_residual_squared": r * r, "cone_slack": 4 * K * F - r * r}
    base = [("in the cone", "cone_slack", ">=", 0)]
    if rho is not None:
        rho = q(rho)
        if not rho > 0:
            raise Refusal("rho", "rho must be > 0")
        em["square_excess"] = (rho * F + K / rho) ** 2 - 4 * K * F
        em["square_completion"] = (rho * F - K / rho) ** 2
        base.append(("square-completion identity", "square_excess", "==", em["square_completion"]))
    return decide("cone-membership", "RC-G-ELL", em, [*base, *claims])


# ---- premise checks for written theorems (RC-G-RANK) ------------------------------------------------------------

def triangular_full_rank(diagonal: Sequence, strictly_upper_zero: bool, n_declared: int) -> Verdict:
    """Premise check for: a square matrix that is triangular (in a declared ordering) with every diagonal entry
    nonzero has full rank (its determinant is the diagonal product). `strictly_upper_zero` is the caller's
    STRUCTURAL premise (from the derivation, e.g. delta d depends on delta e2 only); this method checks the diagonal
    exactly and returns the theorem's rank. It does not recompute a rank -- `atlas.linear_packets.matrix_rank` is
    the cross-check on a materialized matrix."""
    dg = qvec(diagonal)
    if len(dg) != n_declared:
        raise Refusal("shape", f"diagonal length {len(dg)} != declared size {n_declared}")
    if not strictly_upper_zero:
        raise Refusal("structure-not-triangular", "the written theorem needs a triangular structure")
    zeros = sum(1 for x in dg if x == 0)
    em = {"diagonal_zero_count": Fraction(zeros), "size": Fraction(n_declared),
          "rank_by_theorem": Fraction(n_declared if zeros == 0 else -1)}
    return decide("premise-check+written-theorem", "RC-G-RANK", em,
                  [("diagonal nonzero", "diagonal_zero_count", "==", 0)],
                  notes="rank is the written theorem's conclusion from the checked premise, not a recomputation")
