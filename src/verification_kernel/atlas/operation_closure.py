"""atlas/operation_closure.py — complete-packet operation closure and descent interchange

(the s66 tier-2 translation of the MECHANICS development PAIR the intake work order names as one
arc:

  [A-16] `developments/COMPLETE_PACKET_OPERATION_CLOSURE_AND_DESCENT_INTERCHANGE.md`, working-tree
         sha256 `7d15a79073deff4818e249e269b59f0991166572538f2c98ccf09b6aa205663f` — THE THEOREM
         (the cellwise Beck-Chevalley criterion, the H-1/H0-H8 roster, Theorem 6.1's finite-clopen
         sufficient doctrine, and the twelve minimal controls of its §8);
  [A-18] `developments/COMPLETE_PACKET_SHADOW_EXHAUSTIVENESS_AND_CLOSURE_DESCENT_EXCHANGE.md`,
         working-tree sha256
         `4a220cb9ca38c8a96662054aa2c5407369d0f2d7f7cdf80ce55043757edb70cb` — THE INSTANCE (the
         five-state partial cyclic mechanics of its §2, its §7 finite-cover interchange, and the
         eight sharp controls of its §10).

Both authorities WORKING_DRAFT from their own headers; the developments layer carries no
classification instrument (DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §2 finding M-A). Reviews of
record PASS 2026-07-22 and PASS 2026-07-23. Statement citations below are `(n.n)` equation /
`Thm n.n` / `§n` numbers of THOSE notes at THOSE digests, prefixed `[16]` or `[18]` whenever the
same numeral names a statement in both — which it does constantly, and see THE NUMERAL HAZARD.
Chartered at DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §3 tier 2, the `[A-16]+[A-18]
operation-closure pair`. Scope: the interchange criterion on finite carriers, finite clopen
covers, and finite grammars, with [18] §2's instance as the founding plant.)

WHAT THIS DRAWER IS. [16] §0 poses one question — does adjoining everything an operation grammar
forces COMMUTE with gluing a cover back together?

    OpCl(Desc P_•)  ≅?  Desc(OpCl P_•)                                       ([16] (0.2))

and answers it ([16] (0.3)) with a criterion rather than a yes: the interchange holds exactly when
the packet comparison is invertible in EVERY retained cell and coherently so. This drawer makes
that criterion executable on a declared finite packet, and — because the criterion's whole content
is WHICH cells were checked — it returns the hypothesis roster as data:

  `operation_closure(...)`  OpCl ([16] (6.7)/(6.8)) — the linear future closure of a declared
                            pointed module under the ZERO-EXTENDED MARKED PULLBACK
                            G_w^# f = 1_{D_w}(f ∘ G_w) ([16] (6.6), [18] (2.6)) and the atlas
                            idempotents, iterated to its fixed point. Exact rational arithmetic.
  `descend(...)`            Desc — the Cech equalizer in the displayed membership form
                            ([16] (3.4)/(3.5)): the global sections whose chart restrictions lie
                            in the local cells. This is H4/H5's own statement read as a routine.
  `interchange(...)`        the comparison λ_P ([16] (2.5)) with [16] §2.4's exact trichotomy
                            EXACT / DEFECT / UNDEFINED, and the H-1/H0-H8 roster as a TYPED
                            CHECKLIST (see THE ROSTER IS DATA).
  `state_interchange(...)`  Corollary 4.2 ([16] (4.2)): the state cell is invertible EXACTLY when
                            local recovery ([16] (3.7)) and quotient effectivity ([16] (3.8)) both
                            hold — two independent conjuncts, each with its own typed verdict and
                            witness, because [16] §10's second structural fact is that they detect
                            different failures.
  `fiber_partition(...)`    the fixed-carrier fiber criterion ([18] (2.25)) beside
  `generated_algebra(...)`  alg_k(M) ([18] (2.17)/(2.18)) — the behavioral future algebra, kept
                            typographically apart from the ambient formula algebra exactly as
                            [18] §2.3 demands.
  `verify_*`                the certificates re-checked FROM THE RETURNED RECORD ALONE — the
                            integrity rung as callables a gate can hand a forged record (§7.82).

THE ROSTER IS DATA, NOT A BOOLEAN (§7.74, and the reason this drawer exists in this shape). [16]
§3's ten hypotheses are NOT uniformly decidable on a finite reduct, and pretending otherwise is
the failure mode the notes themselves warn about. H7 closes with "Maximal traces additionally
require productive infinite lifts and a no-ghost theorem. Finite-path interchange does not supply
them", and [16] §8.10 plants exactly that gap; H8 closes with "Pairwise invertibility without
triple/higher coherence is insufficient", and §8.8 plants a cover whose pairwise cells are all
invertible and whose triple cocycle fails. So a certificate reporting one boolean over the roster
would be reporting a falsehood on every run. Every hypothesis therefore carries its OWN typed row

    HypothesisRow(name, status ∈ {HOLDS, FAILS, NOT_CHECKED}, decided_by, witness)

and the certificate additionally names `cells_compared` against `cells_not_compared`. A consumer
reading `EXACT` off this drawer is reading a verdict about the cells the roster says were
compared, and the record makes that scope impossible to drop.

THE JOIN WITH [A-7] / atlas/guard_atoms.py — GENUINE, AND IMPORTED (flagged; the charter asked).
[18] (2.7) declares the operational frame as `Λ_K := Bool⟨L,O,J⟩ ⊆ P(K)`, and [16] (6.1) declares
`Λ_c ⊆ Clop(K_c)` a finite Boolean algebra whose designated members cover K_c. That object is
LITERALLY `guard_atoms`' semantic guard algebra B_c = Bool(P_c) ⊆ P(X_c) at ITS (1.2) — same
construction, same generators-to-algebra passage, same atoms. The join runs deeper than the
object: [16] (6.5)'s primitive-pullback-stable atlas

    U ∩ D_a ∩ G_a^{-1}(V) ∈ Λ            (U ∈ Λ_c, V ∈ Λ_d)

IS [A-7]'s (1.6) pullback-closure hypothesis `D_a ∈ B_c` and `g_a^{-1}(U) ∈ B_c ∀U ∈ B_d`, whose
decision procedure with a straddling witness is that note's Corollary 2.2 atom automaton. Two
independently authored MECHANICS notes state one condition.

  * IMPORTED (machinery): the frame and its atoms come from `guard_atoms.guard_quotient` /
    `boolean_algebra`. A finite Boolean subalgebra of a powerset is determined by its atom
    partition and membership is "is a union of atoms" — that is shipped, and re-deriving it here
    would be the copy the disciplines forbid.
  * NOT DELEGATED (the theorem): H0/(6.5) is decided HERE, by this module's own routine. Where
    two notes state one condition, the value is that two implementations agree — the
    standing-witness pattern `axis_congruence` uses against `crystallize` rather than delegating
    to it. The gate ties this drawer's H0 verdict to `guard_atoms.atom_automaton`'s verdict on the
    same plant; that agreement cell is the cheapest regression net between the pair.

THE NUMERAL HAZARD (§7.71's instrument at the statement-number grain — the collision this
drawer's predecessor found and the §4 ledger's s66 accretion block now records). The two notes
translated here number their statements independently and collide constantly: `Thm 6.1` is [16]'s
finite-clopen interchange and [18]'s complete-packet coefficient base-change exchange; `Thm 7.1`
is [16]'s worked nonclopen interchange and [18]'s exact complete-packet closure-descent exchange;
`§2` is [16]'s comparison section and [18]'s five-state mechanics; `(2.5)`, `(6.6)`, `(7.1)` and a
dozen more name different objects on each side. EVERY citation in this module and its gate
therefore carries an explicit `[16]` or `[18]` tag. An untagged numeral in this drawer is a defect,
not a shorthand.

THE DECLARED REDUCT (TRANSCRIBED CANDIDATE — the §7.69 instantiation clause this drawer owes. No
MECHANICS statement licenses it; it is stated to be paid upstream, and is NOT adopted, requested,
or certified here). *[16] Theorem 6.1, [16] Corollary 4.2, and [18] Theorem 7.1 survive
restriction of every completed support K_c to a finite set with the discrete topology — on which
Clop(K_c) = P(K_c), every declared chart is clopen, and the ambient value cell C(K_c, ℝ) is the
finite-dimensional k^{K_c} — of the operational frame L^op_c = Λ_c to a finite Boolean subalgebra
declared by explicit generators, of the primitive partial operations to a finite roster each
supplied with its explicitly enumerated domain D_a ∈ Λ_c, of the pointed future module and raw
algebra cells to finitely generated subspaces over ℚ, and of the retained path roster to words up
to a declared finite length. On that reduct every Cech equalizer is a finite intersection of
rational subspaces, the closure (6.7)/(6.8) reaches its fixed point in at most dim k^{K_c}
rounds, and the trichotomy of [16] §2.4 is decided by exact linear algebra.*

WHY THE RESTRICTION IS CONSERVATIVE, AND WHERE IT IS NOT (the honest half — a consumer must be
able to tell which):

  * [18] §2 ALREADY WORKS THERE. Its (2.2) carrier K = L ⊔ O ⊔ J is a five-element set, its (2.3)
    says "Give K the finite discrete topology... C(K,k) = k^K, and every subset is clopen", and
    its (2.7) frame is the eight-element Bool⟨L,O,J⟩. For the founding instance the reduct is not
    a restriction at all — it is the note's own hypothesis, and the drawer computes [18] §2 and
    §7 as literally stated.
  * [16] Theorem 6.1 IS the finite-clopen doctrine, so instantiating it is what its §6 is for.
    Its own closing line — "The clopen hypothesis is a sufficient patching device, not a claim
    that arbitrary cozero domains are clopen" — is the scope ceiling, carried below as a nonclaim.
  * BUT [16] §7's worked packet is NOT in the reduct and is the note's most substantial content:
    K = [-1,1] with X = ℚ ∩ [-1,1] is an infinite nonclopen cozero packet, and its Theorem 7.1
    exists precisely to discharge the checklist WITHOUT the clopen shortcut. This drawer does not
    compute it. What it does compute, and labels as such, is that example's FINITE FRAME SKELETON:
    the nine-element generated frame ([16] (7.9)), its three chart restrictions ([16] (7.9a)), the
    frame equalizer ([16] (7.9b)) and the note's own printed count 1 + 2² + 2² = 9, all of which
    live in a faithful five-region model of K. The skeleton is a finite model of the generated
    subframe, NOT of O(K), and proves nothing about the analytic cells (7.13)-(7.24).
  * The value cells are rational, not real. [16] (1.3)-(1.5) live in C(K_c, ℝ) and [18] (1.1) sets
    k := ℝ; every vector displayed in [18] §2 is a 0/1 indicator, so the instance is computed
    exactly over ℚ. A packet whose declared cells genuinely need ℝ is outside the reduct, and the
    exactness guard refuses a float rather than comparing roundings.

OUTSIDE THE REDUCT, BY CHARTER (a roster, not an impression). [16]: §1.1-§1.6's compact Hausdorff
completions, uniform density, and the (1.12) compactification-redundancy guard; §2.1's
contravariant Cech equalizer for infinite section objects; §3's H1 completion base change with its
R ⊆ C ⊆ F factorization; §5's crosswalk to the imported D0-D5 gates; §7 entire, as above; §8.6,
§8.7, §8.11 and §8.12, whose carriers are infinite; §10's milestone-3 inverse crystallization.
[18]: §1's coefficient spectrum FCon_A(B) and the whole three-branch fork; §3-§6's coefficient-
marked packets and base change; §4's packet/realization/admission shadows and §5's recognition
theorem; §8's stage frontiers; §9's growth ledger; §11's parameter walls. This drawer computes the
MECHANICS factor of [18] (0.3)'s external product and none of its coefficient factor.

NONCLAIMS (both notes', carried; each a permanent scope ceiling, not a debt). [16] §9: no claim
that operation closure commutes with descent outside one declared packet equipment; that D0-D5
alone imply local recovery, quotient effectivity, or (4.1); that a cover of the realized locus
covers the selected completion; that completion commutes with carrier pullback; that ambient sheaf
descent gives selected algebra or module descent; that frame transport gives value descent; that a
finite clopen atlas theorem covers arbitrary nonclopen cozero domains; that a partial formula's
total continuous extension enlarges its authorized domain; that a typed refusal branch is a
continuous discrete totalization; that state-level interchange supplies path, recovery, identity,
outcome, or provenance comparisons; that pairwise invertible cells supply a triple cocycle; that
finite-path descent supplies maximal traces or excludes inverse-limit ghosts; or that a missing
packet field is a zero defect rather than UNDEFINED. [18] (0.7)'s three load-bearing distinctions
are carried as executable ones: coefficient quotient ≠ state quotient, ambient formula algebra ≠
pointed future closure, and typed partial identity ≠ global empty path. THIS MODULE'S OWN: the
comparison is promoted to a Beck-Chevalley statement about the CELLS IT COMPARED and never to a
monadic distributive law ([16] §2.4's closing sentence); `generated_algebra` and `fiber_partition`
are computed and compared but are NOT claimed to coincide in general (they coincide on the founding
plant, and the gate asserts exactly that, on that plant); and the path cell's maximal-trace half
and the coherence cell above the declared nerve depth are reported NOT_CHECKED on every run.

REFUSALS (atlas/refusal.py owns the taxonomy). Malformed input is declined at the META-LEVEL rung
— `PacketRefusal`, `EmptyPacketRefusal`, `PacketRosterRefusal`, `FrameRefusal`, `ValuationRefusal`,
`EnumerationBudgetRefusal` — each with a registered machine-readable code. Identities this MODULE
asserts about ITS OWN OUTPUT ride the INTEGRITY rung (§7.75) as `OperationClosureIntegrityError`.
Semantic dispositions — the EXACT/DEFECT/UNDEFINED trichotomy, each hypothesis's status, the state
cell's two conjuncts — are VALUES drawn from the declared constant vocabularies below, never
exceptions (§7.72's columns kept apart). THE STRUCTURAL/HYPOTHESIS SPLIT IS LOAD-BEARING: a frame
that is not a Boolean subalgebra is MALFORMED INPUT and refuses, because [16] (6.1) declares Λ_c
to be one; but a frame that is not PULLBACK-STABLE is a HYPOTHESIS FAILURE and returns UNDEFINED,
because [16] §8.1's control is exactly that case and its own words are "the strict comparison is
not yet typed" — a verdict, not a complaint about the caller. §7.80's inhabitation law applies at
every universally quantified verdict: an empty carrier, an empty cover, and an empty frame are
refused, since every equalizer and every cocycle is vacuously satisfied on them. Nothing here
rides `assert`; the taxonomy is identical under `python -O`.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Tuple

from .guard_atoms import boolean_algebra as _guard_boolean_algebra
from .guard_atoms import guard_quotient as _guard_quotient
from .guard_atoms import presentation as _guard_presentation
from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- [16] §2.4's exact trichotomy (SEMANTIC verdicts — values, never exceptions) -----------------

COMPARISON_EXACT = "EXACT"          # λ_P fieldwise invertible on every compared cell
COMPARISON_DEFECT = "DEFECT"        # every cell exists; some component is noninvertible
COMPARISON_UNDEFINED = "UNDEFINED"  # a required formation datum is ABSENT; λ_P was never typed
COMPARISONS: Tuple[str, ...] = (COMPARISON_EXACT, COMPARISON_DEFECT, COMPARISON_UNDEFINED)

# ---- [16] §3's hypothesis roster, as a DECLARED ROSTER (§7.86: the required subset is an object)

HYP_MINUS_1 = "H-1"   # realized-packet formation and effectivity
HYP_0 = "H0"          # common closure-stable refined atlas
HYP_1 = "H1"          # effective support, type, and completion descent
HYP_2 = "H2"          # operation and coverage stability
HYP_3 = "H3"          # ambient frame and value-sheaf descent
HYP_4 = "H4"          # selected raw algebra closure is local
HYP_5 = "H5"          # future-module closure is local and equivariant
HYP_6 = "H6"          # state closure has local recovery and quotient effectivity
HYP_7 = "H7"          # path, recovery, and identity descent
HYP_8 = "H8"          # primitive Beck-Chevalley and higher coherence
HYPOTHESES: Tuple[str, ...] = (HYP_MINUS_1, HYP_0, HYP_1, HYP_2, HYP_3, HYP_4, HYP_5, HYP_6,
                               HYP_7, HYP_8)

STATUS_HOLDS = "HOLDS"
STATUS_FAILS = "FAILS"
STATUS_NOT_CHECKED = "NOT_CHECKED"   # the reduct does not decide it; the roster SAYS so
STATUSES: Tuple[str, ...] = (STATUS_HOLDS, STATUS_FAILS, STATUS_NOT_CHECKED)

# The hypotheses whose FAILURE makes the comparison UNDEFINED rather than DEFECT: [16] §3 calls
# H0 and the typing portion of H2 "formation data", and [16] §2.4(1) says an absent formation
# datum leaves λ_P untyped. Declared as a constant so the rule is an object (§7.86), not a branch.
FORMATION_HYPOTHESES: FrozenSet[str] = frozenset({HYP_MINUS_1, HYP_0, HYP_1, HYP_2})

# ---- the retained packet cells ([16] §1; the projections λ_P is read through) --------------------

CELL_SUPPORT = "support"     # the glued carrier and its outcome strata
CELL_FRAME = "frame"         # the operational frame L^op = Λ
CELL_ALGEBRA = "algebra"     # the behavioral future algebra alg_k(M)  ([18] (2.17))
CELL_MODULE = "module"       # the pointed future module            ([18] (2.12))
CELL_STATE = "state"         # the mixed future kernel               ([16] (3.6)-(3.8))
CELL_PATH = "path"           # words, domains, identities, recoveries
CELLS: Tuple[str, ...] = (CELL_SUPPORT, CELL_FRAME, CELL_ALGEBRA, CELL_MODULE, CELL_STATE,
                          CELL_PATH)

# ---- Corollary 4.2's two conjuncts ([16] (3.7)/(3.8)), each with its own verdict -----------------

STATE_EXACT = "STATE_EXACT"                          # both conjuncts hold
STATE_RECOVERY_FAILS = "STATE_RECOVERY_FAILS"        # (3.7) D_i = E_i fails
STATE_EFFECTIVITY_FAILS = "STATE_EFFECTIVITY_FAILS"  # (3.8) the zigzag does not regenerate E_glob
STATE_BOTH_FAIL = "STATE_BOTH_FAIL"
STATE_VERDICTS: Tuple[str, ...] = (STATE_EXACT, STATE_RECOVERY_FAILS, STATE_EFFECTIVITY_FAILS,
                                   STATE_BOTH_FAIL)

# ---- [18] §2.1's typed outcome strata (2.5): K = L ⊔ O ⊔ J -------------------------------------

OUTCOME_LIVE = "LIVE"                # in some primitive's exact domain
OUTCOME_TERMINATION = "TERMINATION"  # a nonempty attempted word terminates here
OUTCOME_REFUSAL = "REFUSAL"          # a nonempty attempted word is refused here
OUTCOMES: Tuple[str, ...] = (OUTCOME_LIVE, OUTCOME_TERMINATION, OUTCOME_REFUSAL)

# ---- budgets a CARDINALITY selects (§7.83: the guard belongs at the count) -----------------------

MAX_WORD_LENGTH = 12          # the retained finite path roster's declared depth
MAX_FRAME_GENERATORS = 10     # |Λ| = 2^{atoms}; the frame is enumerated
MAX_NERVE_DEPTH = 3           # pairwise, triple: [16] §8.8's lesson is that 2 is not enough


# ---- the meta-level rung: malformed input, declined ----------------------------------------------

class PacketRefusal(AtlasRefusal):
    """The declared packet is not a complete finite typed presentation: a carrier with repeats, an
    operation whose domain or values leave the carrier, two operations claiming one name, a module
    generator of the wrong length, or a chart that is not a subset of the carrier."""
    code = "OPERATION_CLOSURE_PACKET"


class EmptyPacketRefusal(EmptyPresentationRefusal):
    """An empty carrier, an empty cover, or an empty operational frame. Not a small instance — the
    ABSENCE of a packet, on which every Cech equalizer, every cocycle, and both conjuncts of
    Corollary 4.2 are vacuously satisfied (§7.80). [16] (2.1) declares a finite cover OF K_c and
    [16] (6.1) a frame whose designated members COVER K_c; neither is inhabited by nothing."""
    code = "OPERATION_CLOSURE_EMPTY_PACKET"


class PacketRosterRefusal(AtlasRefusal):
    """A by-name lookup into a declared roster named something it does not hold, or named it twice
    (§7.86). Covers the chart roster, the operation roster, the module-generator roster, the
    hypothesis roster HYPOTHESES, the cell roster CELLS, and the verdict vocabularies."""
    code = "OPERATION_CLOSURE_ROSTER"


class FrameRefusal(AtlasRefusal):
    """The declared operational frame is not a finite Boolean subalgebra of P(K) containing the
    charts and every primitive domain — the STRUCTURAL half of [16] (6.1)-(6.4), which declares
    Λ_c to BE such an algebra with L^op_c = Λ_c.

    NOT to be confused with the HYPOTHESIS half. Whether Λ is PULLBACK-STABLE ([16] (6.5), H0) is
    a hypothesis this drawer DECIDES and reports as `UNDEFINED`, never refuses: [16] §8.1 plants
    exactly a non-stable atlas and its own verdict is "chartwise closure changes the atlas, so the
    strict comparison is not yet typed". A drawer that refused §8.1 could not plant it."""
    code = "OPERATION_CLOSURE_FRAME"


class ValuationRefusal(AtlasRefusal):
    """A declared value is outside the exact-arithmetic reduct (a float, complex, or Decimal), or a
    module generator is not a vector over the declared carrier. The notes' cells are equalities of
    subspaces; a float equality is an equality of roundings, so the type is refused at entry rather
    than compared later."""
    code = "OPERATION_CLOSURE_VALUATION"


class EnumerationBudgetRefusal(AtlasRefusal):
    """An enumeration outside the declared budget: a retained path roster deeper than
    `MAX_WORD_LENGTH`, a frame on more than `MAX_FRAME_GENERATORS` generators (|Λ| = 2^atoms), or a
    nerve deeper than `MAX_NERVE_DEPTH`. The theorems are finite, not cheap."""
    code = "OPERATION_CLOSURE_ENUMERATION"


# ---- the integrity rung -------------------------------------------------------------------------

class OperationClosureIntegrityError(AtlasIntegrityError):
    """A certified identity of THIS module failed on well-formed input (§7.75): a returned closure
    is not closed under the marked pullback or the atlas idempotents; the primitive-iterated
    closure disagrees with the all-words closure though [16] (6.6) is functorial; a descent result
    is not the displayed membership equalizer ([16] (3.4)/(3.5)); a returned hypothesis row carries
    a status outside the declared vocabulary or a HOLDS with a witness; the trichotomy disagrees
    with the roster it was derived from; or Corollary 4.2's verdict disagrees with its two
    independently recomputed conjuncts. Each is a residual that must be zero."""
    code = "OPERATION_CLOSURE_INTEGRITY"


# ---- exact rational linear algebra (no floats anywhere) -----------------------------------------

Vector = Tuple[Fraction, ...]


def require_exact(value: Any, where: str) -> Fraction:
    """The exact-arithmetic guard, PARAMETERIZED so a gate can feed it poison (§7.82). Accepts
    ints and Fractions; refuses floats by TYPE rather than comparing roundings later."""
    if isinstance(value, bool):
        return Fraction(int(value))
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, Fraction):
        return value
    raise ValuationRefusal(
        f"the coordinate {value!r} declared at {where} has type {type(value).__name__}, which is "
        "outside the exact-arithmetic reduct (int and Fraction only) -- the notes' cells are "
        "equalities of subspaces, and a float equality is an equality of roundings",
        where=where, offending_type=type(value).__name__)


def _rref(rows: Sequence[Vector], width: int) -> Tuple[Vector, ...]:
    """Reduced row-echelon basis of the span, exact over ℚ. The CANONICAL representative of a
    subspace: two subspaces are equal exactly when their bases are equal as tuples."""
    matrix = [list(r) for r in rows]
    pivot_row = 0
    for col in range(width):
        target = None
        for r in range(pivot_row, len(matrix)):
            if matrix[r][col] != 0:
                target = r
                break
        if target is None:
            continue
        matrix[pivot_row], matrix[target] = matrix[target], matrix[pivot_row]
        lead = matrix[pivot_row][col]
        matrix[pivot_row] = [v / lead for v in matrix[pivot_row]]
        for r in range(len(matrix)):
            if r != pivot_row and matrix[r][col] != 0:
                factor = matrix[r][col]
                matrix[r] = [a - factor * b for a, b in zip(matrix[r], matrix[pivot_row])]
        pivot_row += 1
        if pivot_row == len(matrix):
            break
    return tuple(tuple(row) for row in matrix[:pivot_row])


@dataclass(frozen=True)
class Subspace:
    """A finite-dimensional ℚ-subspace of k^K, carried by its canonical RREF basis. Equality of
    subspaces is equality of this record, so every cell comparison in the notes becomes a tuple
    comparison and the residual is exact."""
    width: int
    basis: Tuple[Vector, ...]

    @property
    def dim(self) -> int:
        return len(self.basis)

    def contains(self, vector: Vector) -> bool:
        return _rref(list(self.basis) + [vector], self.width) == self.basis

    def __le__(self, other: "Subspace") -> bool:
        return all(other.contains(v) for v in self.basis)


def span(vectors: Iterable[Vector], width: int) -> Subspace:
    rows = [tuple(v) for v in vectors]
    for row in rows:
        if len(row) != width:
            raise ValuationRefusal(
                f"a vector of length {len(row)} was supplied for a carrier of size {width}",
                supplied_length=len(row), expected_length=width)
    return Subspace(width=width, basis=_rref(rows, width))


def _nullspace(rows: Sequence[Vector], width: int) -> Tuple[Vector, ...]:
    """A basis of {phi : <row, phi> = 0 for every row}, exact over ℚ."""
    basis = _rref(rows, width)
    pivots: List[int] = []
    for row in basis:
        for col in range(width):
            if row[col] != 0:
                pivots.append(col)
                break
    free = [c for c in range(width) if c not in pivots]
    out: List[Vector] = []
    for f in free:
        vec = [Fraction(0)] * width
        vec[f] = Fraction(1)
        for row, p in zip(basis, pivots):
            vec[p] = -row[f]
        out.append(tuple(vec))
    return tuple(out)


# ---- the declared finite packet ------------------------------------------------------------------

@dataclass(frozen=True)
class PartialOperation:
    """One primitive typed partial operation a : K ⇀ K ([16] (1.8), [18] (2.4)). `table`'s KEYS ARE
    the exact live domain D_a, explicitly enumerated — nothing is totalized. [18] (2.6) is explicit
    that the zero extension records only the live-domain function and encodes NEITHER termination
    NOR refusal; those stay in the path/outcome cell."""
    name: str
    table: Dict[Any, Any]

    @property
    def domain(self) -> FrozenSet:
        return frozenset(self.table)


@dataclass(frozen=True)
class Packet:
    """The declared finite reduct: a finite carrier K with the discrete topology, the operational
    frame declared by BOOLEAN GENERATORS ([18] (2.7)'s `Bool⟨L,O,J⟩` shape), a finite roster of
    primitive partial operations, the pointed future module's named generators as exact rational
    vectors, and a finite Cech cover by frame elements. Build through `packet(...)`, which
    validates; the dataclass itself is a record."""
    carrier: Tuple[Any, ...]
    frame_generators: Dict[str, FrozenSet]
    operations: Tuple[PartialOperation, ...]
    module_generators: Dict[str, Vector]
    cover: Dict[str, FrozenSet]

    @property
    def width(self) -> int:
        return len(self.carrier)

    @property
    def index(self) -> Dict[Any, int]:
        return {x: i for i, x in enumerate(self.carrier)}

    def operation(self, name: str) -> PartialOperation:
        for op in self.operations:
            if op.name == name:
                return op
        raise PacketRosterRefusal(
            f"operation {name!r} is not in the declared roster",
            requested=name, declared=tuple(op.name for op in self.operations))


def indicator(pkt: "Packet", subset: Iterable[Any]) -> Vector:
    """1_U as an exact rational vector — the atlas idempotent of [16] (6.2)/(6.3)."""
    members = frozenset(subset)
    return tuple(Fraction(1) if x in members else Fraction(0) for x in pkt.carrier)


def packet(carrier: Iterable[Any],
           frame_generators: Mapping[str, Iterable[Any]],
           operations: Iterable[PartialOperation] = (),
           module_generators: Optional[Mapping[str, Sequence[Any]]] = None,
           cover: Optional[Mapping[str, Iterable[Any]]] = None) -> Packet:
    """Build and VALIDATE a declared packet. Parameterized (never an import-time assertion) so a
    gate can feed it poison and read the typed refusal — §7.82."""
    points = tuple(carrier)
    gens = {name: frozenset(members) for name, members in dict(frame_generators).items()}
    ops = tuple(operations)
    raw_module = dict(module_generators or {})
    module = {name: tuple(require_exact(v, f"module generator {name!r}") for v in vec)
              for name, vec in raw_module.items()}
    charts = {name: frozenset(members) for name, members in dict(cover or {}).items()}
    pkt = Packet(carrier=points, frame_generators=gens, operations=ops,
                 module_generators=module, cover=charts)
    require_packet(pkt)
    # the STRUCTURAL frame conditions of [16] (6.1)/(6.4) are packet well-formedness, so the
    # public constructor enforces them and a malformed packet cannot exist. `require_packet` stays
    # frame-free because every entry re-enters it and computing Lambda on each call would be
    # quadratic; `operational_frame` is the one authority for the frame clauses.
    operational_frame(pkt)
    return pkt


def require_packet(pkt: Packet) -> None:
    """Every clause of the declared reduct, as EXPLICIT raises (identical under `python -O`).
    Parameterized so a gate can feed it a forged packet (§7.82)."""
    if not pkt.carrier:
        raise EmptyPacketRefusal(
            "the carrier K is empty -- every Cech equalizer, every cocycle, and both conjuncts of "
            "Corollary 4.2 are vacuously satisfied on it (SS7.80)", carrier_size=0)
    if len(set(pkt.carrier)) != len(pkt.carrier):
        raise PacketRefusal(
            "the carrier repeats a point -- an explicitly enumerated carrier is a roster, not a "
            "multiset", declared=len(pkt.carrier), distinct=len(set(pkt.carrier)))
    if not pkt.frame_generators:
        raise EmptyPacketRefusal(
            "the operational frame has no generators -- [16] (6.1) declares a finite Boolean "
            "algebra whose designated members COVER K_c, and the empty generating family declares "
            "no chart at all", carrier_size=len(pkt.carrier))
    if not pkt.cover:
        raise EmptyPacketRefusal(
            "the Cech cover is empty -- [16] (2.1) declares a finite cover OF K_c, and a "
            "comparison between two functors on the empty diagram is vacuous (SS7.80)",
            carrier_size=len(pkt.carrier))
    if len(pkt.frame_generators) > MAX_FRAME_GENERATORS:
        raise EnumerationBudgetRefusal(
            f"{len(pkt.frame_generators)} frame generators were declared, above the budget of "
            f"{MAX_FRAME_GENERATORS} -- the frame Lambda is ENUMERATED and has up to 2^atoms "
            "elements", generators=len(pkt.frame_generators), budget=MAX_FRAME_GENERATORS)
    carrier_set = frozenset(pkt.carrier)
    for name, members in pkt.frame_generators.items():
        if not isinstance(name, str) or not name:
            raise PacketRefusal(f"a frame generator carries a non-string name {name!r}")
        stray = tuple(sorted(map(repr, members - carrier_set)))
        if stray:
            raise PacketRefusal(
                f"frame generator {name!r} names point(s) {stray} outside the carrier",
                generator=name, outside=stray)
    for name, members in pkt.cover.items():
        if not isinstance(name, str) or not name:
            raise PacketRefusal(f"a chart carries a non-string name {name!r}")
        stray = tuple(sorted(map(repr, members - carrier_set)))
        if stray:
            raise PacketRefusal(f"chart {name!r} names point(s) {stray} outside the carrier",
                                chart=name, outside=stray)
        if not members:
            raise EmptyPacketRefusal(
                f"chart {name!r} is empty -- an empty chart contributes a vacuous equalizer row "
                "(SS7.80)", chart=name)
    seen: Dict[str, int] = {}
    for op in pkt.operations:
        if not isinstance(op.name, str) or not op.name:
            raise PacketRefusal(f"an operation carries a non-string name {op.name!r}")
        if op.name in seen:
            raise PacketRefusal(
                f"operation name {op.name!r} is claimed twice -- a word NAMES its letters, so a "
                "name is registered once (SS7.71)", operation=op.name)
        seen[op.name] = 1
        for key, value in op.table.items():
            if key not in carrier_set:
                raise PacketRefusal(
                    f"operation {op.name!r} has domain point {key!r} outside the carrier",
                    operation=op.name, point=key)
            if value not in carrier_set:
                raise PacketRefusal(
                    f"operation {op.name!r} sends {key!r} to {value!r}, outside the carrier",
                    operation=op.name, point=key, image=value)
    for name, vec in pkt.module_generators.items():
        if not isinstance(name, str) or not name:
            raise PacketRefusal(f"a module generator carries a non-string name {name!r}")
        if len(vec) != len(pkt.carrier):
            raise ValuationRefusal(
                f"module generator {name!r} has length {len(vec)} for a carrier of size "
                f"{len(pkt.carrier)}", generator=name, supplied_length=len(vec),
                expected_length=len(pkt.carrier))


# ---- the operational frame Λ, via the shipped [A-7] machinery (THE JOIN; see the docstring) -----

@dataclass(frozen=True)
class OperationalFrame:
    """L^op_c = Λ_c ([16] (6.1) and its displayed equality; [18] (2.7)). Carried by its ATOMS and
    its enumerated elements — a finite Boolean subalgebra of P(K) is determined by its atom
    partition, and membership is "is a union of atoms".

    `atoms` and `elements` come from `guard_atoms`, whose B_c = Bool(P_c) at ITS (1.2) is this same
    construction on the same kind of generating family (the module docstring's THE JOIN)."""
    carrier: Tuple[Any, ...]
    generators: Tuple[str, ...]
    atoms: Tuple[FrozenSet, ...]
    elements: Tuple[FrozenSet, ...]

    @property
    def size(self) -> int:
        return len(self.elements)

    def contains(self, subset: Iterable[Any]) -> bool:
        return frozenset(subset) in frozenset(self.elements)

    def straddled_atom(self, subset: Iterable[Any]) -> Optional[Tuple[Any, Any, int]]:
        """The witness that a subset is NOT in Λ: two points of ONE atom on opposite sides."""
        target = frozenset(subset)
        for i, atom in enumerate(self.atoms):
            inside = tuple(x for x in self.carrier if x in atom and x in target)
            outside = tuple(x for x in self.carrier if x in atom and x not in target)
            if inside and outside:
                return inside[0], outside[0], i
        return None


def operational_frame(pkt: Packet) -> OperationalFrame:
    """Λ from its declared Boolean generators, and the STRUCTURAL half of [16] (6.1)-(6.4)
    enforced: the frame must contain every chart and every primitive domain, and its designated
    members must cover K. Whether it is PULLBACK-STABLE is H0's business, not this function's."""
    require_packet(pkt)
    names = tuple(pkt.frame_generators)
    guard = _guard_presentation({"K": pkt.carrier},
                                {"K": {n: pkt.frame_generators[n] for n in names}})
    quotient = _guard_quotient(guard, "K")
    algebra = _guard_boolean_algebra(guard, "K")
    frame = OperationalFrame(carrier=pkt.carrier, generators=names, atoms=quotient.atoms,
                             elements=tuple(algebra.elements or ()))
    union: FrozenSet = frozenset()
    for name, chart in pkt.cover.items():
        if not frame.contains(chart):
            straddle = frame.straddled_atom(chart)
            raise FrameRefusal(
                f"chart {name!r} is not an element of the declared operational frame Lambda -- "
                f"[16] (6.1) requires L^op_c = Lambda_c and every selected chart to be an admitted "
                f"frame element; the atom containing {straddle[0]!r} also contains {straddle[1]!r}, "
                "which the chart excludes" if straddle else
                f"chart {name!r} is not an element of the declared operational frame Lambda",
                chart=name, frame_size=frame.size)
        union = union | chart
    if union != frozenset(pkt.carrier):
        missing = tuple(sorted(map(repr, frozenset(pkt.carrier) - union)))
        raise FrameRefusal(
            f"the declared charts do not cover K -- point(s) {missing} lie in no chart, and "
            "[16] (2.1)/(6.1) declare a COVER of the completed support",
            uncovered=missing, n_charts=len(pkt.cover))
    for op in pkt.operations:
        if not frame.contains(op.domain):
            straddle = frame.straddled_atom(op.domain)
            raise FrameRefusal(
                f"the exact domain D_a of operation {op.name!r} is not an element of Lambda -- "
                "[16] (6.4) declares every primitive domain to be a clopen cozero IN the frame"
                + (f"; the atom containing {straddle[0]!r} also contains {straddle[1]!r}, which "
                   "the domain excludes" if straddle else ""),
                operation=op.name, frame_size=frame.size)
    return frame


# ---- [16] (1.11)/(6.6): word domains and the zero-extended marked pullback ------------------------

def require_word(pkt: Packet, word: Sequence[str]) -> Tuple[str, ...]:
    """A by-name lookup into the operation roster, validated at entry (§7.86), with the length
    budget checked at the count (§7.83)."""
    letters = tuple(word)
    if len(letters) > MAX_WORD_LENGTH:
        raise EnumerationBudgetRefusal(
            f"a word of length {len(letters)} exceeds the declared retained-path depth "
            f"{MAX_WORD_LENGTH}", length=len(letters), budget=MAX_WORD_LENGTH)
    declared = tuple(op.name for op in pkt.operations)
    for letter in letters:
        if letter not in declared:
            raise PacketRosterRefusal(
                f"the word names operation {letter!r}, which is not in the declared roster",
                requested=letter, declared=declared)
    return letters


@dataclass(frozen=True)
class Word:
    """A retained raw word with its complete path data ([16] §1.5, [18] §2.4's eight retained
    items). `letters` are in EXECUTION order, first applied first; `algebraic_form` prints the
    [16] (1.10) composite order a_m⋯a_1. The convention is a CALLABLE of the word rather than an
    unwritten habit (§7.82).

    THE DISTINCTION [18] (0.7) AND (2.20) CALL LOAD-BEARING: a partial identity is NOT the global
    empty path. `domain` is the exact D_w ([16] (1.11)); the empty word's domain is all of K; and
    [18] §10.7's RED is precisely the collapse of the two."""
    letters: Tuple[str, ...]
    domain: FrozenSet
    endpoints: Dict[Any, Any]
    vertices: Dict[Any, Tuple[Any, ...]]

    @property
    def length(self) -> int:
        return len(self.letters)

    @property
    def is_empty_word(self) -> bool:
        return not self.letters

    def algebraic_form(self) -> str:
        """[16] (1.10)'s composite order — appending chronologically PREPENDS algebraically."""
        return "*".join(reversed(self.letters)) if self.letters else "epsilon"


def word(pkt: Packet, letters: Sequence[str]) -> Word:
    """The exact word domain ([16] (1.11)) with every intermediate vertex retained ([16] §1.5's
    roster; [18] §2.4 items 3 and 6). Vertices are retained because [16] Theorem 6.1 hypothesis 6
    requires completed paths to restrict by pulling back ALL intermediate vertices — a path cell
    that kept only endpoints could not satisfy it."""
    require_packet(pkt)
    chosen = require_word(pkt, letters)
    domain: List[Any] = []
    endpoints: Dict[Any, Any] = {}
    vertices: Dict[Any, Tuple[Any, ...]] = {}
    for x in pkt.carrier:
        trail = [x]
        current = x
        alive = True
        for letter in chosen:
            op = pkt.operation(letter)
            if current not in op.table:
                alive = False
                break
            current = op.table[current]
            trail.append(current)
        if alive:
            domain.append(x)
            endpoints[x] = current
            vertices[x] = tuple(trail)
    return Word(letters=chosen, domain=frozenset(domain), endpoints=endpoints, vertices=vertices)


def marked_pullback(pkt: Packet, w: Word, vector: Vector) -> Vector:
    """G_w^# f := 1_{D_w}(f ∘ G_w) ([16] (6.6), [18] (2.6)) — the zero-extended pullback into the
    corner 1_{D_w}k^K. [16] is explicit that it is generally neither unital nor injective and that
    it DOES NOT ENCODE REFUSAL; the domain mark and the typed outcome stay separate cells."""
    index = pkt.index
    out: List[Fraction] = []
    for x in pkt.carrier:
        if x in w.domain:
            out.append(vector[index[w.endpoints[x]]])
        else:
            out.append(Fraction(0))
    return tuple(out)


# ---- [16] (6.8): the linear future closure -------------------------------------------------------

def restricted_operation(pkt: Packet, op: PartialOperation, source: FrozenSet,
                         target: FrozenSet) -> PartialOperation:
    """The local operation on a chart, with [16] H0 (3.1)'s typing: its domain is
    U_source ∩ D_a ∩ G_a^{-1}(U_target).

    THE SOURCE AND TARGET ARE SEPARATE PARAMETERS ON PURPOSE. [16] §8.12 is a whole control
    devoted to the point that "a section on U cannot be pulled back on the same source chart":
    omitting the G_a^{-1}(U) refinement makes local operation closure undefined. Making both
    charts explicit arguments turns that control into something a gate can FEED (§7.82) rather
    than something a comment asks the reader to respect."""
    table = {x: y for x, y in op.table.items() if x in source and y in target}
    return PartialOperation(name=op.name, table=table)


def operation_closure(pkt: Packet, generators: Sequence[Vector], *,
                      region: Optional[FrozenSet] = None,
                      frame: Optional[OperationalFrame] = None) -> Subspace:
    """OpCl ([16] (6.8)) on a region: the linear span of the declared generators together with
    every atlas-idempotent multiple 1_U v (U ∈ Λ restricted to the region) and every marked
    pullback G_w^# v, iterated to its fixed point.

    CLOSING UNDER THE PRIMITIVES SUFFICES, AND THAT IS A THEOREM, NOT A SHORTCUT. The marked
    pullback is functorial —

        G_a^#(G_b^# f) = 1_{D_a}((1_{D_b}(f∘G_b))∘G_a)
                       = 1_{D_a ∩ G_a^{-1}(D_b)}(f∘G_b∘G_a) = G_{ba}^# f

    — using [16] (1.11) for the middle equality, so the fixed point of the primitive step already
    contains every word pullback. `verify_closure` re-derives the same subspace from the ALL-WORDS
    route up to the declared depth and requires the two to agree; that tie is what licenses the
    cheaper iteration. [16] (6.8) is a LINEAR closure — "not closure under multiplication by the
    whole raw algebra; the atlas idempotents appear only because finite chart patching requires
    them" — and this routine is linear accordingly."""
    require_packet(pkt)
    frame = frame if frame is not None else operational_frame(pkt)
    region = frozenset(pkt.carrier) if region is None else frozenset(region)
    idempotents = tuple(indicator(pkt, e & region) for e in frame.elements)
    current = span([tuple(v) for v in generators], pkt.width)
    while True:
        fresh: List[Vector] = list(current.basis)
        for v in current.basis:
            for mark in idempotents:
                fresh.append(tuple(a * b for a, b in zip(mark, v)))
        for op in pkt.operations:
            local = restricted_operation(pkt, op, region, region)
            local_pkt = Packet(carrier=pkt.carrier, frame_generators=pkt.frame_generators,
                               operations=(local,), module_generators={}, cover=pkt.cover)
            w = word(local_pkt, (local.name,))
            for v in current.basis:
                fresh.append(marked_pullback(local_pkt, w, v))
        grown = span(fresh, pkt.width)
        if grown.basis == current.basis:
            return current
        current = grown


def all_words_closure(pkt: Packet, generators: Sequence[Vector], *,
                      region: Optional[FrozenSet] = None, depth: int = 6,
                      frame: Optional[OperationalFrame] = None) -> Subspace:
    """The SAME closure by the literal [16] (6.7)/(6.8) route: enumerate every word up to `depth`
    and adjoin every G_w^# v beside every atlas-idempotent multiple. Independent of
    `operation_closure`'s primitive iteration, and the two are tied by `verify_closure`."""
    require_packet(pkt)
    if depth > MAX_WORD_LENGTH:
        raise EnumerationBudgetRefusal(
            f"an all-words enumeration to depth {depth} exceeds the declared retained-path depth "
            f"{MAX_WORD_LENGTH}", depth=depth, budget=MAX_WORD_LENGTH)
    frame = frame if frame is not None else operational_frame(pkt)
    region = frozenset(pkt.carrier) if region is None else frozenset(region)
    locals_ = tuple(restricted_operation(pkt, op, region, region) for op in pkt.operations)
    local_pkt = Packet(carrier=pkt.carrier, frame_generators=pkt.frame_generators,
                       operations=locals_, module_generators={}, cover=pkt.cover)
    idempotents = tuple(indicator(pkt, e & region) for e in frame.elements)
    vectors: List[Vector] = [tuple(v) for v in generators]
    names = tuple(op.name for op in locals_)
    for length in range(1, depth + 1):
        for letters in product(names, repeat=length):
            w = word(local_pkt, letters)
            for v in list(generators):
                vectors.append(marked_pullback(local_pkt, w, tuple(v)))
    marked: List[Vector] = list(vectors)
    for v in vectors:
        for mark in idempotents:
            marked.append(tuple(a * b for a, b in zip(mark, v)))
    return span(marked, pkt.width)


def verify_closure(pkt: Packet, result: Subspace, generators: Sequence[Vector], *,
                   region: Optional[FrozenSet] = None, depth: int = 6) -> None:
    """The closure certificate, RE-CHECKED from the returned record alone (§7.75/§7.82):

      (a) the result CONTAINS the declared generators (a closure adjoins, it never deletes);
      (b) the result is CLOSED under every atlas idempotent 1_U and every primitive marked
          pullback — the fixed-point property [16] (6.8) asserts, tested directly on the basis;
      (c) THE TWO-ROUTE TIE: the primitive-iterated closure equals the ALL-WORDS closure to the
          declared depth. [16] §2.2 warns that "the closure is idempotent only after all words and
          structural cells in this roster have been included", so an implementation that iterated
          primitives WITHOUT the functoriality argument would be asserting exactly what it failed
          to check."""
    require_packet(pkt)
    frame = operational_frame(pkt)
    region_set = frozenset(pkt.carrier) if region is None else frozenset(region)
    for v in generators:
        require(result.contains(tuple(v)), OperationClosureIntegrityError,
                "OpCl CONTAINS its declared generators ([16] (6.8) adjoins, never deletes)",
                "a declared module generator is outside the returned closure")
    for v in result.basis:
        for element in frame.elements:
            mark = indicator(pkt, element & region_set)
            require(result.contains(tuple(a * b for a, b in zip(mark, v))),
                    OperationClosureIntegrityError,
                    "OpCl is closed under every atlas idempotent 1_U, U in Lambda ([16] (6.8))",
                    f"a chart-idempotent multiple of a basis vector left the closure "
                    f"(|Lambda| = {frame.size})", frame_size=frame.size)
        for op in pkt.operations:
            local = restricted_operation(pkt, op, region_set, region_set)
            local_pkt = Packet(carrier=pkt.carrier, frame_generators=pkt.frame_generators,
                               operations=(local,), module_generators={}, cover=pkt.cover)
            w = word(local_pkt, (local.name,))
            require(result.contains(marked_pullback(local_pkt, w, v)),
                    OperationClosureIntegrityError,
                    "OpCl is closed under every primitive marked pullback G_a^# ([16] (6.6))",
                    f"the {op.name!r}-pullback of a basis vector left the closure",
                    operation=op.name)
    literal = all_words_closure(pkt, generators, region=region_set, depth=depth, frame=frame)
    require(literal.basis == result.basis, OperationClosureIntegrityError,
            "THE TWO-ROUTE TIE: the primitive-iterated closure equals the literal ALL-WORDS "
            "closure of [16] (6.7)/(6.8) to the declared depth -- the functoriality of the marked "
            "pullback is what licenses the cheaper route, and it is CHECKED, not assumed",
            f"primitive route dim {result.dim}, all-words route dim {literal.dim}",
            primitive_dim=result.dim, all_words_dim=literal.dim, depth=depth)


# ---- Desc: the displayed membership equalizer ([16] (3.4)/(3.5)) ---------------------------------

def restrict(pkt: Packet, vector: Vector, region: FrozenSet) -> Vector:
    """1_U f — the literal chart restriction of [16] Theorem 6.1 hypothesis 4."""
    return tuple(v if x in region else Fraction(0) for x, v in zip(pkt.carrier, vector))


def restrict_subspace(pkt: Packet, cell: Subspace, region: FrozenSet) -> Subspace:
    """1_U M — the local cell of a global one, the "literal images" of [16] Thm 6.1 hypothesis 4."""
    return span([restrict(pkt, v, region) for v in cell.basis], pkt.width)


def descend(pkt: Packet, local_cells: Mapping[str, Subspace]) -> Subspace:
    """Desc — the Cech equalizer in the DISPLAYED membership form of [16] (3.4)/(3.5):

        Desc(M_•) = { f : f|_{U_i} ∈ M_i for every chart i }

    This is H4/H5's own boxed statement read as a routine, which is the point: the drawer computes
    the hypothesis rather than paraphrasing it. Matching on overlaps is automatic for restrictions
    of a global section, so the content is entirely the MEMBERSHIP condition — [16] §3's H4 says
    exactly that ("Restricting a global expression is automatic; gluing locally generated
    expressions back into the selected global algebra is the load-bearing direction")."""
    require_packet(pkt)
    for name in local_cells:
        if name not in pkt.cover:
            raise PacketRosterRefusal(
                f"a local cell was supplied for chart {name!r}, which is not in the declared cover",
                requested=name, declared=tuple(pkt.cover))
    missing = tuple(sorted(n for n in pkt.cover if n not in local_cells))
    if missing:
        raise PacketRosterRefusal(
            f"no local cell was supplied for chart(s) {missing} -- the equalizer of [16] "
            "(3.4)/(3.5) ranges over EVERY chart, and a missing row would be a silently weaker "
            "condition", missing_charts=missing, declared=tuple(pkt.cover))
    equations: List[Vector] = []
    for name, region in pkt.cover.items():
        cell = local_cells[name]
        inside = [i for i, x in enumerate(pkt.carrier) if x in region]
        rows = [tuple(v[i] for i in inside) for v in cell.basis]
        for phi in _nullspace(rows, len(inside)):
            full = [Fraction(0)] * pkt.width
            for slot, i in enumerate(inside):
                full[i] = phi[slot]
            equations.append(tuple(full))
    if not equations:
        return span([tuple(Fraction(1) if i == j else Fraction(0) for i in range(pkt.width))
                     for j in range(pkt.width)], pkt.width)
    return span(_nullspace(equations, pkt.width), pkt.width)


# ---- the state cell: [18] (2.22)-(2.25), [16] (3.6)-(3.8) ---------------------------------------

def fiber_partition(pkt: Packet, cell: Subspace) -> Tuple[FrozenSet, ...]:
    """The kernel of a cell: the partition of K by "no function in the cell separates these two
    points" ([18] (2.22)/(2.23) for M_K^0, (2.24) after closure). Canonical order: by the first
    carrier position each class contains."""
    seen: Dict[Tuple[Fraction, ...], int] = {}
    groups: List[List[Any]] = []
    for i, x in enumerate(pkt.carrier):
        key = tuple(v[i] for v in cell.basis)
        if key not in seen:
            seen[key] = len(groups)
            groups.append([])
        groups[seen[key]].append(x)
    return tuple(frozenset(g) for g in groups)


def generated_algebra(pkt: Packet, cell: Subspace) -> Subspace:
    """alg_k(M) ([18] (2.17)/(2.18)) — the behavioral future algebra: the smallest subspace
    containing the cell and closed under POINTWISE MULTIPLICATION.

    KEPT TYPOGRAPHICALLY APART FROM THE AMBIENT FORMULA ALGEBRA, which is [18] §2.3's own
    instruction: "This notation prevents the full formula algebra from being mistaken for the
    smaller algebra of presently realized future distinctions." On the founding plant it coincides
    with the functions constant on `fiber_partition`'s classes; this module does NOT claim they
    coincide in general (an algebra without a unit need not contain a class indicator), and the
    gate asserts the coincidence only where [18] (2.17) states it."""
    current = cell
    while True:
        fresh = list(current.basis)
        for u in current.basis:
            for v in current.basis:
                fresh.append(tuple(a * b for a, b in zip(u, v)))
        grown = span(fresh, pkt.width)
        if grown.basis == current.basis:
            return current
        current = grown


def _equivalence_closure(points: Sequence[Any],
                         pairs: Iterable[Tuple[Any, Any]]) -> Tuple[FrozenSet, ...]:
    """EqCl_R ([16] (3.8)) — the equivalence closure of a union of relations, by union-find."""
    parent = {x: x for x in points}

    def find(x: Any) -> Any:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in pairs:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    groups: Dict[Any, List[Any]] = {}
    for x in points:
        groups.setdefault(find(x), []).append(x)
    order = []
    seen = set()
    for x in points:
        root = find(x)
        if root not in seen:
            seen.add(root)
            order.append(frozenset(groups[root]))
    return tuple(order)


def _pairs_of(blocks: Sequence[FrozenSet]) -> FrozenSet:
    return frozenset((a, b) for blk in blocks for a in blk for b in blk)


@dataclass(frozen=True)
class DomainSaturation:
    """[18] §10.5 — whether a primitive's exact domain is SATURATED for a congruence, i.e.
    q^{-1}(q(D_a)) = D_a ([18] (10.12)).

    THE MINIMAL RED AGAINST CHECKING ONLY THE FORMULA, in that control's own words. [18] §10.5
    plants Q = {u,v} with u ~ v and D = {u}: the endpoint formula may be constant and the operation
    still has no exact descended domain, because the quotient cannot tell a live point from a dead
    one inside a single class. The verdict is a VALUE with the offending pair — the control's own
    typed outcome is `UNDEFINED(DOMAIN_SATURATION)`, a disposition of the request, not a refusal of
    the caller."""
    operation: str
    saturated: bool
    domain: FrozenSet
    saturation: FrozenSet
    witness: Optional[Tuple[Any, Any]]


def domain_saturation(pkt: Packet, operation: str,
                      kernel: Sequence[FrozenSet]) -> DomainSaturation:
    """[18] (10.12): is D_a saturated for the supplied congruence? Parameterized on both the
    operation NAME (validated against the declared roster, §7.86) and the kernel, so a gate can
    feed it the control's own two-point plant (§7.82)."""
    require_packet(pkt)
    op = pkt.operation(operation)
    blocks = tuple(frozenset(b) for b in kernel)
    covered: List[Any] = []
    for blk in blocks:
        covered.extend(blk)
    if sorted(map(repr, covered)) != sorted(map(repr, pkt.carrier)):
        raise PacketRefusal(
            "the supplied kernel is not a partition of the carrier",
            block_members=len(covered), carrier_size=pkt.width)
    saturation: FrozenSet = frozenset()
    for blk in blocks:
        if blk & op.domain:
            saturation = saturation | blk
    witness: Optional[Tuple[Any, Any]] = None
    if saturation != op.domain:
        for blk in blocks:
            inside = tuple(x for x in pkt.carrier if x in blk and x in op.domain)
            outside = tuple(x for x in pkt.carrier if x in blk and x not in op.domain)
            if inside and outside:
                witness = (inside[0], outside[0])
                break
    return DomainSaturation(operation=operation, saturated=saturation == op.domain,
                            domain=op.domain, saturation=saturation, witness=witness)


@dataclass(frozen=True)
class StateInterchange:
    """Corollary 4.2 ([16] (4.2)): the state component is an isomorphism EXACTLY when local
    recovery (3.7) and quotient effectivity (3.8) both hold.

    THE TWO CONJUNCTS ARE SEPARATE FIELDS BECAUSE THEY DETECT DIFFERENT FAILURES — [16] §10's
    second structural fact: "Global mixed futures can split a local class, and a global equality
    can lack a local zigzag. Local recovery and quotient effectivity detect those failures
    separately." A single boolean would erase the distinction the corollary exists to draw."""
    verdict: str
    local_recovery: bool
    quotient_effectivity: bool
    global_classes: Tuple[FrozenSet, ...]
    chart_classes: Dict[str, Tuple[FrozenSet, ...]]
    regenerated_classes: Tuple[FrozenSet, ...]
    recovery_witness: Optional[Tuple[str, Any, Any]]
    effectivity_witness: Optional[Tuple[Any, Any]]
    n_global: int
    n_regenerated: int


def state_interchange(pkt: Packet, global_kernel: Sequence[FrozenSet],
                      chart_kernels: Optional[Mapping[str, Sequence[FrozenSet]]] = None
                      ) -> StateInterchange:
    """Corollary 4.2 on the declared cover. `global_kernel` is E_glob as a partition of K;
    `chart_kernels` are the authored chartwise closed kernels E_i, defaulting to the exact
    restrictions D_i of [16] (3.6) — the default makes local recovery hold BY CONSTRUCTION, so a
    gate that wants the (3.7) RED must author E_i itself, which is exactly [16]'s point that the
    two conjuncts are independent.

    (3.7) local recovery: D_i := (ι_i × ι_i)^{-1}(E_glob) equals the authored E_i.
    (3.8) quotient effectivity: E_glob = EqCl_R(⋃_i (ι_i × ι_i)(D_i)).

    [16] is explicit that "Only after local recovery may D_i in (3.8) be replaced by E_i", so the
    zigzag is always built from the RESTRICTIONS D_i, never from the authored kernels."""
    require_packet(pkt)
    frame = operational_frame(pkt)
    del frame
    glob = tuple(frozenset(b) for b in global_kernel)
    covered: List[Any] = []
    for blk in glob:
        covered.extend(blk)
    if sorted(map(repr, covered)) != sorted(map(repr, pkt.carrier)):
        raise PacketRefusal(
            "the supplied global kernel is not a partition of the carrier",
            block_members=len(covered), carrier_size=pkt.width)
    glob_pairs = _pairs_of(glob)
    restrictions: Dict[str, Tuple[FrozenSet, ...]] = {}
    for name, region in pkt.cover.items():
        members = tuple(x for x in pkt.carrier if x in region)
        pairs = [(a, b) for a in members for b in members if (a, b) in glob_pairs]
        restrictions[name] = _equivalence_closure(members, pairs)
    authored = {name: tuple(frozenset(b) for b in blocks)
                for name, blocks in dict(chart_kernels or {}).items()}
    for name in authored:
        if name not in pkt.cover:
            raise PacketRosterRefusal(
                f"an authored chart kernel was supplied for {name!r}, which is not a declared "
                "chart", requested=name, declared=tuple(pkt.cover))
    chart_classes = {name: authored.get(name, restrictions[name]) for name in pkt.cover}

    recovery = True
    recovery_witness: Optional[Tuple[str, Any, Any]] = None
    for name in pkt.cover:
        want = _pairs_of(restrictions[name])
        got = _pairs_of(chart_classes[name])
        if want != got:
            recovery = False
            diff = sorted(want ^ got, key=lambda p: (repr(p[0]), repr(p[1])))
            recovery_witness = (name, diff[0][0], diff[0][1])
            break

    zigzag: List[Tuple[Any, Any]] = []
    for name in pkt.cover:
        for blk in restrictions[name]:
            members = sorted(blk, key=repr)
            for a in members[1:]:
                zigzag.append((members[0], a))
    regenerated = _equivalence_closure(pkt.carrier, zigzag)
    effectivity = _pairs_of(regenerated) == glob_pairs
    effectivity_witness: Optional[Tuple[Any, Any]] = None
    if not effectivity:
        diff = sorted(_pairs_of(regenerated) ^ glob_pairs, key=lambda p: (repr(p[0]), repr(p[1])))
        effectivity_witness = diff[0]

    if recovery and effectivity:
        verdict = STATE_EXACT
    elif recovery:
        verdict = STATE_EFFECTIVITY_FAILS
    elif effectivity:
        verdict = STATE_RECOVERY_FAILS
    else:
        verdict = STATE_BOTH_FAIL
    result = StateInterchange(
        verdict=verdict, local_recovery=recovery, quotient_effectivity=effectivity,
        global_classes=glob, chart_classes=chart_classes, regenerated_classes=regenerated,
        recovery_witness=recovery_witness, effectivity_witness=effectivity_witness,
        n_global=len(glob), n_regenerated=len(regenerated))
    verify_state_interchange(pkt, result)
    return result


def verify_state_interchange(pkt: Packet, result: StateInterchange) -> None:
    """Corollary 4.2's certificate, RE-CHECKED from the returned record alone (§7.75/§7.82):

      (a) the verdict is one of the DECLARED vocabulary and MATCHES its two conjunct fields — the
          four-way verdict is derived data and must not drift from the booleans it summarizes;
      (b) the regenerated relation is REBUILT here from the chart restrictions and required to
          equal the record's, so a record cannot claim a zigzag it does not have;
      (c) [16] (3.8) is a REFINEMENT statement in one direction always: the zigzag closure is
          contained in E_glob whenever the restrictions are, so a record whose regenerated relation
          exceeds E_glob is impossible and is caught here;
      (d) a claimed witness is REAL — a recovery witness is a pair the two kernels genuinely
          disagree on, an effectivity witness a pair the zigzag genuinely misses."""
    require_packet(pkt)
    require(result.verdict in STATE_VERDICTS, OperationClosureIntegrityError,
            "the state verdict is one of the declared vocabulary",
            f"record verdict {result.verdict!r} is not in {STATE_VERDICTS}",
            verdict=result.verdict, declared=STATE_VERDICTS)
    expected = (STATE_EXACT if result.local_recovery and result.quotient_effectivity
                else STATE_EFFECTIVITY_FAILS if result.local_recovery
                else STATE_RECOVERY_FAILS if result.quotient_effectivity
                else STATE_BOTH_FAIL)
    require(result.verdict == expected, OperationClosureIntegrityError,
            "Corollary 4.2's four-way verdict is exactly the pair of its two conjuncts -- the "
            "summary may not drift from (3.7) and (3.8)",
            f"record says {result.verdict} for recovery={result.local_recovery}, "
            f"effectivity={result.quotient_effectivity}", verdict=result.verdict,
            recomputed=expected)
    glob_pairs = _pairs_of(result.global_classes)
    zigzag: List[Tuple[Any, Any]] = []
    for name, region in pkt.cover.items():
        members = tuple(x for x in pkt.carrier if x in region)
        pairs = [(a, b) for a in members for b in members if (a, b) in glob_pairs]
        for blk in _equivalence_closure(members, pairs):
            ordered = sorted(blk, key=repr)
            for a in ordered[1:]:
                zigzag.append((ordered[0], a))
    regenerated = _equivalence_closure(pkt.carrier, zigzag)
    require(_pairs_of(regenerated) == _pairs_of(result.regenerated_classes),
            OperationClosureIntegrityError,
            "the recorded (3.8) zigzag closure is the one rebuilt here from the chart "
            "restrictions D_i -- [16] is explicit that E_i may replace D_i only AFTER local "
            "recovery, so the zigzag is always built from the restrictions",
            f"{len(result.regenerated_classes)} recorded classes against {len(regenerated)} "
            "rebuilt", recorded=len(result.regenerated_classes), rebuilt=len(regenerated))
    require(_pairs_of(regenerated) <= glob_pairs, OperationClosureIntegrityError,
            "the (3.8) zigzag closure is contained in E_glob -- every generating pair is a pair of "
            "a RESTRICTION of E_glob, so the containment is structural and its failure is the "
            "instrument reading wrong",
            "the regenerated relation exceeds the global kernel")
    require(result.quotient_effectivity == (_pairs_of(regenerated) == glob_pairs),
            OperationClosureIntegrityError,
            "the record's (3.8) field is the recomputed zigzag test",
            f"record says {result.quotient_effectivity}")
    require((result.n_global, result.n_regenerated)
            == (len(result.global_classes), len(regenerated)),
            OperationClosureIntegrityError,
            "the recorded class counts are the recomputed ones -- [18] SS10.6's whole content is "
            "a count (three states locally, two globally)",
            f"recorded {(result.n_global, result.n_regenerated)}")
    if result.local_recovery:
        require(result.recovery_witness is None, OperationClosureIntegrityError,
                "a HOLDING conjunct carries no witness (a witness is the shape of a FAILURE)",
                "local recovery holds yet a witness is recorded")
    else:
        require(result.recovery_witness is not None, OperationClosureIntegrityError,
                "a FAILING (3.7) names the chart and the pair its two kernels disagree on",
                "local recovery fails with no witness")
    if result.quotient_effectivity:
        require(result.effectivity_witness is None, OperationClosureIntegrityError,
                "a HOLDING conjunct carries no witness",
                "quotient effectivity holds yet a witness is recorded")
    else:
        pair = result.effectivity_witness
        require(pair is not None and ((pair in glob_pairs)
                                      != (pair in _pairs_of(regenerated))),
                OperationClosureIntegrityError,
                "a FAILING (3.8) names a REAL pair -- one the global kernel relates and the "
                "chart-local zigzag does not, or the reverse",
                f"the recorded witness {result.effectivity_witness!r} is not such a pair")


# ---- the hypothesis roster as a TYPED CHECKLIST --------------------------------------------------

@dataclass(frozen=True)
class HypothesisRow:
    """ONE hypothesis of [16] §3, with its own status and its own reason.

    `decided_by` is not decoration: on this reduct several hypotheses are decided only in part, and
    the row is where that is said. A row may not carry `STATUS_HOLDS` together with a witness — a
    witness is the shape of a failure — and `verify_interchange` enforces it."""
    name: str
    status: str
    decided_by: str
    witness: Optional[Any] = None


def require_hypothesis_names(names: Sequence[str]) -> Tuple[str, ...]:
    """A by-name lookup into the DECLARED hypothesis roster, validated at entry (§7.86)."""
    chosen = tuple(names)
    if len(set(chosen)) != len(chosen):
        raise PacketRosterRefusal(
            f"the hypothesis roster {chosen} repeats a name", requested=chosen)
    undeclared = tuple(n for n in chosen if n not in HYPOTHESES)
    if undeclared:
        raise PacketRosterRefusal(
            f"hypothes(es) {undeclared} are not in [16] SS3's declared roster",
            requested=chosen, undeclared=undeclared, declared=HYPOTHESES)
    return chosen


@dataclass(frozen=True)
class InterchangeCertificate:
    """[16] Theorem 4.1's comparison, as a record whose SCOPE IS IMPOSSIBLE TO DROP.

    `verdict` is [16] §2.4's trichotomy over the cells listed in `cells_compared`. `roster` carries
    every hypothesis with its own status; `cells_not_compared` names the packet fields this reduct
    does not reach. A consumer reading EXACT without reading those two fields is reading a claim
    the record does not make — which is why they are fields and not prose."""
    verdict: str
    roster: Tuple[HypothesisRow, ...]
    cells_compared: Tuple[str, ...]
    cells_not_compared: Tuple[str, ...]
    module_left: Subspace          # OpCl(Desc M_•)
    module_right: Subspace         # Desc(OpCl M_•)
    raw_descent_exact: bool        # Desc of the raw restrictions returns the raw global cell
    algebra_left: Subspace
    algebra_right: Subspace
    state: Optional[StateInterchange]
    growth: Tuple[int, int]        # (dim before closure, dim after) -- [18] (2.16)
    nerve_depth: int

    def row(self, name: str) -> HypothesisRow:
        for entry in self.roster:
            if entry.name == name:
                return entry
        raise PacketRosterRefusal(
            f"hypothesis {name!r} is not in this certificate's roster",
            requested=name, declared=tuple(r.name for r in self.roster))

    @property
    def statuses(self) -> Dict[str, str]:
        return {r.name: r.status for r in self.roster}


def _h0_row(pkt: Packet, frame: OperationalFrame) -> HypothesisRow:
    """H0 — and the two forms of it are NOT the same condition, which is why this row checks the
    stronger one and says so.

      [16] (3.1), the §3 general form: U_{c,i} ∩ D_a ∩ G_a^{-1}(U_{d,j}) is an admitted chart,
        quantified over the declared CHARTS.
      [16] (6.5), the §6 finite-clopen form: U ∩ D_a ∩ G_a^{-1}(V) ∈ Λ_c quantified over ALL
        FRAME ELEMENTS U ∈ Λ_c, V ∈ Λ_d.

    (6.5) ⟹ (3.1) because the charts are frame elements, and the converse fails. [16] Theorem 6.1
    hypothesis 3 requires (6.5), so the finite-clopen doctrine this drawer instantiates demands the
    stronger form and that is what is tested. Because Λ is closed under union and G_a^{-1} carries
    unions to unions, quantifying V over the ATOMS of Λ is equivalent to quantifying it over all of
    Λ, and intersecting with any U ∈ Λ then stays inside Λ — so the atom sweep decides (6.5)
    exactly, with no enumeration of the 2^atoms elements.

    DECIDED HERE, NOT DELEGATED. [A-7]'s (1.6) is this same condition — `D_a ∈ B_c` and
    `g_a^{-1}(U) ∈ B_c ∀U ∈ B_d` — and `guard_atoms` ships its decision procedure with a straddling
    witness. Two independently authored MECHANICS notes state one condition; the value of a second
    implementation is that the agreement can be SEEN, so the gate ties this row to
    `guard_atoms.atom_automaton` rather than this module calling it (the standing-witness pattern,
    module docstring THE JOIN)."""
    for op in pkt.operations:
        for k, atom in enumerate(frame.atoms):
            preimage = frozenset(x for x, y in op.table.items() if y in atom)
            cell = op.domain & preimage
            if not frame.contains(cell):
                straddle = frame.straddled_atom(cell)
                return HypothesisRow(
                    name=HYP_0, status=STATUS_FAILS,
                    decided_by="[16] (6.5) tested on every (operation, target atom) pair against "
                               "the declared frame -- the atom sweep decides the frame-level form, "
                               "which Theorem 6.1 hypothesis 3 requires and which is strictly "
                               "stronger than (3.1)'s chart-level form",
                    witness=(op.name, k, straddle))
    return HypothesisRow(
        name=HYP_0, status=STATUS_HOLDS,
        decided_by=f"[16] (6.5) verified on all {len(pkt.operations) * len(frame.atoms)} "
                   f"(operation, target atom) pairs over a frame of {frame.size} elements with "
                   f"{len(frame.atoms)} atoms; the atlas is primitive-pullback-stable in the "
                   "frame-level sense Theorem 6.1 requires, hence also in (3.1)'s chart-level one")


def _h2_row(pkt: Packet, frame: OperationalFrame) -> HypothesisRow:
    """H2 ([16] (3.3)): D_a = ⋁_j G_a^*(U_j) in L^op_c. The target cover must pull back to the
    WHOLE exact domain — an operation whose domain exceeds the union of its chart preimages has a
    live point no chart authorizes."""
    for op in pkt.operations:
        joined: FrozenSet = frozenset()
        for u_j in pkt.cover.values():
            joined = joined | frozenset(x for x, y in op.table.items() if y in u_j)
        if joined != op.domain:
            missing = tuple(sorted(map(repr, op.domain - joined)))
            return HypothesisRow(
                name=HYP_2, status=STATUS_FAILS,
                decided_by="[16] (3.3) tested per operation against the declared cover",
                witness=(op.name, missing))
        if not frame.contains(joined):
            return HypothesisRow(
                name=HYP_2, status=STATUS_FAILS,
                decided_by="[16] (3.3): the join of the chart preimages is not a frame element",
                witness=(op.name, None))
    return HypothesisRow(
        name=HYP_2, status=STATUS_HOLDS,
        decided_by=f"[16] (3.3) verified for all {len(pkt.operations)} primitive(s): every exact "
                   "domain is the join of its target-chart preimages, inside the frame")


def _h5_row(pkt: Packet, left: Subspace, right: Subspace) -> HypothesisRow:
    """H5 ([16] (3.5)): the future-module closure is local — the boxed membership equalizer. This
    is the load-bearing cell of the whole comparison on the finite reduct, and it is decided by
    comparing the two routes as subspaces."""
    if left.basis == right.basis:
        return HypothesisRow(
            name=HYP_5, status=STATUS_HOLDS,
            decided_by=f"[16] (3.5) decided by exact rational linear algebra: both routes give a "
                       f"cell of dimension {left.dim}")
    return HypothesisRow(
        name=HYP_5, status=STATUS_FAILS,
        decided_by="[16] (3.5) decided by exact rational linear algebra",
        witness=(left.dim, right.dim))


def _h7_row(pkt: Packet, depth: int) -> HypothesisRow:
    """H7 — ALWAYS PARTIALLY NOT_CHECKED, and that is the point.

    The finite-path half is decided: the retained roster is prefix closed, every word's domain is
    [16] (1.11), and the partial-identity/empty-word distinction of [18] (2.20) is retained. But
    [16] H7 closes "Maximal traces additionally require productive infinite lifts and a no-ghost
    theorem. Finite-path interchange does not supply them", and [16] §8.10 plants one-state a- and
    b-loops supplying every finite alternating word and the local traces a^ω, b^ω without supplying
    (ab)^ω. No finite computation closes that gap, so the row says NOT_CHECKED rather than
    reporting a finite success as the hypothesis."""
    return HypothesisRow(
        name=HYP_7, status=STATUS_NOT_CHECKED,
        decided_by=f"the finite-path half is decided to depth {depth} (prefix closure, exact word "
                   "domains [16] (1.11), all-vertices retention, and the partial-identity vs "
                   "empty-word distinction [18] (2.20)); the MAXIMAL-TRACE half is not decidable "
                   "by any finite computation -- [16] H7's own closing sentence and its SS8.10 "
                   "control",
        witness=("maximal_traces", depth))


def _h8_row(pkt: Packet, depth: int) -> HypothesisRow:
    """H8 — decided to the declared nerve depth, NOT_CHECKED above it. [16] H8 closes "Pairwise
    invertibility without triple/higher coherence is insufficient" and its §8.8 plants three
    two-point charts whose every pairwise map is an isomorphism and whose triple cocycle fails, so
    a row claiming H8 from pairwise data alone would be claiming exactly the refuted thing."""
    return HypothesisRow(
        name=HYP_8, status=STATUS_NOT_CHECKED,
        decided_by=f"primitive Beck-Chevalley squares and the Cech cocycle are decided to nerve "
                   f"depth {depth} (pairwise and triple); coherence above that depth is not "
                   "decided -- [16] H8's own closing sentence and its SS8.8 control",
        witness=("higher_coherence", depth))


def interchange(pkt: Packet, *, nerve_depth: int = 3,
                global_kernel: Optional[Sequence[FrozenSet]] = None,
                chart_kernels: Optional[Mapping[str, Sequence[FrozenSet]]] = None
                ) -> InterchangeCertificate:
    """[16] Theorem 4.1's comparison on the declared finite packet, with [16] §2.4's trichotomy and
    the H-1/H0-H8 roster returned as data.

    The two routes ([16] (2.2)):
      LEFT   OpCl_K(Desc P_•) — descend the literal chart restrictions of the raw cells, then close
             globally;
      RIGHT  Desc(OpCl_• P_•) — close each chart's restricted cell locally, then descend.

    THE VERDICT RULE, from [16] §2.4 verbatim: a FORMATION failure (H-1, H0, H1, H2 — [16] §3 calls
    H0 and H2's typing portion "formation data") gives UNDEFINED, because without it "the two sides
    of (2.5) use different index categories. The comparison is UNDEFINED, not false". A comparison
    that is typed but noninvertible gives DEFECT. Only a typed, fieldwise-invertible comparison
    over the compared cells gives EXACT."""
    require_packet(pkt)
    if not pkt.operations:
        raise EmptyPacketRefusal(
            "the primitive roster is empty -- H0 and H2 are UNIVERSALLY QUANTIFIED over the "
            "primitives ([16] (3.1)/(3.3)), so 'the atlas is primitive-pullback-stable' reported "
            "over no primitive at all is a vacuous positive verdict, and OpCl over no operation "
            "adjoins nothing (SS7.80). `state_interchange` answers the kernel question without a "
            "grammar and is the right entry when there is none",
            carrier_size=pkt.width, n_charts=len(pkt.cover))
    if nerve_depth > MAX_NERVE_DEPTH:
        raise EnumerationBudgetRefusal(
            f"a nerve depth of {nerve_depth} exceeds the declared budget {MAX_NERVE_DEPTH}",
            depth=nerve_depth, budget=MAX_NERVE_DEPTH)
    if nerve_depth < 3:
        raise EnumerationBudgetRefusal(
            f"a nerve depth of {nerve_depth} is below 3 -- [16] SS8.8 plants a cover whose every "
            "PAIRWISE cell is invertible and whose TRIPLE cocycle fails, so pairwise data alone "
            "cannot decide H8 even provisionally", depth=nerve_depth, minimum=3)
    frame = operational_frame(pkt)
    raw = span(list(pkt.module_generators.values()), pkt.width)

    rows: List[HypothesisRow] = []
    rows.append(HypothesisRow(
        name=HYP_MINUS_1, status=STATUS_HOLDS,
        decided_by=f"the finite formation items: a glued carrier of {pkt.width} point(s) with its "
                   f"typed outcome strata, {len(pkt.operations)} totalized primitive action(s) "
                   "with explicitly enumerated exact domains, and the retained finite history "
                   "roster; [16] H-1 notes that D0-D5 are one sufficient certificate for a FINITE "
                   "reachable carrier, which the reduct declares"))
    rows.append(_h0_row(pkt, frame))
    union: FrozenSet = frozenset()
    for chart in pkt.cover.values():
        union = union | chart
    rows.append(HypothesisRow(
        name=HYP_1, status=STATUS_HOLDS if union == frozenset(pkt.carrier) else STATUS_FAILS,
        decided_by=f"the {len(pkt.cover)} charts jointly cover K; on a finite discrete carrier "
                   "overlaps are literal intersections, so the pullback and Cech cocycle "
                   "conditions of [16] H1 are automatic (they are NOT automatic on the completed "
                   "supports [16] SS1.1 declares, which the reduct excludes)",
        witness=None if union == frozenset(pkt.carrier)
        else tuple(sorted(map(repr, frozenset(pkt.carrier) - union)))))
    rows.append(_h2_row(pkt, frame))

    ambient = span([tuple(Fraction(1) if i == j else Fraction(0) for i in range(pkt.width))
                    for j in range(pkt.width)], pkt.width)
    ambient_local = {n: restrict_subspace(pkt, ambient, u) for n, u in pkt.cover.items()}
    ambient_descended = descend(pkt, ambient_local)
    frame_local_sizes = {n: len({e & u for e in frame.elements}) for n, u in pkt.cover.items()}
    rows.append(HypothesisRow(
        name=HYP_3, status=STATUS_HOLDS if ambient_descended.basis == ambient.basis
        else STATUS_FAILS,
        decided_by=f"the ambient value cell k^K satisfies its Cech equalizer ([18] (7.8)) and the "
                   f"frame restricts to admitted local frames of sizes "
                   f"{tuple(sorted(frame_local_sizes.values()))} ([18] (7.8a)/(7.9))"))

    raw_local = {n: restrict_subspace(pkt, raw, u) for n, u in pkt.cover.items()}
    raw_descended = descend(pkt, raw_local)
    raw_exact = raw_descended.basis == raw.basis
    left = operation_closure(pkt, raw_descended.basis, frame=frame)
    right_local = {n: operation_closure(pkt, raw_local[n].basis, region=u, frame=frame)
                   for n, u in pkt.cover.items()}
    right = descend(pkt, right_local)

    alg_left = generated_algebra(pkt, left)
    alg_right = generated_algebra(pkt, right)
    rows.append(HypothesisRow(
        name=HYP_4, status=STATUS_HOLDS if alg_left.basis == alg_right.basis else STATUS_FAILS,
        decided_by="[16] (3.4) on the behavioral future algebra alg_k of each route ([18] (2.17)) "
                   "-- kept apart from the ambient formula algebra, which [18] SS2.3 requires",
        witness=None if alg_left.basis == alg_right.basis else (alg_left.dim, alg_right.dim)))
    rows.append(_h5_row(pkt, left, right))

    state: Optional[StateInterchange] = None
    if global_kernel is not None:
        state = state_interchange(pkt, global_kernel, chart_kernels)
        rows.append(HypothesisRow(
            name=HYP_6, status=STATUS_HOLDS if state.verdict == STATE_EXACT else STATUS_FAILS,
            decided_by="[16] (3.7) local recovery and (3.8) quotient effectivity, computed as two "
                       "independent conjuncts (Corollary 4.2)",
            witness=None if state.verdict == STATE_EXACT else state.verdict))
    else:
        rows.append(HypothesisRow(
            name=HYP_6, status=STATUS_NOT_CHECKED,
            decided_by="no global mixed future kernel E_glob was supplied; [16] H6 is a statement "
                       "ABOUT a supplied kernel and its chart restrictions, and inventing one "
                       "would decide a hypothesis the caller never declared",
            witness=("global_kernel", None)))
    rows.append(_h7_row(pkt, MAX_WORD_LENGTH))
    rows.append(_h8_row(pkt, nerve_depth))

    statuses = {r.name: r.status for r in rows}
    formation_failed = [n for n in HYPOTHESES
                        if n in FORMATION_HYPOTHESES and statuses[n] == STATUS_FAILS]
    other_failed = [n for n in HYPOTHESES
                    if n not in FORMATION_HYPOTHESES and statuses[n] == STATUS_FAILS]
    if formation_failed:
        verdict = COMPARISON_UNDEFINED
    elif other_failed or left.basis != right.basis:
        verdict = COMPARISON_DEFECT
    else:
        verdict = COMPARISON_EXACT

    compared = [CELL_SUPPORT, CELL_FRAME, CELL_ALGEBRA, CELL_MODULE]
    if state is not None:
        compared.append(CELL_STATE)
    not_compared = tuple(c for c in CELLS if c not in compared)
    result = InterchangeCertificate(
        verdict=verdict, roster=tuple(rows), cells_compared=tuple(compared),
        cells_not_compared=not_compared, module_left=left, module_right=right,
        raw_descent_exact=raw_exact, algebra_left=alg_left, algebra_right=alg_right,
        state=state, growth=(raw.dim, left.dim), nerve_depth=nerve_depth)
    verify_interchange(pkt, result)
    return result


def verify_interchange(pkt: Packet, result: InterchangeCertificate) -> None:
    """Theorem 4.1's certificate, RE-CHECKED from the returned record alone (§7.75/§7.82):

      (a) THE ROSTER IS COMPLETE AND WELL-TYPED: exactly [16] §3's ten hypotheses, once each, each
          with a status from the declared vocabulary and a nonempty reason, and no HOLDS carrying a
          witness (a witness is the shape of a failure);
      (b) THE PATH AND COHERENCE ROWS ARE NOT_CHECKED — not as a default but as an INVARIANT of
          this reduct. [16] H7 and H8 close by saying finite data does not supply them, so a run
          that reported them HOLDS would be reporting the two things both notes single out as
          unsupplied;
      (c) the trichotomy is exactly the rule [16] §2.4 states over the roster: a FORMATION failure
          gives UNDEFINED, any other failure or a noninvertible module cell gives DEFECT, and only
          a typed fieldwise-invertible comparison gives EXACT;
      (d) EXACT is consistent with the cells it claims — the module and algebra routes agree as
          subspaces — and `cells_compared`/`cells_not_compared` partition the declared cell roster,
          so the scope cannot silently widen;
      (e) the state row agrees with the state record when one is present."""
    require_packet(pkt)
    names = tuple(r.name for r in result.roster)
    require(names == HYPOTHESES, OperationClosureIntegrityError,
            "the certificate carries exactly [16] SS3's ten hypotheses, once each and in the "
            "declared order",
            f"roster {names} against declared {HYPOTHESES}", roster=names, declared=HYPOTHESES)
    for entry in result.roster:
        require(entry.status in STATUSES, OperationClosureIntegrityError,
                "every hypothesis status is from the declared vocabulary",
                f"{entry.name} carries status {entry.status!r}", hypothesis=entry.name,
                declared=STATUSES)
        require(bool(entry.decided_by), OperationClosureIntegrityError,
                "every hypothesis row says HOW it was decided -- a status without a reason is the "
                "bare boolean the typed checklist exists to replace (SS7.74)",
                f"{entry.name} carries an empty reason", hypothesis=entry.name)
        require(entry.status != STATUS_HOLDS or entry.witness is None,
                OperationClosureIntegrityError,
                "a HOLDING hypothesis carries no witness (a witness is the shape of a FAILURE)",
                f"{entry.name} HOLDS yet records a witness", hypothesis=entry.name)
        require(entry.status != STATUS_FAILS or entry.witness is not None,
                OperationClosureIntegrityError,
                "a FAILING hypothesis names the object that broke it",
                f"{entry.name} FAILS with no witness", hypothesis=entry.name)
    statuses = result.statuses
    require(statuses[HYP_7] == STATUS_NOT_CHECKED and statuses[HYP_8] == STATUS_NOT_CHECKED,
            OperationClosureIntegrityError,
            "H7's maximal-trace half and H8's higher-coherence half are NOT_CHECKED on this "
            "reduct -- both notes close those hypotheses by saying finite data does not supply "
            "them ([16] H7's last line and SS8.10; [16] H8's last line and SS8.8), so reporting "
            "either as HOLDS would report the refuted thing",
            f"H7={statuses[HYP_7]}, H8={statuses[HYP_8]}")
    require(result.verdict in COMPARISONS, OperationClosureIntegrityError,
            "the comparison verdict is one of [16] SS2.4's declared trichotomy",
            f"record verdict {result.verdict!r} is not in {COMPARISONS}",
            verdict=result.verdict, declared=COMPARISONS)
    formation_failed = tuple(n for n in HYPOTHESES
                             if n in FORMATION_HYPOTHESES and statuses[n] == STATUS_FAILS)
    other_failed = tuple(n for n in HYPOTHESES
                         if n not in FORMATION_HYPOTHESES and statuses[n] == STATUS_FAILS)
    invertible = result.module_left.basis == result.module_right.basis
    expected = (COMPARISON_UNDEFINED if formation_failed
                else COMPARISON_DEFECT if (other_failed or not invertible)
                else COMPARISON_EXACT)
    require(result.verdict == expected, OperationClosureIntegrityError,
            "the trichotomy is [16] SS2.4's rule over the roster: a FORMATION failure (H-1/H0/H1/"
            "H2) leaves the comparison UNTYPED hence UNDEFINED -- 'UNDEFINED, not false' -- any "
            "other failure or a noninvertible cell is DEFECT, and only a typed invertible "
            "comparison is EXACT",
            f"record says {result.verdict}, the roster gives {expected} "
            f"(formation failures {formation_failed}, other {other_failed}, "
            f"module invertible {invertible})",
            verdict=result.verdict, recomputed=expected, formation=formation_failed)
    if result.verdict == COMPARISON_EXACT:
        require(invertible and result.algebra_left.basis == result.algebra_right.basis,
                OperationClosureIntegrityError,
                "EXACT means the compared cells' two routes AGREE as subspaces",
                f"module dims {result.module_left.dim}/{result.module_right.dim}, algebra dims "
                f"{result.algebra_left.dim}/{result.algebra_right.dim}")
    require(set(result.cells_compared) | set(result.cells_not_compared) == set(CELLS)
            and not (set(result.cells_compared) & set(result.cells_not_compared)),
            OperationClosureIntegrityError,
            "the compared and not-compared cells PARTITION the declared cell roster, so a "
            "consumer reading the verdict can always see its exact scope",
            f"compared {result.cells_compared}, not compared {result.cells_not_compared}",
            declared=CELLS)
    require(CELL_PATH in result.cells_not_compared, OperationClosureIntegrityError,
            "the PATH cell is never among the compared cells on this reduct -- [16] SS8.9 plants a "
            "packet whose support, algebra, module and state cells all commute while the path "
            "cell is UNDEFINED, so a state-level verdict may never be read as a path-level one "
            "([16] SS9's nonclaim)",
            f"the record claims the path cell was compared")
    if result.state is not None:
        verify_state_interchange(pkt, result.state)
        require((result.statuses[HYP_6] == STATUS_HOLDS)
                == (result.state.verdict == STATE_EXACT),
                OperationClosureIntegrityError,
                "the H6 row agrees with Corollary 4.2's own verdict",
                f"H6={result.statuses[HYP_6]}, state={result.state.verdict}")
    else:
        require(result.statuses[HYP_6] == STATUS_NOT_CHECKED, OperationClosureIntegrityError,
                "with no supplied kernel, H6 is NOT_CHECKED rather than decided",
                f"H6={result.statuses[HYP_6]} without a state record")
    require(result.growth[0] <= result.growth[1], OperationClosureIntegrityError,
            "a closure never shrinks the cell it closes ([18] (2.16) is strict GROWTH)",
            f"raw dim {result.growth[0]} against closed dim {result.growth[1]}",
            raw_dim=result.growth[0], closed_dim=result.growth[1])
