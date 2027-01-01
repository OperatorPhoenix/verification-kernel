"""atlas/finite_separation.py — Noetherian finite separation on a declared finite Q-point set

(the s66 tier-1 translation of the MECHANICS development
`developments/NOETHERIAN_FINITE_SEPARATION_AND_DEFINABLE_CORE.md`, working-tree digest
17fad3941c2476e4, reviewed 2026-07-22; charter DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §3
item 10 / §8 row 57. The note is WORKING_DRAFT authority and its own front matter says
"Implementation: none; mathematics only" and "Adoption: none; no stable `MCH-` identifier is
assigned" — so NOTHING here carries adoption authority, and the drawer's job is to make the
note's finite content exactly executable, not to promote it.)

WHAT THIS DRAWER IS. A SECOND, INDEPENDENT ROUTE into the realized-image genre that
`atlas/realized_image.py` opened. That drawer follows the cyclic future MODULE into its
operation-stable ALGEBRA and asks whether the realized image Y* exhausts the variety V(I_φ) of
its relation ideal — a question it answers STRICT / EQUAL / UNKNOWN_IN_SCOPE, with EQUAL bought
only by a verified polynomial section. This drawer asks the note's question instead: given a
DECLARED FINITE roster of observations on a DECLARED FINITE Q-point set, WHICH FINITE SUBFAMILY
already has the complete realized point fibers — and that question is DECIDED, always, by
Proposition 1.1's exact finite-cover criterion, with no section, no candidate grid, and no
Groebner basis. See THE CORRESPONDENCE AND ITS EXACT LIMIT below: the two drawers agree exactly
at the FIBER-PARTITION grain, and the promotion this route buys is a decided verdict about
SEPARATOR COMPLETENESS and realized-image AGREEMENT, never about Y* versus V(I).

THE DECLARED REDUCT (§7.69's instantiation-clause discipline — the note quantifies over an
ARBITRARY, possibly infinite family F of polynomial observations and over the full real point
set X of a finite-type real algebra; the executable works on a finite declared roster over Q,
and NO statement in the note licenses that restriction, so the clause is declared here and owed
upstream):

  "Theorem 2.1, Proposition 1.1, and the §4 canonical realized image survive restriction of
   B_0 to Q[x_1,...,x_n], of the selected point set X to a DECLARED FINITE set of Q-points, and
   of the observation family F to a DECLARED FINITE roster of Q-polynomial observations. On that
   reduct every displayed identity is an exact rational identity: (1.6)'s finite-cover criterion,
   (2.6)/(2.7)'s kernel equalities, and (4.1)/(4.2)'s realized images phi(X) and psi(X) are exact
   finite computations in Fraction arithmetic, and the finite separating subfamily (2.4) is
   obtained CONSTRUCTIVELY, by covering E \\ beta, rather than existentially by Noetherianity."

  THE CLAUSE IS THE Q-RESTRICTION, and the honest consequence is stated here rather than left to
  be discovered: on a FINITE declared roster the EXISTENCE half of Theorem 2.1 is trivial (take
  F_0 = F), because Noetherianity is doing no work that finiteness has not already done. What the
  reduct keeps is everything the note's finite content actually pays for — Prop 1.1's exact
  criterion (1.6), the constructive separator and its cover certificate, Thm 2.1's (2.6)/(2.7)
  kernel identity as a CHECKED invariant rather than an assumption, the §4 realized image and its
  §4 necessity-of-the-extra-coordinate, §6's four-case extension calculus, and Cor 2.2's
  non-implication. What the reduct DOES NOT keep is the infinitary content: the note's own §7.2
  clamp control, §7.3 threshold control, and §7.4 halving-guard control are all statements about
  INFINITE admitted families or PARTIAL semialgebraic operations, and no finite polynomial roster
  can express them (see NONCLAIMS).

THE LAWS IMPLEMENTED (each cites the note's own numbering):

  Prop 1.1 (1.6)  a finite subfamily F_0 has the complete kernel beta_{E,F_0} = beta_{E,F} if and
                  only if its distinguishing loci U_f (1.4) cover E \\ beta_{E,F}. Both sides are
                  computed, INDEPENDENTLY, and their agreement is an integrity invariant — the
                  proposition is an iff, so a disagreement is the instrument reading wrong.
  Thm 2.1  (2.4)  the finite separator f_1,...,f_r, produced by a deterministic cover of
           (2.6)   E \\ beta rather than by the Noetherian existence argument; (2.6)/(2.7)'s
           (2.7)   "the same finite family works relative to every ambient relation E" is
                  RE-CHECKED by recomputing the fiber partition from F_0 alone and requiring it
                  to equal the full-family partition.
  Cor 2.2  (2.8)  finite generation of J_F is automatic here and does NOT imply finite generation
                  of the observation algebra A_F = Q[F]. `algebra_growth_witness` realizes the
                  note's own §7.1 control exactly, and `require_no_converse` REFUSES the wrong
                  inference by type — the permanent RED (see THE PERMANENT RED below).
  §3 (3.3)        the relative axis core: E = ker e for a declared finite polynomial code e, so
                  every contextual coordinate belongs to the polynomial family and beta_{E,F} is
                  a kernel, not a hypothesis hidden in the ambient relation.
  §4 (4.1)/(4.2)  the canonical realized image phi(X) = Y and, with a relative code present,
                  psi = (e, f_1,...,f_r) with Y_E = psi(X) and ker psi = beta_{E,F}. The note's
                  "This extra coordinate is necessary" is a MEASURED field (`kernel_is_beta`),
                  planted in the gate on an instance where dropping e breaks the kernel.
  §5 (5.3)        the implication ladder finite future module => finitely generated observation
                  algebra => finite state separation, "with neither converse asserted", carried
                  as typed constants with the converses ACTIVELY refused.
  §6 (6.1)        the grammar-extension calculus through the diagonal: exactly one of
                  algebraically redundant / scheme-diagonal redundant but algebra-growing /
                  realized-point redundant but scheme-refining / state-refining applies to a
                  newly admitted observation. Case 3 IS the adversary the note names for itself
                  (see below).
  §9 (9.2)        Noetherianity's ascending-chain stabilization is NOT implemented and NOT
                  claimed; the note's §9 is explicit that effectivity "is an additional
                  effectivity theorem with potentially severe complexity, not part of bare
                  existence". Ideal membership here is degree-bounded and TYPED as such.

THE ADVERSARY THE NOTE NAMES FOR ITSELF (planted verbatim, §2 closing paragraph): "The ideal
equality (2.5) is stronger than equality of fibers on the selected real point set. Realized
fibers can stabilize earlier, because a new difference may vanish on every realized old fiber
without belonging to the old scheme-level ideal." That is §6's Case 3, and the natural wrong
inference it refutes is "the realized fibers did not move, therefore the diagonal ideal did not
move". `classify_new_observation` reports POINT_REDUNDANT for exactly this configuration, and it
is an INTEGRITY invariant of this drawer that a state-refining observation can never be reported
diagonal-redundant (delta h in J_F forces delta h to vanish on K, so the converse configuration
is the instrument reading wrong).

THE PERMANENT RED (Cor 2.2). "Subalgebras of finitely generated algebras need not be finitely
generated. The state-separating object is J_F; the formula/algebra cell remains independent."
`algebra_growth_witness` builds the note's §7.1 control on a declared finite Q-sample of {u > 0}:
the depth-zero map phi = (u, uv) is injective, so a separator of size TWO is complete and the
fiber partition never moves, while A = Q[u, uv, uv^2, uv^4, uv^8, ...] needs strictly more
generators at every stage. Both of the note's routes are executed: each new tower member is
DECIDED not to lie in the algebra generated by its predecessors (a graded certificate, not a
degree-bounded guess), and the note's own square-zero argument is reproduced exactly by reducing
modulo (u^2), where the tower classes are linearly independent with pairwise-zero products. A
checker that concluded "a finite separator exists, therefore the observation algebra is finitely
generated" is refuted by that witness, and `require_no_converse` raises `ConverseRefusal` on the
claim by name.

THE CORRESPONDENCE AND ITS EXACT LIMIT (read before tying this drawer to `realized_image.py`).
EXACT: on one declared finite Q-point set, this drawer's `fiber_partition` over a family F equals
`realized_image.future_algebra(...).blocks` over the same features on the same points, and the
cardinality of `realized_point_image(...).values` equals that of `realized_sample`. Those are the
same object computed two ways and the gate ties them. NOT EXACT, and deliberately not forced: the
`strict` trichotomy STRICT / EQUAL / UNKNOWN_IN_SCOPE is a statement about Y* versus V(I_phi) —
the algebraic ENVELOPE of a chosen presentation, over an ambient variety — and no amount of
finite point separation decides it. What this route decides without a section is a DIFFERENT
proposition: that a named finite subfamily is complete (Prop 1.1), hence that two presentations
have canonically identified realized images on the declared point set (§4's "Any two finite
semialgebraic separators with the complete kernel have canonically semialgebraically isomorphic
realized images"). `realized_image.polynomially_equivalent` reaches that conclusion only from
coordinate maps the CALLER supplies; this route reaches it from the points alone. Read the
promotion as "a decided completeness/agreement verdict without a supplied section or map", never
as "UNKNOWN_IN_SCOPE promoted to EQUAL".

HOMONYM CARE (intake §4; the ledger run against this note before build). `support` occurs ZERO
times in the note, so the intra-repo three-sense `support` homonym (formed matrix cells B-80/84/89
vs compact resolver supports B-46 vs Green-ring transport support B-70/87) does NOT arise here and
no name in this module carries the word. `section` occurs exactly once (§5's "in this section"),
as ordinary English prose and never as a mathematical object — so the intake's SIXTH ledger entry
(their homotopy sections versus `realized_image(..., section=...)`) does NOT collide either, and
this module deliberately introduces no `section` of any kind; the §4 map is `psi` and is named
`realized_point_image(..., include_code=True)`. `realized image` is the ONE term where the note
and the shipped drawer genuinely coincide: §4's canonical realized image IS ev(X) of a polynomial
feature map, exactly `realized_image.py`'s sense — this is the note that earns the name, unlike
[A-42]'s 2-terminal cartesian section. `crystallization` in §3.1 ("finite-depth point
crystallization") is the Nerode point-quotient sense, i.e. `crystallize.py`'s fixed point, NOT
[A-6]'s axis quotient and NOT the tower stabilization. `saturation` in §1/§4/§8 is DOMAIN/CHART
saturation (a subset is a union of classes) and is NOT our fair-saturation sense. The public names
here are qualified for that reason: `realized_point_image`, `separating_subfamily`,
`fiber_partition`, `pair_space`.

DISPOSITION DISCIPLINE (§7.72's ladder, kept separate by construction):
  SEMANTIC   — `SEPARATING` / `NOT_SEPARATING`, and §6's four extension cases. Values in this
               drawer's own codomain, in frozen dataclasses. Never exceptions.
  EPISTEMIC  — `UNDECIDED_AT_DEGREE`: an ideal- or algebra-membership search exhausted the
               DECLARED degree bound without a representation, and no graded completeness
               certificate applies. Also a value, never promoted to NOT_MEMBER, and §6's case is
               then `UNDECIDED_AT_DEGREE` rather than one of the note's four.
  META-LEVEL — malformed presentations, floats, and claimed converses are declined through the
               exception channel as typed `AtlasRefusal` leaves with registered
               `FINITE_SEPARATION_*` codes.
  INTEGRITY  — Prop 1.1's two routes disagreeing, a separator whose recomputed fibers differ from
               the full family's, a cover certificate that does not cover, a membership witness
               that does not reproduce its target, or the state-refining/diagonal-redundant
               contradiction, raise `FiniteSeparationIntegrityError` (a RuntimeError, deliberately
               outside the ValueError tree).

Every guard is an EXPLICIT raise; nothing rides `assert`, so the taxonomy is identical under
`python -O` (§4 ruling 5). Every load-bearing guard is a PARAMETERIZED FUNCTION of its inputs
(§7.82) so a gate can feed it poison without monkeypatching. Every roster lookup is by name and
DECLARES its required subset (§7.86). Exact arithmetic only — int, Fraction, tuple, frozenset; a
float anywhere is a typed refusal (§7.80's sibling discipline at the carrier grain, and the same
Q-carrier float rejector `realized_image.py` already practices).

NONCLAIMS (the note's §11, restated as executable scope, plus this reduct's own):
  - No claim that a returned separator is canonical, minimal, or efficiently discoverable
    (§11 first bullet). `SeparatorReport.minimality_claimed` is ALWAYS False;
    `minimum_separating_size` is a separate, explicitly-guarded exhaustive search and is the only
    place a minimum is ever computed.
  - No claim that finite separation implies finite quotient cardinality, finite generation of the
    observation algebra, or a finite-dimensional future module (§11; Cor 2.2; (5.3)).
  - No claim that a finite separator gives polynomial, regular, linear, or CONTINUOUS descended
    mechanics (§11; §4's closing paragraph; §10.3's kernel-equality-is-weaker-than-topological-
    equality control). This drawer computes kernels and images, never topologies.
  - No semialgebraic content whatsoever. The note's title object is a SEMIALGEBRAIC realized
    image and Tarski--Seidenberg is what makes §4's Y_E semialgebraic; at this reduct X is a
    finite point set, so Y_E is a finite point set and nothing here exercises or verifies the
    semialgebraic descent. The word appears in the note's theorem and NOT in this drawer's
    verdicts on purpose.
  - No infinitary content. §7.2's clamps, §7.3's thresholds, and §7.4's halving guard all require
    an INFINITE admitted family or a PARTIAL semialgebraic operation; a finite polynomial roster
    cannot express them, and this drawer must not be read as bearing on the note's status tiers 3
    and 4 (§10.4). §1.2's tagged totalization is likewise unexercised: polynomials are total, so
    the bottom tag never appears.
  - No effectivity claim (§9). The ascending chain J_0 subset J_1 subset ... is not computed, no
    depth bound is produced, and ideal membership is degree-bounded with the bound in the report.
  - No adoption, certificate, empirical, or sibling-repository claim (the note's §11 last bullet).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- the SEMANTIC and EPISTEMIC rungs: values in this drawer's codomain, never exceptions ------

SEPARATING = "SEPARATING"              # Prop 1.1 (1.6) holds: F_0 has the complete kernel
NOT_SEPARATING = "NOT_SEPARATING"      # (1.6) fails, with the uncovered pairs as the witness
SEPARATION_VERDICTS: Tuple[str, ...] = (SEPARATING, NOT_SEPARATING)

MEMBER = "MEMBER"                      # a representation was found -- a WITNESS, so always decided
NOT_MEMBER = "NOT_MEMBER"              # decided, and only ever returned under a graded certificate
UNDECIDED_AT_DEGREE = "UNDECIDED_AT_DEGREE"    # the epistemic rung; never promoted to NOT_MEMBER
MEMBERSHIP_VERDICTS: Tuple[str, ...] = (MEMBER, NOT_MEMBER, UNDECIDED_AT_DEGREE)

# §6's four successive cases for one newly admitted observation h.
CASE_ALGEBRAICALLY_REDUNDANT = "ALGEBRAICALLY_REDUNDANT"   # (6.1) case 1: h in A
CASE_DIAGONAL_REDUNDANT = "DIAGONAL_REDUNDANT"             # case 2: h not in A, delta h in J
CASE_POINT_REDUNDANT = "POINT_REDUNDANT"                   # case 3: delta h not in J, vanishes on K
CASE_STATE_REFINING = "STATE_REFINING"                     # case 4: some (x,y) in K with h(x)!=h(y)
EXTENSION_CASES: Tuple[str, ...] = (
    CASE_ALGEBRAICALLY_REDUNDANT, CASE_DIAGONAL_REDUNDANT,
    CASE_POINT_REDUNDANT, CASE_STATE_REFINING)
# The point-level half is decided by exact evaluation on the declared finite point set and is
# therefore ALWAYS one of these two, whatever the degree bound does to the algebra half.
POINT_CASES: Tuple[str, ...] = (CASE_POINT_REDUNDANT, CASE_STATE_REFINING)

# §5 (5.3), "with neither converse asserted": the ladder as typed constants, and the two converses
# by name so that a caller cannot claim one without naming it.
FINITE_MODULE = "FINITE_FUTURE_MODULE"
FINITE_GENERATION = "FINITELY_GENERATED_ALGEBRA"
FINITE_SEPARATION = "FINITE_STATE_SEPARATION"
IMPLICATION_LADDER: Tuple[Tuple[str, str], ...] = (
    (FINITE_MODULE, FINITE_GENERATION),        # (5.3) first implication
    (FINITE_GENERATION, FINITE_SEPARATION),    # (5.3) second implication
)
SOUND_IMPLICATIONS: Tuple[str, ...] = tuple(f"{a}=>{b}" for a, b in IMPLICATION_LADDER)
REFUTED_CONVERSES: Tuple[str, ...] = tuple(f"{b}=>{a}" for a, b in IMPLICATION_LADDER)
DECLARED_CLAIMS: Tuple[str, ...] = SOUND_IMPLICATIONS + REFUTED_CONVERSES


# ---- the META-LEVEL rung: malformed presentations and unsound claims, declined ------------------

class EmptySeparationRefusal(EmptyPresentationRefusal):
    """Nothing was presented: no carrier points, no declared observations, no coordinate
    variables, or an empty name roster. Not a small instance of the problem -- the ABSENCE of
    one. Every verdict this drawer reports is universally quantified over points, over pairs, or
    over the members of a family, so on an empty presentation each comes back positive for the
    reason that a statement about no objects is true (SS7.80). 'The empty family separates
    everything' is exactly the sentence this leaf exists to prevent being printed."""
    code = "FINITE_SEPARATION_EMPTY_PRESENTATION"


class CoefficientRefusal(AtlasRefusal):
    """A float, a bool, or any other inexact value was offered as a polynomial coefficient, a
    carrier coordinate, or an exponent. The note's Theorem 2.1 is an EXACT algebraic statement
    about a diagonal difference ideal, and the reduct that makes it executable is the
    Q-restriction: every coefficient and every point coordinate is int or Fraction, every
    exponent is a natural number, and no comparison anywhere in this module is approximate. A
    float does not enter and get rounded; it is refused (the Q-carrier float rejector
    `realized_image.py` already practices, at this drawer's own grain)."""
    code = "FINITE_SEPARATION_COEFFICIENT"


class CarrierRefusal(AtlasRefusal):
    """The declared point set is malformed: a repeated point, a point whose arity disagrees with
    the declared variable count, or a read naming a point index the carrier does not contain.
    X is a finite SET presented in an order; a repeat would silently double a fiber and make the
    pair census (1.4)/(1.6) wrong by an amount nothing reports."""
    code = "FINITE_SEPARATION_CARRIER"


class DegenerateCarrierRefusal(AtlasRefusal):
    """There is no PAIR here: fewer than two declared points, so the pair space E of SS1 is EMPTY.
    SS7.83's cardinality-consuming guard at this drawer's own count -- Prop 1.1's criterion (1.6)
    reads 'the empty set equals the empty set' on such a carrier, so EVERY subfamily, the empty
    one included, would be reported SEPARATING and a consumer would read a complete-separator
    verdict off nothing at all."""
    code = "FINITE_SEPARATION_DEGENERATE_CARRIER"


class ObservationRefusal(AtlasRefusal):
    """The declared observation roster is malformed: a duplicated name, a name that is not a
    non-empty string, or an observation whose polynomial lives in a different number of variables
    from the declared carrier. Names are load-bearing here because the separator is REPORTED BY
    NAME and looked up by name (SS7.86), so a duplicate name would make a separator report
    ambiguous about which observation it selected."""
    code = "FINITE_SEPARATION_OBSERVATION"


class RelativeCodeRefusal(AtlasRefusal):
    """The declared relative code e is malformed (SS3 (3.3)): a component in the wrong number of
    variables, or an empty code tuple offered where a code was declared. SS3 is explicit that
    entering the polynomial theorem 'without hiding a hypothesis' requires E to BE the kernel of a
    finite polynomial code; an ambient relation supplied any other way is exactly the hidden
    hypothesis the note refuses, and this drawer will not accept one."""
    code = "FINITE_SEPARATION_RELATIVE_CODE"


class ScopeRefusal(AtlasRefusal):
    """A declared bound or roster selection is malformed: a negative or non-integral degree bound,
    a by-name subfamily lookup naming an observation outside the declared roster (SS7.86 -- the
    refusal names the missing names AND the declared roster it required them to lie in), or an
    exhaustive search whose subset count exceeds the DECLARED cap. The cap is declared, never a
    silent truncation."""
    code = "FINITE_SEPARATION_SCOPE"


class VacuousFiberRelationRefusal(AtlasRefusal):
    """SS6's case analysis was asked for on a presentation whose old realized fiber relation K
    (6.1) has NO nondiagonal pair -- every fiber is a singleton. On such a presentation 'delta h
    vanishes on every realized old fiber' is true for the reason that there is no such pair, so
    case 3 (realized-point redundant) would be printed as a positive verdict off an empty
    quantification (SS7.80). The tier-level questions remain answerable: call `algebra_membership`
    and `ideal_membership` directly, which decide h in A and delta h in J without reference to K."""
    code = "FINITE_SEPARATION_VACUOUS_FIBERS"


class ConverseRefusal(AtlasRefusal):
    """A converse of the (5.3) implication ladder was claimed. The note states the ladder 'with
    neither converse asserted', and Cor 2.2 REFUTES the lower one outright: finite state
    separation does not imply finite generation of the observation algebra, and SS7.1 supplies the
    witness this drawer computes (`algebra_growth_witness`). The refusal names which implication
    was inverted and whether an executable witness ships for it -- the active refusal, never an
    assumed enumeration."""
    code = "FINITE_SEPARATION_CONVERSE"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime ---------------

class FiniteSeparationIntegrityError(AtlasIntegrityError):
    """A theorem invariant about THIS drawer's own output failed on well-formed input (SS7.75):
    Prop 1.1's two routes (kernel equality and locus cover) disagreed though the proposition is an
    iff; a separator's recomputed fiber partition differs from the full family's, contradicting
    (2.6)/(2.7); a cover certificate names a member whose distinguishing locus does not contain
    the pair it was filed against; a membership witness does not reproduce its target when
    multiplied back out; or an observation was found state-refining AND diagonal-redundant, which
    is impossible because delta h in J_F forces delta h to vanish on K. Each is an identity whose
    residual IS the verification, so a breach is the instrument reading wrong -- not a disposition
    of the caller's plant."""
    code = "FINITE_SEPARATION_INTEGRITY"


# ---- exact Q-polynomials (Fraction coefficients; no float ever enters) -------------------------

def _exact(value: Any, what: str) -> Fraction:
    """Coerce an int or Fraction to an exact Fraction; refuse everything else by type."""
    if isinstance(value, bool):
        raise CoefficientRefusal(
            f"{what} was given the boolean {value!r}; the exact Q reduct takes int or Fraction, "
            "and a bool sliding in as 0/1 is a coincidence of Python's type tree, not a declared "
            "rational", offered=repr(value), offered_type=type(value).__name__, role=what)
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, float):
        raise CoefficientRefusal(
            f"a float entered the exact Q reduct as {what}; Theorem 2.1 is an exact statement "
            "about a diagonal difference ideal and every comparison in this drawer is exact, so "
            "a float is refused rather than rounded (use int or fractions.Fraction)",
            offered=repr(value), offered_type=type(value).__name__, role=what)
    raise CoefficientRefusal(
        f"{what} must be an int or a fractions.Fraction; the declared reduct is Q",
        offered=repr(value), offered_type=type(value).__name__, role=what)


def _exact_exponent(value: Any, what: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise CoefficientRefusal(
            f"{what} must be a natural number (a monomial exponent)",
            offered=repr(value), offered_type=type(value).__name__, role=what)
    return value


def _exact_count(value: Any, what: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ScopeRefusal(f"{what} must be a natural number", offered=repr(value), role=what)
    return value


@dataclass(frozen=True)
class Poly:
    """An exact multivariate polynomial over Q in `n_vars` declared variables.

      n_vars   the number of coordinate variables (the ambient affine carrier's dimension)
      terms    a canonical tuple of (exponent tuple, Fraction coefficient), sorted by exponent,
               with every zero coefficient dropped -- so polynomial EQUALITY is tuple equality
               and no normal-form question is ever open.

    Built through `polynomial` / `variable` / `constant` / `monomial`, which validate and coerce;
    the dataclass itself is a plain record so a gate can hand-build a malformed one and feed it to
    a parameterized guard (SS7.82)."""
    n_vars: int
    terms: Tuple[Tuple[Tuple[int, ...], Fraction], ...]

    def is_zero(self) -> bool:
        return not self.terms

    def total_degree(self) -> int:
        """The total degree, or -1 for the zero polynomial (so 'degree < 1' catches both the zero
        polynomial and the nonzero constants, which is what the product enumerations need)."""
        if not self.terms:
            return -1
        return max(sum(exponents) for exponents, _ in self.terms)

    def is_homogeneous(self) -> bool:
        """Every term of the same total degree. The zero polynomial and every constant count as
        homogeneous -- which is what makes the graded completeness certificates below correct."""
        degrees = {sum(exponents) for exponents, _ in self.terms}
        return len(degrees) <= 1

    def evaluate(self, point: Sequence[Fraction]) -> Fraction:
        """Exact evaluation at a declared Q-point."""
        if len(point) != self.n_vars:
            raise CarrierRefusal(
                "a point of the wrong arity was offered to a polynomial evaluation",
                point_arity=len(point), n_vars=self.n_vars)
        total = Fraction(0)
        for exponents, coeff in self.terms:
            term = coeff
            for value, power in zip(point, exponents):
                if power:
                    term *= value ** power
            total += term
        return total


def polynomial(n_vars: Any, terms: Mapping[Sequence[int], Any]) -> Poly:
    """Build an exact Q-polynomial from {exponent tuple: coefficient}, validating and coercing."""
    n = _exact_count(n_vars, "n_vars")
    if n == 0:
        raise EmptySeparationRefusal(
            "a polynomial needs at least one declared coordinate variable", part="n_vars", size=0)
    accumulated: Dict[Tuple[int, ...], Fraction] = {}
    for raw_exponents, raw_coeff in terms.items():
        exponents = tuple(_exact_exponent(e, "a monomial exponent") for e in raw_exponents)
        if len(exponents) != n:
            raise CoefficientRefusal(
                "a monomial exponent tuple has the wrong arity for the declared carrier",
                exponents=exponents, n_vars=n)
        coeff = _exact(raw_coeff, "a polynomial coefficient")
        accumulated[exponents] = accumulated.get(exponents, Fraction(0)) + coeff
    return Poly(n_vars=n,
                terms=tuple(sorted((e, c) for e, c in accumulated.items() if c != 0)))


def constant(n_vars: int, value: Any) -> Poly:
    """The constant polynomial, in the declared number of variables."""
    n = _exact_count(n_vars, "n_vars")
    return polynomial(n, {(0,) * n: value})


def variable(n_vars: int, index: Any) -> Poly:
    """The coordinate variable x_index."""
    n = _exact_count(n_vars, "n_vars")
    i = _exact_count(index, "a variable index")
    if i >= n:
        raise CoefficientRefusal("a variable index lies outside the declared carrier",
                                 index=i, n_vars=n)
    exponents = [0] * n
    exponents[i] = 1
    return polynomial(n, {tuple(exponents): 1})


def monomial(n_vars: int, exponents: Sequence[int], coefficient: Any = 1) -> Poly:
    """The single-term polynomial coefficient * x^exponents."""
    return polynomial(n_vars, {tuple(exponents): coefficient})


def poly_add(left: Poly, right: Poly) -> Poly:
    _require_same_carrier(left, right)
    return polynomial(left.n_vars, _merge(dict(left.terms), right.terms, Fraction(1)))


def poly_sub(left: Poly, right: Poly) -> Poly:
    _require_same_carrier(left, right)
    return polynomial(left.n_vars, _merge(dict(left.terms), right.terms, Fraction(-1)))


def poly_mul(left: Poly, right: Poly) -> Poly:
    _require_same_carrier(left, right)
    out: Dict[Tuple[int, ...], Fraction] = {}
    for le, lc in left.terms:
        for re, rc in right.terms:
            key = tuple(a + b for a, b in zip(le, re))
            out[key] = out.get(key, Fraction(0)) + lc * rc
    return polynomial(left.n_vars, out)


def poly_scale(p: Poly, factor: Any) -> Poly:
    scalar = _exact(factor, "a scalar factor")
    return polynomial(p.n_vars, {e: c * scalar for e, c in p.terms})


def _merge(base: Dict[Tuple[int, ...], Fraction],
           extra: Iterable[Tuple[Tuple[int, ...], Fraction]], sign: Fraction
           ) -> Dict[Tuple[int, ...], Fraction]:
    out = dict(base)
    for e, c in extra:
        out[e] = out.get(e, Fraction(0)) + sign * c
    return out


def _require_same_carrier(left: Poly, right: Poly) -> None:
    if left.n_vars != right.n_vars:
        raise CoefficientRefusal(
            "two polynomials over different carriers were combined; the declared variable count "
            "is part of the object", left_n_vars=left.n_vars, right_n_vars=right.n_vars)


def reduce_modulo_variable_power(p: Poly, index: int, power: int) -> Poly:
    """Reduce modulo the ideal (x_index ^ power): drop every monomial whose exponent in that
    variable reaches `power`. This is an exact ring quotient, and it is the note's own SS7.1
    device -- 'quotient by the ideal A intersect u^2 R[u,v]' -- realized literally at power = 2."""
    i = _exact_count(index, "a variable index")
    k = _exact_count(power, "a variable power")
    if k == 0:
        raise ScopeRefusal("reducing modulo (x^0) = (1) collapses the ring to zero", power=k)
    if i >= p.n_vars:
        raise CoefficientRefusal("a variable index lies outside the declared carrier",
                                 index=i, n_vars=p.n_vars)
    return polynomial(p.n_vars, {e: c for e, c in p.terms if e[i] < k})


def diagonal_difference(p: Poly) -> Poly:
    """delta f = f (x) 1 - 1 (x) f, note (2.3), realized in the doubled carrier B^(2) = B (x) B.

    The doubled carrier has 2n variables: indices 0..n-1 are the LEFT copy and n..2n-1 the RIGHT.
    A monomial of f contributes with its exponents on the left copy and, negated, on the right —
    so delta f evaluated at (x, y) is exactly f(x) - f(y), which is what makes (1.4)'s
    distinguishing locus and (2.6)'s kernel identity the same computation seen twice."""
    n = p.n_vars
    zeros = (0,) * n
    out: Dict[Tuple[int, ...], Fraction] = {}
    for exponents, coeff in p.terms:
        left = tuple(exponents) + zeros
        right = zeros + tuple(exponents)
        out[left] = out.get(left, Fraction(0)) + coeff
        out[right] = out.get(right, Fraction(0)) - coeff
    return polynomial(2 * n, out)


# ---- exact linear algebra over Q (the one engine both membership routes ride) -------------------

def _span_solve(target: Poly, spanning: Sequence[Poly]) -> Optional[Tuple[Fraction, ...]]:
    """Is `target` in the Q-LINEAR span of `spanning`? Returns exact coefficients or None.

    Gauss-Jordan over Fraction on the monomial coordinates; free variables are set to zero, so the
    returned certificate is one particular representation and never a claim of uniqueness. Exact
    throughout: the only comparison is `!= 0` on a Fraction."""
    monomial_set = {e for e, _ in target.terms}
    for p in spanning:
        monomial_set.update(e for e, _ in p.terms)
    monomials = sorted(monomial_set)
    n_cols = len(spanning)
    if not monomials:
        return tuple(Fraction(0) for _ in spanning)
    index = {m: i for i, m in enumerate(monomials)}
    matrix: List[List[Fraction]] = [[Fraction(0)] * (n_cols + 1) for _ in monomials]
    for j, p in enumerate(spanning):
        for e, c in p.terms:
            matrix[index[e]][j] = c
    for e, c in target.terms:
        matrix[index[e]][n_cols] = c

    pivot_row = 0
    pivot_columns: List[int] = []
    for col in range(n_cols):
        pivot = None
        for r in range(pivot_row, len(monomials)):
            if matrix[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        matrix[pivot_row], matrix[pivot] = matrix[pivot], matrix[pivot_row]
        lead = matrix[pivot_row][col]
        matrix[pivot_row] = [v / lead for v in matrix[pivot_row]]
        for r in range(len(monomials)):
            if r != pivot_row and matrix[r][col] != 0:
                factor = matrix[r][col]
                matrix[r] = [a - factor * b for a, b in zip(matrix[r], matrix[pivot_row])]
        pivot_columns.append(col)
        pivot_row += 1
        if pivot_row == len(monomials):
            break
    for row in matrix:
        if row[n_cols] != 0 and all(row[c] == 0 for c in range(n_cols)):
            return None
    solution = [Fraction(0)] * n_cols
    for r, col in enumerate(pivot_columns):
        solution[col] = matrix[r][n_cols]
    return tuple(solution)


# ---- ideal membership in B^(2) and algebra membership in B (both degree-bounded, both typed) ----

@dataclass(frozen=True)
class IdealMembershipReport:
    """Is `target` in the ideal generated by `generators`? (the note's J_F test, (0.1)/(2.5)).

      verdict             MEMBER / NOT_MEMBER / UNDECIDED_AT_DEGREE
      degree_bound        the DECLARED total-degree cap on the searched cofactor multiples
      graded_certificate  True when every generator and the target are homogeneous and the bound
                          reaches the target's degree. The ideal is then GRADED, so membership is
                          decided in the single graded piece the search already covers -- which is
                          the ONLY circumstance under which NOT_MEMBER is ever returned.
      n_spanning          how many monomial multiples the linear search actually spanned
      cofactors           for MEMBER, exact cofactors p_i with target = sum p_i * generator_i,
                          re-multiplied and checked before the report is built (the integrity rung)
    """
    verdict: str
    degree_bound: int
    graded_certificate: bool
    n_spanning: int
    cofactors: Tuple[Poly, ...]


@dataclass(frozen=True)
class AlgebraMembershipReport:
    """Is `target` in the Q-subalgebra Q[generators]? (the note's A_F test, (2.8)).

      verdict             MEMBER / NOT_MEMBER / UNDECIDED_AT_DEGREE
      degree_bound        the DECLARED total-degree cap on the enumerated generator products
      graded_certificate  True when every generator and the target are homogeneous and the bound
                          reaches the target's degree -- Q[generators] is then a GRADED subalgebra
                          and the degree-d piece the search covers is the whole question
      n_spanning          how many distinct generator products were enumerated (1 included)
      generator_words     for MEMBER, the nondecreasing index words of the products used
      coefficients        for MEMBER, their exact Q coefficients, in the same order
    """
    verdict: str
    degree_bound: int
    graded_certificate: bool
    n_spanning: int
    generator_words: Tuple[Tuple[int, ...], ...]
    coefficients: Tuple[Fraction, ...]


def ideal_membership(target: Poly, generators: Sequence[Poly], *,
                     degree_bound: int) -> IdealMembershipReport:
    """Degree-bounded membership in the ideal (generators), with a typed epistemic rung.

    The searched space is the Q-span of {m * g_i : m a monomial, deg m + deg g_i <= degree_bound}.
    A representation found there is a WITNESS, so MEMBER is decided unconditionally and the
    cofactors are re-multiplied and compared before the report is returned. Failure is decided
    ONLY under the graded certificate: with homogeneous generators the ideal is graded, so a
    homogeneous target of degree d lies in the ideal exactly when it lies in the degree-d piece,
    every summand of which is already inside a bound reaching d. Without that certificate a
    failure is UNDECIDED_AT_DEGREE and is never promoted (SS7.80 at the membership grain; the note's
    SS9 is explicit that effectivity is a separate theorem and not part of bare existence)."""
    bound = _exact_count(degree_bound, "degree_bound")
    _require_generator_family(generators, "an ideal-membership generator family")
    n_vars = generators[0].n_vars
    for g in generators:
        _require_same_carrier(target, g)

    spanning: List[Poly] = []
    provenance: List[Tuple[int, Tuple[int, ...]]] = []
    for i, g in enumerate(generators):
        degree = g.total_degree()
        if degree < 0:
            continue                      # the zero generator contributes nothing to the ideal
        for exponents in _monomials_upto(n_vars, bound - degree):
            spanning.append(poly_mul(monomial(n_vars, exponents, 1), g))
            provenance.append((i, exponents))

    graded = (target.is_homogeneous()
              and all(g.is_homogeneous() for g in generators)
              and bound >= max(target.total_degree(), 0))
    solution = _span_solve(target, spanning)
    if solution is None:
        return IdealMembershipReport(
            verdict=(NOT_MEMBER if graded else UNDECIDED_AT_DEGREE), degree_bound=bound,
            graded_certificate=graded, n_spanning=len(spanning), cofactors=())

    cofactor_terms: List[Dict[Tuple[int, ...], Fraction]] = [{} for _ in generators]
    for coeff, (i, exponents) in zip(solution, provenance):
        if coeff != 0:
            cofactor_terms[i][exponents] = cofactor_terms[i].get(exponents, Fraction(0)) + coeff
    cofactors = tuple(polynomial(n_vars, terms) for terms in cofactor_terms)
    _require_ideal_witness(target, generators, cofactors)
    return IdealMembershipReport(verdict=MEMBER, degree_bound=bound, graded_certificate=graded,
                                 n_spanning=len(spanning), cofactors=cofactors)


def algebra_membership(target: Poly, generators: Sequence[Poly], *,
                       degree_bound: int) -> AlgebraMembershipReport:
    """Degree-bounded membership in the Q-subalgebra Q[generators], with the same typed rungs.

    The searched space is the Q-span of every product of generators of total degree at most the
    bound, the empty product 1 included. Generators of degree below 1 are skipped in the product
    enumeration (they contribute only scalars, which 1 already spans) -- which is also what makes
    the enumeration terminate. As above, MEMBER is a witness and therefore decided; NOT_MEMBER is
    returned only under the graded certificate, where Q[generators] is a graded subalgebra and its
    degree-d piece is spanned by the products of degree exactly d that the search enumerated."""
    bound = _exact_count(degree_bound, "degree_bound")
    _require_generator_family(generators, "an algebra-membership generator family")
    n_vars = generators[0].n_vars
    for g in generators:
        _require_same_carrier(target, g)

    words: Dict[Tuple[int, ...], Poly] = {(): constant(n_vars, 1)}
    frontier: Dict[Tuple[int, ...], Poly] = dict(words)
    while frontier:
        grown: Dict[Tuple[int, ...], Poly] = {}
        for word, product in frontier.items():
            start = word[-1] if word else 0
            for i in range(start, len(generators)):
                if generators[i].total_degree() < 1:
                    continue
                candidate = poly_mul(product, generators[i])
                if candidate.total_degree() > bound:
                    continue
                extended = word + (i,)
                if extended not in words:
                    words[extended] = candidate
                    grown[extended] = candidate
        frontier = grown

    ordered_words = tuple(sorted(words))
    spanning = [words[w] for w in ordered_words]
    graded = (target.is_homogeneous()
              and all(g.is_homogeneous() for g in generators)
              and bound >= max(target.total_degree(), 0))
    solution = _span_solve(target, spanning)
    if solution is None:
        return AlgebraMembershipReport(
            verdict=(NOT_MEMBER if graded else UNDECIDED_AT_DEGREE), degree_bound=bound,
            graded_certificate=graded, n_spanning=len(spanning), generator_words=(),
            coefficients=())
    used = tuple((w, c) for w, c in zip(ordered_words, solution) if c != 0)
    _require_algebra_witness(target, tuple(words[w] for w, _ in used), tuple(c for _, c in used))
    return AlgebraMembershipReport(
        verdict=MEMBER, degree_bound=bound, graded_certificate=graded, n_spanning=len(spanning),
        generator_words=tuple(w for w, _ in used), coefficients=tuple(c for _, c in used))


def _monomials_upto(n_vars: int, max_degree: int) -> Tuple[Tuple[int, ...], ...]:
    """Every exponent tuple of total degree at most `max_degree` (empty when the bound is negative)."""
    if max_degree < 0:
        return ()
    out: List[Tuple[int, ...]] = []

    def walk(prefix: Tuple[int, ...], remaining: int) -> None:
        if len(prefix) == n_vars - 1:
            for e in range(remaining + 1):
                out.append(prefix + (e,))
            return
        for e in range(remaining + 1):
            walk(prefix + (e,), remaining - e)

    if n_vars == 0:
        return ()
    walk((), max_degree)
    return tuple(out)


# ---- the declared presentation (SS1 + SS3 (3.3), at the finite Q reduct) ------------------------

@dataclass(frozen=True)
class Observation:
    """One declared, NAMED, total polynomial observation f (note (1.1) with SS1.2's totalization
    automatic: a polynomial is total, so the tagged bottom outcome of (1.2) never appears at this
    reduct -- see NONCLAIMS)."""
    name: str
    poly: Poly


@dataclass(frozen=True)
class SeparationPresentation:
    """The note's declared data, made finite and inspectable.

      n_vars         the declared coordinate count of the affine carrier
      points         X: the declared finite set of Q-points, presented in an order (no repeats)
      observations   F: the declared finite roster of named total polynomial observations
      relative_code  e: the SS3 (3.3) finite polynomial code, so that E = ker e. The EMPTY tuple
                     declares the absolute case E = X x X, which is the note's SS2 setting.

    This is the VALIDATED surface and it is deliberately a plain record: `validate_presentation`
    is the separate, parameterized validator (SS7.82), so a gate can hand-build a malformed
    presentation and feed it to any guard without monkeypatching anything."""
    n_vars: int
    points: Tuple[Tuple[Fraction, ...], ...]
    observations: Tuple[Observation, ...]
    relative_code: Tuple[Poly, ...] = ()

    @property
    def names(self) -> Tuple[str, ...]:
        """The declared roster's names, in declaration order -- the roster every by-name lookup
        declares as its required superset (SS7.86)."""
        return tuple(o.name for o in self.observations)


def build_presentation(n_vars: int, points: Iterable[Sequence[Any]],
                       observations: Iterable[Tuple[str, Poly]],
                       relative_code: Sequence[Poly] = ()) -> SeparationPresentation:
    """The ergonomic constructor: coerce point coordinates to exact Fractions, wrap the named
    observations, and validate the result. A builder that validates its own output."""
    n = _exact_count(n_vars, "n_vars")
    coerced = tuple(tuple(_exact(c, "a carrier point coordinate") for c in pt) for pt in points)
    roster = tuple(Observation(name=name, poly=poly) for name, poly in observations)
    presentation = SeparationPresentation(n_vars=n, points=coerced, observations=roster,
                                          relative_code=tuple(relative_code))
    validate_presentation(presentation)
    return presentation


def validate_presentation(presentation: SeparationPresentation) -> None:
    """Every SS1/SS3 hypothesis, checked explicitly on the caller's object. Ordered so each check
    runs on data the earlier ones have already made well-formed."""
    n = _exact_count(presentation.n_vars, "n_vars")
    if n == 0:
        raise EmptySeparationRefusal("no coordinate variables were declared", part="n_vars", size=0)
    if not presentation.points:
        raise EmptySeparationRefusal(
            "the declared point set X is empty; Prop 1.1's criterion (1.6) then reads 'the empty "
            "set equals the empty set' and every subfamily would be reported SEPARATING",
            part="points", size=0)
    if not presentation.observations:
        raise EmptySeparationRefusal(
            "the declared observation family F is empty; beta_{E,F} is then all of E and the "
            "empty separator would be reported complete off no observations at all",
            part="observations", size=0)

    seen = set()
    for raw in presentation.points:
        point = tuple(raw)
        if len(point) != n:
            raise CarrierRefusal("a declared point has the wrong arity for the declared carrier",
                                 point_arity=len(point), n_vars=n)
        for coordinate in point:
            if not isinstance(coordinate, Fraction):
                raise CoefficientRefusal(
                    "a declared point coordinate is not an exact Fraction; build the presentation "
                    "through `build_presentation`, which coerces int and Fraction and refuses "
                    "everything else", offered=repr(coordinate),
                    offered_type=type(coordinate).__name__, role="a carrier point coordinate")
        if point in seen:
            raise CarrierRefusal(
                "the declared point set repeats a point; X is a finite SET presented in an order, "
                "and a repeat would silently double a fiber and miscount the pair space",
                n_points=len(presentation.points))
        seen.add(point)

    names = set()
    for observation in presentation.observations:
        if not isinstance(observation.name, str) or not observation.name:
            raise ObservationRefusal("a declared observation has no name; the separator is "
                                     "reported and looked up BY NAME (SS7.86)",
                                     offered=repr(observation.name))
        if observation.name in names:
            raise ObservationRefusal(
                "the declared roster repeats an observation name, so a separator report naming it "
                "would be ambiguous about which observation was selected", name=observation.name)
        names.add(observation.name)
        if not isinstance(observation.poly, Poly) or observation.poly.n_vars != n:
            raise ObservationRefusal(
                "a declared observation is not a polynomial over the declared carrier",
                name=observation.name, n_vars=n,
                observation_n_vars=getattr(observation.poly, "n_vars", None))

    for component in presentation.relative_code:
        if not isinstance(component, Poly) or component.n_vars != n:
            raise RelativeCodeRefusal(
                "a relative-code component is not a polynomial over the declared carrier; SS3 "
                "(3.3) requires E to BE the kernel of a finite polynomial code, which is exactly "
                "how the note avoids hiding a hypothesis in the ambient relation", n_vars=n,
                component_n_vars=getattr(component, "n_vars", None))


def subfamily_by_name(presentation: SeparationPresentation,
                      names: Sequence[str]) -> Tuple[Observation, ...]:
    """Look up a subfamily BY NAME, declaring the roster it is required to lie in (SS7.86).

    A name outside the declared roster is a typed ScopeRefusal carrying both the missing names and
    the declared roster -- the requirement is an OBJECT the caller can read, not a message it would
    have to parse. Duplicate names are refused too: a separator is a SUBFAMILY, and a repeat would
    make its reported size disagree with the set it denotes."""
    requested = tuple(names)
    if not requested:
        raise EmptySeparationRefusal(
            "an empty name roster was offered to a by-name subfamily lookup", part="names", size=0)
    declared = presentation.names
    missing = tuple(name for name in requested if name not in declared)
    if missing:
        raise ScopeRefusal(
            "a by-name subfamily lookup named observations outside the declared roster",
            missing=missing, declared=declared)
    if len(set(requested)) != len(requested):
        raise ScopeRefusal("a by-name subfamily lookup repeats a name; a separator is a subfamily",
                           requested=requested)
    by_name = {o.name: o for o in presentation.observations}
    return tuple(by_name[name] for name in requested)


# ---- SS1: the pair space, the distinguishing loci, and the kernel ------------------------------

def pair_space(presentation: SeparationPresentation) -> Tuple[Tuple[int, int], ...]:
    """E as ordered index pairs (i, j) with i < j (note SS1: 'the identifications initially
    permitted'). With a declared relative code, E = ker e; with the empty code, E is every pair.
    Only nondiagonal pairs are carried: the diagonal is in every equivalence relation and in every
    kernel, so it can never be a distinguishing pair and never appears in (1.6)."""
    validate_presentation(presentation)
    _require_two_points(presentation.points)
    code = presentation.relative_code
    pairs: List[Tuple[int, int]] = []
    if code:
        keys = [tuple(component.evaluate(pt) for component in code) for pt in presentation.points]
    else:
        keys = None
    for i, j in combinations(range(len(presentation.points)), 2):
        if keys is None or keys[i] == keys[j]:
            pairs.append((i, j))
    return tuple(pairs)


def distinguishing_locus(presentation: SeparationPresentation,
                         name: str) -> Tuple[Tuple[int, int], ...]:
    """U_f = {(x,y) in E : f(x) != f(y)}, note (1.4), for one named observation."""
    validate_presentation(presentation)
    (observation,) = subfamily_by_name(presentation, (name,))
    values = [observation.poly.evaluate(pt) for pt in presentation.points]
    return tuple((i, j) for i, j in pair_space(presentation) if values[i] != values[j])


def kernel_pairs(presentation: SeparationPresentation,
                 names: Optional[Sequence[str]] = None) -> Tuple[Tuple[int, int], ...]:
    """beta_{E,F_0} = E intersect the common kernel of the named subfamily, note (1.3). `names`
    defaults to the complete declared roster, giving beta_{E,F}."""
    validate_presentation(presentation)
    subfamily = (presentation.observations if names is None
                 else subfamily_by_name(presentation, names))
    values = [tuple(o.poly.evaluate(pt) for o in subfamily) for pt in presentation.points]
    return tuple((i, j) for i, j in pair_space(presentation) if values[i] == values[j])


def fiber_partition(presentation: SeparationPresentation, names: Optional[Sequence[str]] = None
                    ) -> Tuple[FrozenSet[Tuple[Fraction, ...]], ...]:
    """The realized point fibers of the named subfamily relative to E: the blocks of beta_{E,F_0}.

    Grouping by the joint value key of (relative code, subfamily) computes the blocks directly and
    is where the two-route comparison bites: `is_separating` decides completeness by covering the
    PAIR space, and this route never looks at a pair at all. Blocks are frozensets of carrier
    points, ordered by first appearance -- the same shape and the same order convention as
    `realized_image.future_algebra(...).blocks`, which is what makes the two drawers directly
    comparable."""
    validate_presentation(presentation)
    _require_two_points(presentation.points)
    subfamily = (presentation.observations if names is None
                 else subfamily_by_name(presentation, names))
    groups: Dict[Tuple[Fraction, ...], List[Tuple[Fraction, ...]]] = {}
    order: List[Tuple[Fraction, ...]] = []
    for pt in presentation.points:
        key = (tuple(c.evaluate(pt) for c in presentation.relative_code)
               + tuple(o.poly.evaluate(pt) for o in subfamily))
        if key not in groups:
            groups[key] = []
            order.append(key)
        groups[key].append(pt)
    return tuple(frozenset(groups[key]) for key in order)


# ---- Prop 1.1 and Thm 2.1: the separator, its cover certificate, and the checked kernel ---------

@dataclass(frozen=True)
class SeparatorReport:
    """A named finite subfamily and its Prop 1.1 verdict (1.6), fully witnessed.

      names               F_0, the selected subfamily, BY NAME
      verdict             SEPARATING / NOT_SEPARATING -- DECIDED, on any valid presentation
      n_observations      |F|, the declared roster's size, so a consumer can see the reduction
      off_kernel_pairs    E \\ beta_{E,F}, the left side of (1.6)
      covered_pairs       the union of U_f over F_0, the right side of (1.6)
      uncovered_pairs     the (1.6) failure witness; empty exactly when SEPARATING
      cover_witness       each off-kernel pair paired with the F_0 member that distinguishes it --
                          the certificate, re-checked against the loci before the report is built
      fiber_count         the number of realized point fibers of F_0 relative to E
      minimality_claimed  ALWAYS False. The note's SS11 first nonclaim is explicit that nothing here
                          proves a finite separator canonical, minimal, or efficiently
                          discoverable; `minimum_separating_size` is the only minimum this drawer
                          will compute, and it says so by name and pays a declared cardinality cap.
      separator_is_empty  True when F_0 is the empty subfamily. That is the CORRECT answer when no
                          declared observation distinguishes any admitted pair -- the union over an
                          empty family is empty and (1.6) holds -- but it is surfaced as its own
                          field so a consumer never has to infer it from `len(names)`.
    """
    names: Tuple[str, ...]
    verdict: str
    n_observations: int
    off_kernel_pairs: Tuple[Tuple[int, int], ...]
    covered_pairs: Tuple[Tuple[int, int], ...]
    uncovered_pairs: Tuple[Tuple[int, int], ...]
    cover_witness: Tuple[Tuple[Tuple[int, int], str], ...]
    fiber_count: int
    minimality_claimed: bool
    separator_is_empty: bool


def is_separating(presentation: SeparationPresentation, names: Sequence[str]) -> SeparatorReport:
    """Prop 1.1 (1.6), decided, by BOTH of its sides.

    Route one: does the named subfamily have the complete kernel, beta_{E,F_0} = beta_{E,F}?
    Route two: do the distinguishing loci U_f of the subfamily cover E \\ beta_{E,F}?
    The proposition is an IFF, so the two routes must agree; their agreement is an integrity
    invariant of this drawer and not a property of the caller's plant."""
    validate_presentation(presentation)
    _require_two_points(presentation.points)
    subfamily = tuple(o.name for o in subfamily_by_name(presentation, names)) if names else ()
    full_kernel = frozenset(kernel_pairs(presentation))
    admitted = frozenset(pair_space(presentation))
    off_kernel = tuple(sorted(admitted - full_kernel))

    covered: Dict[Tuple[int, int], str] = {}
    for name in subfamily:
        for pair in distinguishing_locus(presentation, name):
            covered.setdefault(pair, name)
    covered_pairs = tuple(sorted(covered))
    uncovered = tuple(pair for pair in off_kernel if pair not in covered)

    sub_kernel = frozenset(kernel_pairs(presentation, subfamily)) if subfamily else admitted
    _require_proposition_1_1(sub_kernel == full_kernel, not uncovered, subfamily)

    witness = tuple((pair, covered[pair]) for pair in off_kernel if pair in covered)
    _require_cover_certificate(presentation, witness)
    blocks = (fiber_partition(presentation, subfamily) if subfamily
              else _code_only_partition(presentation))
    return SeparatorReport(
        names=subfamily, verdict=(SEPARATING if not uncovered else NOT_SEPARATING),
        n_observations=len(presentation.observations), off_kernel_pairs=off_kernel,
        covered_pairs=covered_pairs, uncovered_pairs=uncovered, cover_witness=witness,
        fiber_count=len(blocks), minimality_claimed=False, separator_is_empty=not subfamily)


def separating_subfamily(presentation: SeparationPresentation) -> SeparatorReport:
    """Theorem 2.1 (2.4) constructively: a finite subfamily with EXACTLY the same realized point
    fibers, obtained by covering E \\ beta_{E,F} with the distinguishing loci U_f.

    The selection is a deterministic greedy cover -- at each round the observation contributing the
    most previously-uncovered admitted pairs, roster order breaking ties -- so the result is
    reproducible and order-stable, and it is NOT claimed minimal (SS11's first nonclaim;
    `minimality_claimed` is False in every report this drawer builds).

    Theorem 2.1's actual content, (2.6) and (2.7), is then RE-CHECKED rather than assumed: the
    fiber partition is recomputed from the selected subfamily ALONE and required to equal the full
    family's partition. The cover argument and the recomputation share no step -- one walks the
    pair space, the other groups points by value vectors -- so their agreement is the drawer's
    fan identity, and a breach is the instrument reading wrong."""
    validate_presentation(presentation)
    _require_two_points(presentation.points)
    full_kernel = frozenset(kernel_pairs(presentation))
    admitted = frozenset(pair_space(presentation))
    remaining = set(admitted - full_kernel)
    loci = {o.name: frozenset(distinguishing_locus(presentation, o.name))
            for o in presentation.observations}

    chosen: List[str] = []
    while remaining:
        best_name = None
        best_gain = 0
        for observation in presentation.observations:
            if observation.name in chosen:
                continue
            gain = len(loci[observation.name] & remaining)
            if gain > best_gain:
                best_name, best_gain = observation.name, gain
        if best_name is None:
            break
        chosen.append(best_name)
        remaining -= loci[best_name]

    report = is_separating(presentation, tuple(chosen))
    _require_separator_fibers(
        fiber_partition(presentation, tuple(chosen)) if chosen else _code_only_partition(
            presentation),
        fiber_partition(presentation), tuple(chosen))
    return report


def minimum_separating_size(presentation: SeparationPresentation, *,
                            max_subsets: int = 4096) -> int:
    """The size of a SMALLEST separating subfamily, by exhaustive search over subsets.

    This is the only place a minimum is computed, and it is a separate entry point ON PURPOSE: the
    note's SS11 refuses to claim that a finite separator is canonical, minimal, or efficiently
    discoverable, so `separating_subfamily` must not quietly return one. SS7.83's cardinality guard
    rides here, at the count that selects the work: 2^|F| subsets are examined, and a roster whose
    subset count exceeds the DECLARED `max_subsets` cap is a typed ScopeRefusal rather than a
    silent truncation to a partial search that would report a minimum too large."""
    validate_presentation(presentation)
    _require_two_points(presentation.points)
    cap = _exact_count(max_subsets, "max_subsets")
    n = len(presentation.observations)
    if 2 ** n > cap:
        raise ScopeRefusal(
            "the exhaustive minimum-separator search would examine more subsets than the declared "
            "cap allows; declare a larger cap deliberately or read `separating_subfamily`, which "
            "is constructive and claims no minimality (the note's SS11 first nonclaim)",
            n_observations=n, subsets=2 ** n, max_subsets=cap)
    names = presentation.names
    for size in range(n + 1):
        for selection in combinations(names, size):
            if is_separating(presentation, selection).verdict == SEPARATING:
                return size
    raise FiniteSeparationIntegrityError(
        "the complete declared roster separates everything it distinguishes, so the exhaustive "
        "search always terminates at or before size |F| (Prop 1.1 (1.6) with F_0 = F)",
        "the exhaustive search exhausted every subset without finding a separator",
        n_observations=n)


# ---- SS4: the canonical realized image at the finite reduct -------------------------------------

@dataclass(frozen=True)
class RealizedPointImage:
    """The note's SS4 realized image at the finite Q reduct.

      names            the separator coordinates f_1,...,f_r of (4.1)
      include_code     whether the SS3 code e was prepended, i.e. whether the map is psi of (4.2)
                       rather than phi of (4.1)
      n_coordinates    r, or m + r with the code prepended
      values           Y = phi(X), or Y_E = psi(X): one exact Q value vector per fiber, in carrier
                       order of first appearance
      fibers           the corresponding blocks of X, in the same order
      kernel_is_beta   whether ker of the displayed map equals beta_{E,F}. SS4 states that the extra
                       code coordinate is NECESSARY -- 'finite separation inside E does not by
                       itself turn an arbitrary E into the kernel of a finite map' -- so this is a
                       MEASURED field and the note's claim is a plantable, falsifiable one.
    """
    names: Tuple[str, ...]
    include_code: bool
    n_coordinates: int
    values: Tuple[Tuple[Fraction, ...], ...]
    fibers: Tuple[FrozenSet[Tuple[Fraction, ...]], ...]
    kernel_is_beta: bool


def realized_point_image(presentation: SeparationPresentation,
                         names: Optional[Sequence[str]] = None, *,
                         include_code: bool = True) -> RealizedPointImage:
    """phi(X) of (4.1), or psi(X) = (e, f_1,...,f_r)(X) of (4.2) when a code is declared.

    `names` defaults to the complete roster. `include_code=False` displays phi alone even when a
    code is declared, which is how SS4's necessity claim becomes checkable: on a presentation where
    the separator is complete INSIDE E but merges two points lying in different e-classes, phi's
    kernel is strictly coarser than beta_{E,F} and `kernel_is_beta` is False, while psi's is
    exactly beta and it is True."""
    validate_presentation(presentation)
    _require_two_points(presentation.points)
    subfamily = (presentation.observations if names is None
                 else subfamily_by_name(presentation, names))
    code = presentation.relative_code if include_code else ()
    maps = tuple(code) + tuple(o.poly for o in subfamily)

    groups: Dict[Tuple[Fraction, ...], List[Tuple[Fraction, ...]]] = {}
    order: List[Tuple[Fraction, ...]] = []
    for pt in presentation.points:
        key = tuple(m.evaluate(pt) for m in maps)
        if key not in groups:
            groups[key] = []
            order.append(key)
        groups[key].append(pt)
    values = tuple(order)
    fibers = tuple(frozenset(groups[key]) for key in order)
    _require_image_fibers(values, fibers, presentation.points)

    admitted = frozenset(pair_space(presentation))
    beta = frozenset(kernel_pairs(presentation, tuple(o.name for o in subfamily)))
    map_kernel = frozenset(
        (i, j) for i, j in combinations(range(len(presentation.points)), 2)
        if tuple(m.evaluate(presentation.points[i]) for m in maps)
        == tuple(m.evaluate(presentation.points[j]) for m in maps))
    return RealizedPointImage(
        names=tuple(o.name for o in subfamily), include_code=bool(code),
        n_coordinates=len(maps), values=values, fibers=fibers,
        kernel_is_beta=(map_kernel & admitted) == beta and map_kernel <= admitted)


# ---- SS6: the grammar-extension calculus through the diagonal ----------------------------------

@dataclass(frozen=True)
class ExtensionReport:
    """SS6 (6.1)'s four successive cases for one newly admitted observation h.

      name              the new observation's declared name
      case              one of EXTENSION_CASES, or UNDECIDED_AT_DEGREE when the algebra half of
                        the analysis did not resolve inside the declared degree bound
      point_case        POINT_REDUNDANT or STATE_REFINING -- ALWAYS decided, by exact evaluation
                        on the declared finite point set, whatever the degree bound does
      algebra           the h in A_F report (case 1's test)
      diagonal          the delta h in J_F report (cases 2/3's test, in the doubled carrier)
      old_fiber_count   |X / beta_{E,F}| before h is admitted
      new_fiber_count   |X / beta_{E,F+h}| after -- equal exactly when point_case is POINT_REDUNDANT
      refining_pair     the (x, y) in K with h(x) != h(y) that witnesses case 4, or None
      k_pairs           |K|, the nondiagonal old fiber relation (6.1) -- reported so that a reader
                        can see the quantification 'delta h vanishes on K' was INHABITED
    """
    name: str
    case: str
    point_case: str
    algebra: AlgebraMembershipReport
    diagonal: IdealMembershipReport
    old_fiber_count: int
    new_fiber_count: int
    refining_pair: Optional[Tuple[int, int]]
    k_pairs: int


def classify_new_observation(presentation: SeparationPresentation, new_observation: Observation, *,
                             degree_bound: int) -> ExtensionReport:
    """SS6's successive case analysis for adjoining one new polynomial observation h.

    THE ADVERSARY THE NOTE NAMES FOR ITSELF lives in case 3. The note's SS2 closing paragraph says
    it plainly: 'The ideal equality (2.5) is stronger than equality of fibers on the selected real
    point set. Realized fibers can stabilize earlier, because a new difference may vanish on every
    realized old fiber without belonging to the old scheme-level ideal.' So a consumer that
    concluded 'the realized fibers did not move, therefore the diagonal ideal did not move' is
    WRONG, and this reader reports POINT_REDUNDANT -- fibers unchanged, delta h decidedly outside
    J_F -- for exactly that configuration.

    The point half is decided first and unconditionally, because it is pure exact evaluation on a
    finite point set. Case 4 needs no ideal computation at all: delta h in J_F would force delta h
    to vanish wherever every delta f does, K included, so a state-refining h can never be
    diagonal-redundant. That implication is checked as an integrity invariant rather than assumed.

    An old fiber relation with no nondiagonal pair is REFUSED (SS7.80): 'delta h vanishes on every
    old fiber' would then be a positive verdict over an empty quantification. Call
    `algebra_membership` and `ideal_membership` directly for the tier-level questions there."""
    validate_presentation(presentation)
    _require_two_points(presentation.points)
    bound = _exact_count(degree_bound, "degree_bound")
    if not isinstance(new_observation.poly, Poly) or new_observation.poly.n_vars != presentation.n_vars:
        raise ObservationRefusal(
            "the new observation is not a polynomial over the declared carrier",
            name=getattr(new_observation, "name", None), n_vars=presentation.n_vars)

    old_kernel = frozenset(kernel_pairs(presentation))
    if not old_kernel:
        raise VacuousFiberRelationRefusal(
            "the old realized fiber relation K (6.1) has no nondiagonal pair -- every fiber is a "
            "singleton -- so 'delta h vanishes on every realized old fiber' would be printed as a "
            "positive case-3 verdict over an empty quantification (SS7.80). The tier questions are "
            "still answerable: call algebra_membership and ideal_membership directly",
            n_points=len(presentation.points), n_observations=len(presentation.observations))

    points = presentation.points
    h = new_observation.poly
    refining_pair = None
    for i, j in sorted(old_kernel):
        if h.evaluate(points[i]) != h.evaluate(points[j]):
            refining_pair = (i, j)
            break
    point_case = CASE_STATE_REFINING if refining_pair is not None else CASE_POINT_REDUNDANT

    generators = tuple(o.poly for o in presentation.observations)
    algebra = algebra_membership(h, generators, degree_bound=bound)
    diagonal = ideal_membership(diagonal_difference(h),
                                tuple(diagonal_difference(g) for g in generators),
                                degree_bound=bound)
    _require_case_consistency(point_case, algebra.verdict, diagonal.verdict, new_observation.name)

    if point_case == CASE_STATE_REFINING:
        case = CASE_STATE_REFINING
    elif algebra.verdict == MEMBER:
        case = CASE_ALGEBRAICALLY_REDUNDANT
    elif algebra.verdict == NOT_MEMBER and diagonal.verdict == MEMBER:
        case = CASE_DIAGONAL_REDUNDANT
    elif algebra.verdict == NOT_MEMBER and diagonal.verdict == NOT_MEMBER:
        case = CASE_POINT_REDUNDANT
    else:
        case = UNDECIDED_AT_DEGREE

    extended = SeparationPresentation(
        n_vars=presentation.n_vars, points=points,
        observations=presentation.observations + (new_observation,),
        relative_code=presentation.relative_code)
    return ExtensionReport(
        name=new_observation.name, case=case, point_case=point_case, algebra=algebra,
        diagonal=diagonal, old_fiber_count=len(fiber_partition(presentation)),
        new_fiber_count=len(fiber_partition(extended)), refining_pair=refining_pair,
        k_pairs=len(old_kernel))


# ---- Cor 2.2: the permanent RED -- a finite separator with an unboundedly generated algebra -----

@dataclass(frozen=True)
class AlgebraGrowthWitness:
    """The note's SS7.1 control: fixed realized point state with infinite algebra growth (Cor 2.2).

      tower_exponents           the v-exponents of A = Q[u, uv, uv^2, uv^4, ...] -- (0, 1, 2, 4, ...)
      separator_names           the note's DEPTH-ZERO separator (7.3), o_0 = u and o_1 = uv, named
                                rather than searched for: the note's claim is that this fixed pair
                                is already complete, not that a search happens to return two
      separator_size            2, at every stage
      separator_verdicts        the Prop 1.1 (1.6) verdict for that fixed pair at every stage: all
                                SEPARATING, which is the claim
      constructed_sizes         what `separating_subfamily` builds at every stage, recorded so
                                nothing is hidden -- it never exceeds two, and once a later tower
                                member happens to be injective on the declared sample it is one.
                                The claim is that the separator stays BOUNDED while the generator
                                count does not; a smaller one existing does not weaken it
      fiber_counts              the realized fiber count at every stage: constant, and equal to
                                |X| because phi = (u, uv) is injective on {u > 0}
      new_member_verdicts       for each stage after the second, the DECIDED verdict that the new
                                tower member does not lie in the algebra generated by its
                                predecessors. NOT_MEMBER is only ever returned under the graded
                                certificate, so these are decisions and never degree-bounded
                                guesses
      truncated_dimension       dim_Q of the image of the tower under reduction modulo (u^2):
                                1 + |tower|, the note's square-zero quotient computed exactly
      pairwise_products_vanish  that every product of two tower members dies in that quotient --
                                the other half of the note's argument
      min_generators_at_least   |tower|: any m-element generating set would give a quotient of
                                dimension at most 1 + m, so m is at least |tower| and grows with it
    """
    tower_exponents: Tuple[int, ...]
    separator_names: Tuple[str, ...]
    separator_size: int
    separator_verdicts: Tuple[str, ...]
    constructed_sizes: Tuple[int, ...]
    fiber_counts: Tuple[int, ...]
    new_member_verdicts: Tuple[str, ...]
    truncated_dimension: int
    pairwise_products_vanish: bool
    min_generators_at_least: int


# the SS7.1 sample of {u > 0}: chosen so that NEITHER o_0 = u NOR o_1 = uv separates alone, while
# phi = (u, uv) is injective -- so the reported separator size is exactly two and not an artifact.
_GROWTH_SAMPLE: Tuple[Tuple[int, int], ...] = ((1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1))


def algebra_growth_witness(*, n_stages: int = 4,
                           points: Optional[Sequence[Sequence[Any]]] = None
                           ) -> AlgebraGrowthWitness:
    """Realize the note's SS7.1 control, and with it Cor 2.2's non-implication, exactly.

    X is a declared finite Q-sample of {(u,v) : u > 0}; the protected outputs are o_0 = u and
    o_1 = uv (7.2); the depth-zero map phi = (u, uv) of (7.3) is injective there, so the exact
    point state is complete at depth zero and the separator never grows past two. The future
    algebra (7.4) is Q[u, uv, uv^2, uv^4, uv^8, ...], and BOTH of the note's routes to its
    non-finite-generation are executed:

      route one   each new tower member is DECIDED not to lie in the algebra generated by its
                  predecessors, under the graded certificate (every generator and the target are
                  homogeneous, so the subalgebra is graded and the degree-d piece settles it);
      route two   the note's own argument -- reduce modulo (u^2); the surviving classes (7.5) are
                  linearly independent and have pairwise-zero products, so any m-element generating
                  set would give a quotient of dimension at most 1 + m, and no finite m survives.

    Nothing here claims that A is not finitely generated as an abstract fact about the infinite
    tower; what is computed is the exact finite statement that the required generator count grows
    without bound stage by stage while the separator and the fiber partition do not move at all --
    which is Cor 2.2 at the declared reduct, and it is a PERMANENT RED against the inference that a
    finite separator implies a finitely generated observation algebra."""
    stages = _exact_count(n_stages, "n_stages")
    if stages < 2:
        raise ScopeRefusal(
            "the SS7.1 tower needs at least the two protected outputs o_0 = u and o_1 = uv before "
            "any growth statement is meaningful", n_stages=stages)
    sample = tuple(points) if points is not None else _GROWTH_SAMPLE
    exponents = (0, 1) + tuple(2 ** j for j in range(1, stages - 1))
    u = variable(2, 0)
    tower = tuple(poly_mul(u, monomial(2, (0, e), 1)) for e in exponents)

    fiber_counts: List[int] = []
    verdicts: List[str] = []
    separator_verdicts: List[str] = []
    constructed_sizes: List[int] = []
    depth_zero: Tuple[str, ...] = ("o0", "o1")
    for stage in range(2, len(tower) + 1):
        roster = tuple((f"o{index}", poly) for index, poly in enumerate(tower[:stage]))
        presentation = build_presentation(2, sample, roster)
        # the note's claim is about the FIXED depth-zero pair (7.3), so it is checked by name;
        # what the constructive route builds is recorded beside it rather than substituted for it.
        fixed = is_separating(presentation, depth_zero)
        separator_verdicts.append(fixed.verdict)
        fiber_counts.append(fixed.fiber_count)
        constructed_sizes.append(len(separating_subfamily(presentation).names))
        if stage > 2:
            new_member = tower[stage - 1]
            previous = tower[:stage - 1]
            membership = algebra_membership(new_member, previous,
                                            degree_bound=new_member.total_degree())
            verdicts.append(membership.verdict)

    truncated = tuple(reduce_modulo_variable_power(g, 0, 2) for g in tower)
    independent = _linear_dimension((constant(2, 1),) + truncated)
    products_vanish = all(
        reduce_modulo_variable_power(poly_mul(a, b), 0, 2).is_zero()
        for a in tower for b in tower)
    return AlgebraGrowthWitness(
        tower_exponents=exponents, separator_names=depth_zero, separator_size=len(depth_zero),
        separator_verdicts=tuple(separator_verdicts), constructed_sizes=tuple(constructed_sizes),
        fiber_counts=tuple(fiber_counts), new_member_verdicts=tuple(verdicts),
        truncated_dimension=independent, pairwise_products_vanish=products_vanish,
        min_generators_at_least=len(tower))


def require_no_converse(claim: str) -> None:
    """SS5 (5.3): the implication ladder holds 'with neither converse asserted'. Claiming one by
    name is REFUSED -- the active refusal, never an assumed enumeration.

    A claim outside the declared roster is a ScopeRefusal naming the roster (SS7.86): this reader
    will not silently accept an unrecognized sentence as sound. The two forward implications
    return None; the two converses raise ConverseRefusal naming which implication was inverted and
    whether an executable witness ships for it (Cor 2.2's does -- `algebra_growth_witness`)."""
    if claim in SOUND_IMPLICATIONS:
        return
    if claim in REFUTED_CONVERSES:
        has_witness = claim == f"{FINITE_SEPARATION}=>{FINITE_GENERATION}"
        raise ConverseRefusal(
            "a converse of the (5.3) implication ladder was claimed; the note states the ladder "
            "with neither converse asserted, and Cor 2.2 refutes the lower one outright "
            "(subalgebras of finitely generated algebras need not be finitely generated -- the "
            "state-separating object is J_F and the formula/algebra cell remains independent)",
            claim=claim, sound=SOUND_IMPLICATIONS, refuted=REFUTED_CONVERSES,
            executable_witness=("algebra_growth_witness" if has_witness else None))
    raise ScopeRefusal(
        "an unrecognized implication claim was offered; this reader adjudicates only the (5.3) "
        "ladder and its two converses, and will not report an unrecognized sentence sound",
        claim=claim, declared=DECLARED_CLAIMS)


# ---- the guards (parameterized functions, poisonable by a gate; SS7.82) -------------------------

def _require_two_points(points: Sequence[Any]) -> None:
    if len(points) < 2:
        raise DegenerateCarrierRefusal(
            "a separation read needs at least two declared points; the pair space E is empty on a "
            "smaller carrier, so Prop 1.1's criterion (1.6) reduces to 'the empty set equals the "
            "empty set' and every subfamily including the empty one would be SEPARATING",
            n_points=len(points))


def _require_generator_family(generators: Sequence[Poly], what: str) -> None:
    if not generators:
        raise EmptySeparationRefusal(
            f"{what} is empty; an absent family is not a small family, and every membership "
            "question against it is decided by the ambient ring rather than by any declared "
            "generator", part="generators", size=0)
    for g in generators:
        if not isinstance(g, Poly):
            raise CoefficientRefusal(f"{what} holds a non-polynomial member",
                                     offered_type=type(g).__name__, role=what)


def _require_proposition_1_1(kernel_route: bool, cover_route: bool,
                             names: Sequence[str]) -> None:
    """Prop 1.1 is an IFF: complete kernel <=> the loci cover E \\ beta. Two routes, one answer."""
    require(kernel_route == cover_route, FiniteSeparationIntegrityError,
            "Prop 1.1 (1.6) is an equivalence, so the kernel route (beta_{E,F_0} = beta_{E,F}) and "
            "the cover route (the U_f of F_0 cover E \\ beta_{E,F}) return the same answer",
            "the two routes of Prop 1.1 disagreed on this subfamily",
            subfamily=tuple(names), kernel_route=kernel_route, cover_route=cover_route)


def _require_cover_certificate(presentation: SeparationPresentation,
                               certificate: Sequence[Tuple[Tuple[int, int], str]]) -> None:
    """Every filed (pair, name) must really be a pair the named observation distinguishes."""
    offending = None
    for pair, name in certificate:
        (observation,) = subfamily_by_name(presentation, (name,))
        left, right = presentation.points[pair[0]], presentation.points[pair[1]]
        if observation.poly.evaluate(left) == observation.poly.evaluate(right):
            offending = (pair, name)
            break
    require(offending is None, FiniteSeparationIntegrityError,
            "every pair in the cover certificate lies in the distinguishing locus U_f (1.4) of the "
            "observation it was filed against",
            "a cover certificate names an observation that does not distinguish its own pair",
            offending_entry=offending, n_entries=len(certificate))


def _require_separator_fibers(separator_blocks: Sequence[FrozenSet[Tuple[Fraction, ...]]],
                              full_blocks: Sequence[FrozenSet[Tuple[Fraction, ...]]],
                              names: Sequence[str]) -> None:
    """Theorem 2.1 (2.6)/(2.7): the selected finite subfamily has EXACTLY the same realized point
    fibers. Recomputed from the subfamily alone and compared -- the drawer's fan identity."""
    require(tuple(separator_blocks) == tuple(full_blocks), FiniteSeparationIntegrityError,
            "the selected finite subfamily has exactly the same realized point fibers as the "
            "complete declared family (Thm 2.1 (2.6)/(2.7))",
            "the separator's recomputed fiber partition differs from the full family's",
            subfamily=tuple(names), separator_fibers=len(separator_blocks),
            full_fibers=len(full_blocks))


def _require_image_fibers(values: Sequence[Tuple[Fraction, ...]],
                          fibers: Sequence[FrozenSet[Tuple[Fraction, ...]]],
                          points: Sequence[Tuple[Fraction, ...]]) -> None:
    """SS4: the realized image carries exactly one value vector per fiber, the value vectors are
    distinct, and the fibers partition the declared point set."""
    covered = [pt for fiber in fibers for pt in fiber]
    require(len(values) == len(fibers) and len(set(values)) == len(values)
            and len(covered) == len(points) and set(covered) == set(points),
            FiniteSeparationIntegrityError,
            "the realized image (4.1)/(4.2) carries one distinct value vector per fiber and its "
            "fibers partition the declared point set",
            "the realized image and its fibers do not correspond one to one",
            n_values=len(values), n_distinct=len(set(values)), n_fibers=len(fibers),
            n_covered=len(covered), n_points=len(points))


def _require_ideal_witness(target: Poly, generators: Sequence[Poly],
                           cofactors: Sequence[Poly]) -> None:
    """A MEMBER verdict is a witness, so the witness is multiplied back out and compared."""
    rebuilt = polynomial(target.n_vars, {})
    for cofactor, generator in zip(cofactors, generators):
        rebuilt = poly_add(rebuilt, poly_mul(cofactor, generator))
    require(rebuilt == target, FiniteSeparationIntegrityError,
            "an ideal-membership witness reproduces its target when multiplied back out "
            "(target = sum of cofactor_i * generator_i)",
            "the returned cofactors do not rebuild the target",
            n_generators=len(generators), n_target_terms=len(target.terms),
            n_rebuilt_terms=len(rebuilt.terms))


def _require_algebra_witness(target: Poly, products: Sequence[Poly],
                             coefficients: Sequence[Fraction]) -> None:
    """The same discipline for the algebra route: recombine the products and compare."""
    rebuilt = polynomial(target.n_vars, {})
    for product, coefficient in zip(products, coefficients):
        rebuilt = poly_add(rebuilt, poly_scale(product, coefficient))
    require(rebuilt == target, FiniteSeparationIntegrityError,
            "an algebra-membership witness reproduces its target when recombined (target = sum of "
            "coefficient_i * product_i)",
            "the returned generator products do not rebuild the target",
            n_products=len(products), n_target_terms=len(target.terms),
            n_rebuilt_terms=len(rebuilt.terms))


def _require_case_consistency(point_case: str, algebra_verdict: str, diagonal_verdict: str,
                              name: str) -> None:
    """Two implications of SS6, checked rather than assumed.

    delta h in J_F forces delta h to vanish wherever every delta f does -- K included -- so a
    STATE_REFINING observation can never be diagonal-redundant. And h in A_F forces delta h in J_F,
    because delta is a derivation on the doubled algebra: delta(fg) = (delta f)(g (x) 1) +
    (1 (x) f)(delta g). Either breach is the instrument reading wrong."""
    require(not (point_case == CASE_STATE_REFINING and diagonal_verdict == MEMBER),
            FiniteSeparationIntegrityError,
            "a state-refining observation is never diagonal-redundant: delta h in J_F forces "
            "delta h to vanish on K, so it cannot separate a pair of one old fiber (SS6 (6.1))",
            "an observation was found both state-refining and diagonal-redundant",
            observation=name, point_case=point_case, diagonal_verdict=diagonal_verdict)
    require(not (algebra_verdict == MEMBER and diagonal_verdict == NOT_MEMBER),
            FiniteSeparationIntegrityError,
            "h in A_F implies delta h in J_F (delta is a derivation on B (x) B, so the difference "
            "of any polynomial in the declared observations lies in the ideal their differences "
            "generate)",
            "an observation lies in the observation algebra yet its difference was decided outside "
            "the diagonal ideal",
            observation=name, algebra_verdict=algebra_verdict, diagonal_verdict=diagonal_verdict)


# ---- small internals ---------------------------------------------------------------------------

def _code_only_partition(presentation: SeparationPresentation
                         ) -> Tuple[FrozenSet[Tuple[Fraction, ...]], ...]:
    """The fiber partition of the EMPTY subfamily: the blocks of E itself. Split out because the
    empty subfamily is a legitimate separator whenever no declared observation distinguishes any
    admitted pair, and `fiber_partition` reads a roster."""
    groups: Dict[Tuple[Fraction, ...], List[Tuple[Fraction, ...]]] = {}
    order: List[Tuple[Fraction, ...]] = []
    for pt in presentation.points:
        key = tuple(c.evaluate(pt) for c in presentation.relative_code)
        if key not in groups:
            groups[key] = []
            order.append(key)
        groups[key].append(pt)
    return tuple(frozenset(groups[key]) for key in order)


def _linear_dimension(polys: Sequence[Poly]) -> int:
    """The exact Q-linear dimension of the span of a finite list of polynomials."""
    independent: List[Poly] = []
    for p in polys:
        if _span_solve(p, independent) is None:
            independent.append(p)
    return len(independent)
