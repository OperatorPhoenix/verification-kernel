"""atlas/guard_atoms.py — Boolean guard atoms, the atom automaton, and the finite mixed separator

(the s66 tier-1 translation of the MECHANICS development
`developments/BOOLEAN_GUARD_STONE_COMPLETION_AND_TYPED_PARTIAL_MECHANICS.md`, working-tree
sha256 `461dc9e745be08a5603bc3092b0aace5843f47cdc170aa7c35f0d8357cac0b23`, authority
WORKING_DRAFT — the note's own header; the developments layer carries NO classification
instrument, so its authority derives from that header plus `developments/README.md` alone
(DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §2 finding M-A). Review of record: PASS 2026-07-22.
Every statement citation below is an `(n.n)` equation / `Thm n.n` / `Cor n.n` number of THAT note
at THAT digest; the note is the authority for the mathematics and this module is the authority
for nothing but its own execution. Chartered at DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §3 item
5 [A-7]; the charter scopes the build to the note's REALIZABLE-NOW sections §2/§3/§7.)

WHAT THIS DRAWER IS. The note's §0 headline is a SPLIT: polynomial equality observations and
typed guards crystallize by different algebraic mechanisms — the first live in a Noetherian
function algebra, the second generate a concrete Boolean algebra, and a Boolean ring is
Noetherian exactly when it is finite (§9). This drawer makes the BOOLEAN half executable on a
declared finite presentation, and then makes the note's own combination criterion executable
across the seam:

  `guard_quotient(...)`     Q_c^guard (1.4) — the carrier modulo guard equivalence (1.3),
                            returned as the ordered roster of nonempty Boolean ATOMS. On the
                            declared reduct the atoms ARE the guard classes (Thm 2.1's closing
                            sentence), so one object answers items 3 and 4 at once.
  `boolean_algebra(...)`    B_c = Bool(P_c) (1.2) with |B_c| = 2^{|Q_c|} (2.2). TWO INDEPENDENT
                            ROUTES: literal Boolean closure of the raw family under complement,
                            intersection and union, and the atom-union route. The count is exact
                            without either enumeration; the enumerations are budget-guarded.
  `finite_guard_crystal(…)` Theorem 2.1's four items, each computed by its own route and
                            returned side by side (item 1's finite separating subroster is a SET
                            COVER, delegated to `basis.minimal_separating` — see THE IMPORT).
  `atom_automaton(...)`     Corollary 2.2 — under (1.6) the guard quotient carries a finite typed
                            deterministic partial automaton: every atom is inside or disjoint
                            from each D_a, and the image of an admitted atom lies in exactly one
                            target atom. Non-closure is a SEMANTIC VERDICT (`AUTOMATON_BLOCKED`)
                            with the straddling witness, never an exception — the note treats it
                            as a real case ("no Stone action exists until pullback closure is
                            supplied", §6).
  `stratified_separator(…)` Theorem 3.1's finite half — the union of a finite raw guard separator
                            (Thm 2.1 item 1) with the finite value separators selected on EVERY
                            atom is a finite admitted separator for the complete typed
                            guard-and-value future law. Assembled, then verified by kernel
                            recovery.
  `mixed_criterion(...)`    Theorem 7.1 — finitely many admitted guards complete a polynomial
                            separator exactly when their disagreement rectangles cover
                            K_φ ∖ ∼_mix (7.5); equivalently when the finite feature map (7.6) is
                            saturated. Realized as a SET COVER over the φ-RESTRICTED pair
                            universe, with BOTH forms of the criterion computed and required to
                            agree (the integrity rung).
  `verify_*`                the four certificates re-checked FROM THE RETURNED RECORD ALONE —
                            the integrity rung as callables a gate can hand a forged record
                            (§7.82: a gate can only certify a check it can feed).

THE POINTER TO [A-6] (a pointer only — nothing is wired). Corollary 2.2's conclusion is that
guard equivalence is a STRONG PARTIAL CONGRUENCE: its domains are saturated and its values are
representative-independent. Those are, word for word, clauses (2.2) and (2.3) of Definition 2.1
in `atlas/axis_congruence.py`'s note ([A-6], AXIS_RELATIVE_LEDGER_QUOTIENTS_…), so the atom
partition this drawer computes is a candidate SEED for that drawer's `core`/`is_congruence` on
the one-sort unary reduct. The two modules share no code and no import in that direction by
design; the join is a fact about the mathematics, and turning it into a gate cell (the shape the
crystallize/[A-6] agreement cell already has) is a separate, later move.

THE IMPORT (the toolbox-is-the-locus discipline: lift, never copy). Theorem 7.1's proof is one
line — "the pair-space finite-cover criterion applied after restricting the allowed pair relation
to K_φ" — and that criterion is ALREADY SHIPPED, in `atlas/basis.py`, as the set-cover face of
the signature-density theorem. This drawer therefore imports it rather than re-deriving it:

  * Theorem 2.1 item 1 and Theorem 3.1's per-atom value separators go through the PUBLIC
    `basis.minimal_separating`, whose universe (the pairs the full declared family separates) is
    exactly the universe those two statements need.
  * Theorem 7.1 needs the SAME cover core on a DIFFERENT universe: the pairs are restricted to
    K_φ before covering (7.5), and `minimal_separating` builds its universe from the meet of the
    supplied family over the complete pair set, which would demand cover of the cross-fiber pairs
    (7.5) explicitly excludes. The restricted instantiation therefore imports `basis`'s cover
    core `_min_cover`/`_prune`/`_private` directly and hands it the φ-restricted universe. Same
    machinery, one universe apart; no line of it is copied.
  * `_min_cover`'s own INTEGRITY halt (a family that does not cover the universe it defines) is
    unreachable from here for the same reason basis.py records for itself: this drawer computes
    ∼_mix from the FULL declared roster, so the full roster covers K_φ ∖ ∼_mix by construction.
    When a caller supplies a PROPER candidate pool the residual is pre-checked HERE and answered
    with the semantic verdict `MIXED_POOL_INCOMPLETE` — an "exactly when" criterion whose
    negative side is unreachable has no content, and a failing pool is a mathematical fact about
    the pool, not an instrument fault.

THE DECLARED REDUCT (TRANSCRIBED CANDIDATE — the §7.69 instantiation clause this drawer owes. No
MECHANICS statement licenses it; it is stated here to be paid upstream, and it is NOT adopted,
requested, or certified by this module). *Theorem 2.1, Corollary 2.2, the finite half of Theorem
3.1, and Theorem 7.1 survive restriction of the control-sort set C to a finite explicitly
enumerated roster, of every realized carrier X_c to a finite explicitly enumerated set, of every
protected context-predicate family P_c (1.1) to a finite explicitly enumerated roster of subsets
of X_c, of the primitive typed partial operations (1.5) to a finite roster each supplied with its
explicitly enumerated domain D_a, and of the value algebras R_{c,α} (3.1) to finite rosters of
total observations valued in exact arithmetic (ℤ, ℚ, and finite tuples/strings over them). On
that reduct B_c = Bool(P_c) is finite by construction, every quantifier over B_c or B_d is
discharged by ENUMERATION rather than by a completeness theorem, and Theorem 7.1's pair-space
criterion is a finite set cover.*

WHAT THE REDUCT COSTS, NAMED (the honest half of the clause — the restriction is conservative for
the CONCLUSIONS and destructive for one HYPOTHESIS, and a consumer must be able to tell which):

  * §2/§3's own hypotheses are already finiteness hypotheses — §2 opens "Assume in this section
    that the sort set `C` is finite", Theorem 2.1's four items are each a finiteness statement,
    and §3's hypothesis 3 requires "the primitive alphabet, protected outcome roster, and scalar
    output roster are finite". For those statements the reduct INSTANTIATES rather than weakens:
    the conclusions hold on the reduct because the hypotheses hold on the reduct.
  * BUT Theorem 2.1 IS AN EQUIVALENCE, and on a finite carrier with a finite raw roster ALL FOUR
    of its items hold automatically. This module therefore does NOT certify the equivalence; it
    certifies that the four items' constructions, computed by four independent routes, produce
    ONE object with the stated cardinality relations. The equivalence's content lives exactly
    where the reduct is silent — an infinite carrier or an infinite raw family — and the note's
    own §11 nonclaim ("that a finite primitive grammar has a finite semantic guard algebra")
    is what forbids recovering it from finite data.
  * §3's Noetherian mechanism is likewise NOT realized. The doubled algebra (3.3) and the
    diagonal-difference theorem select finitely many observations with the same value fibers; on
    a finite carrier that CONCLUSION is reached by finite enumeration instead, through the
    shipped set cover. What this drawer executes is §3's assembly (a guard separator plus a value
    separator per atom) and its conclusion; the Noetherian argument that supplies the value
    separators on an infinite atom is outside the reduct.
  * Theorem 3.1's semialgebraic clause and its terminal/coarsest semialgebraic quotient are
    OUTSIDE the reduct entirely (no semialgebraic object is declared anywhere in this module).

OUTSIDE THE REDUCT, BY CHARTER (§4, §5, §6, §7's pro-object, §8, §10, §12 — named so the boundary
is a roster and not an impression). The Stone space Stone(B_c) = Ult(B_c) (4.1) and its clopen
basis (4.2); the evaluation η_c (4.3) and Theorem 4.1's density/realizability/ghost
classification; §5's finite shells, the prodiscrete uniformity, the Hausdorff completion and the
inverse-limit homeomorphism (5.4); §6's typed partial Stone descent S(g_a) (6.3)–(6.6); §7's
fiberwise pro-object (7.7)–(7.10), mixed ghosts, and the (7.11) second obligation; §8's four
controls (all four have INFINITE carriers — (0,∞), ℝ, {0,1}^ℕ — and none of them is planted by
this drawer's gate, which plants finite ANALOGUES and says so); §9's characterization of
Noetherian Boolean rings (cited, not certified; only its finite consequence, the orthogonal atom
idempotent decomposition (9.1)/(9.2), is executed); §10's CHIDI/Topological-Programming bridge;
§12's four next boundaries.

NONCLAIMS (the note's §11, carried verbatim in substance, plus this module's own; each is a
permanent scope ceiling, not a debt). This drawer does not claim: that a finite primitive grammar
has a finite semantic guard algebra; that an infinite guard algebra forces ghosts; that an
infinite guard algebra forces infinite mixed point state; that dense realized evaluation is
surjective; that a Stone ghost is a physical, reachable, productive or admissible state; that a
continuous guard action extends value dynamics to ghosts; that guard descent alone makes the
value law representative-independent even on the realized mixed quotient ((7.11) is a SEPARATE
obligation and is not computed here); that finite mixed point separation finitely generates the
guard topology or Boolean algebra; that no ghost implies finite stabilization; that a finite atom
partition exists without extensional Boolean finiteness; that partial domains descend if domain
predicates or pullbacks are omitted (this is the §2 counterexample the gate plants as a permanent
RED); that one fixed finite stratification contains arbitrary moving event, denominator or
refusal boundaries; that Boolean/Stone exact tests model one-way ordered capability growth (the
upper Sierpinski REFUSAL → LIVE doctrine is a DIFFERENT doctrine, §10's last paragraph, not a
failed Stone theorem); that state completion closes path, parent, provenance, recovery,
maximal-time or higher-coherence cells; an effective bound or decision procedure for guard-algebra
stabilization; or a theorem for changing carriers without supplied bonding coherence. THIS
MODULE'S OWN: the assembled Theorem 3.1 separator is FINITE and ADMITTED, never claimed MINIMUM
(the note claims finiteness; minimality is asserted only for the per-atom and per-sort covers,
and only on `basis`'s exact branch); Theorem 7.1's minimum is certified only when the cover ran
on that exact branch, and the record says which; §3's hypothesis 2 — that every legal atomwise
primitive map g_a : A_{c,α} → A_{d,γ} PULLS R_{d,γ} INTO R_{c,α} (3.2) — is a DECLARATION
OBLIGATION on the caller's value rosters that `stratified_separator` does not verify, so a
presentation violating it gets a separator for the law it declared and no statement about the
law it meant; and (7.11), the descent of the VALUE law on the realized mixed quotient, is a
separate obligation the note states and this module does not compute. Exact discrete arithmetic only — ints,
Fractions, strings, tuples and frozensets; no floats anywhere, no model, no forward.

REFUSALS (atlas/refusal.py owns the taxonomy). Malformed input is declined at the META-LEVEL rung
— `GuardPresentationRefusal`, `EmptyGuardPresentationRefusal`, `GuardRosterRefusal`,
`ValuationRefusal`, `EnumerationBudgetRefusal` — each with a registered machine-readable code.
The identities this MODULE asserts about ITS OWN OUTPUT ride the INTEGRITY rung (§7.75) as
`GuardAtomsIntegrityError`. Semantic dispositions — pullback closure present or absent, a
polynomial separator already complete or needing guards, a candidate pool that fails (7.5) — are
VALUES in the returned records drawn from the declared constant vocabularies below, never
exceptions (§7.72's two columns kept apart). §7.80's inhabitation law is applied at every
universally quantified verdict: an empty sort roster and an empty carrier are refused, because
every clause of Theorem 2.1 is vacuously satisfied on them. An EMPTY PREDICATE ROSTER is NOT
refused — Bool(∅) = {∅, X_c} is a genuine two-element algebra with one atom, the verdicts about
it are inhabited rather than vacuous, and it is exactly the note's own §2 counterexample carrier
(the indiscrete partition that cannot carry an operation with exact domain {0}); a drawer that
refused it could not plant the counterexample. Nothing here rides `assert`; the taxonomy is
identical under `python -O`.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Tuple

from .basis import _min_cover, _private, _prune, minimal_separating
from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- Theorem 2.1's four items, named so a verdict cites the item it answers ---------------------

ITEM_FINITE_SUBROSTER = "2.1(1)"   # finitely many raw predicates with the full membership kernel
ITEM_FINITE_ALGEBRA = "2.1(2)"     # B_c is finite
ITEM_ATOM_PARTITION = "2.1(3)"     # the nonempty atoms partition X_c, common to every predicate
ITEM_FINITE_QUOTIENT = "2.1(4)"    # the global typed guard quotient (2.1) is finite
ITEMS: Tuple[str, ...] = (ITEM_FINITE_SUBROSTER, ITEM_FINITE_ALGEBRA,
                          ITEM_ATOM_PARTITION, ITEM_FINITE_QUOTIENT)

# ---- Corollary 2.2's SEMANTIC verdicts (values in this drawer's codomain, never exceptions) -----

AUTOMATON_DESCENDS = "AUTOMATON_DESCENDS"   # (1.6) holds; the typed partial automaton is returned
AUTOMATON_BLOCKED = "AUTOMATON_BLOCKED"     # (1.6) fails; the straddling witness is returned
AUTOMATON_VERDICTS: Tuple[str, ...] = (AUTOMATON_DESCENDS, AUTOMATON_BLOCKED)

BLOCK_DOMAIN_NOT_BOOLEAN = "domain_not_boolean"      # D_a not-in B_c: an atom straddles D_a
BLOCK_PULLBACK_NOT_BOOLEAN = "pullback_not_boolean"  # g_a^{-1}(U) not-in B_c for some U in B_d
BLOCK_KINDS: Tuple[str, ...] = (BLOCK_DOMAIN_NOT_BOOLEAN, BLOCK_PULLBACK_NOT_BOOLEAN)

# ---- Theorem 7.1's SEMANTIC verdicts -------------------------------------------------------------

MIXED_VACUOUS = "MIXED_VACUOUS"                    # the carrier has no off-diagonal pair at all
MIXED_PHI_COMPLETE = "MIXED_PHI_COMPLETE"          # K_phi \ ~mix is empty: (7.5) holds with m = 0
MIXED_GUARDS_REQUIRED = "MIXED_GUARDS_REQUIRED"    # a nonempty minimal completion is returned
MIXED_POOL_INCOMPLETE = "MIXED_POOL_INCOMPLETE"    # the candidate pool FAILS (7.5); witnesses given
MIXED_VERDICTS: Tuple[str, ...] = (MIXED_VACUOUS, MIXED_PHI_COMPLETE,
                                   MIXED_GUARDS_REQUIRED, MIXED_POOL_INCOMPLETE)

# ---- the enumeration routes a CARDINALITY selects (§7.83: the guard belongs at the count) --------

ROUTE_ATOM_UNIONS = "atom_unions"       # B_c as the 2^{|Q_c|} unions of atoms (Thm 2.1 item 3)
ROUTE_BOOLEAN_CLOSURE = "boolean_closure"  # B_c as the literal closure of P_c (1.2) — independent
ROUTE_COUNTED = "counted"               # |B_c| = 2^{|Q_c|} by (2.2), no element enumerated
ALGEBRA_ROUTES: Tuple[str, ...] = (ROUTE_ATOM_UNIONS, ROUTE_BOOLEAN_CLOSURE, ROUTE_COUNTED)

ATOM_UNION_LIMIT = 12        # 2^12 = 4096 unions: cheap
CLOSURE_ATOM_LIMIT = 8       # the independent closure route is quadratic in |B_c| = 2^{|Q_c|}
BRUTE_MINIMUM_LIMIT = 14     # subsets searched when re-proving a cover minimum independently

# ---- exact arithmetic: the declared value types (no floats anywhere) -----------------------------

EXACT_SCALARS: Tuple[type, ...] = (int, Fraction, str, bytes)   # bool is an int subclass


# ---- the meta-level rung: malformed input, declined ----------------------------------------------

class GuardPresentationRefusal(AtlasRefusal):
    """The declared reduct is not a complete finite typed guard presentation: a carrier with
    repeats, a context predicate that is not a subset of its carrier, an operation naming an
    undeclared sort, a domain key outside the source carrier, a value outside the target carrier,
    or two operations claiming one name (§7.71 at the operation-name grain — a blocked-closure
    witness NAMES its operation, so a duplicated name makes the witness unreadable)."""
    code = "GUARD_ATOMS_PRESENTATION"


class EmptyGuardPresentationRefusal(EmptyPresentationRefusal):
    """An empty sort roster or an empty realized carrier X_c. Not a small instance of the problem
    — the ABSENCE of a presentation, on which every item of Theorem 2.1 is vacuously satisfied
    (§7.80: the atoms of the empty carrier form a finite partition of it, the algebra is finite,
    and the quotient is finite, all off nothing at all). The EMPTY PREDICATE ROSTER is a different
    thing and is legal: Bool(∅) = {∅, X_c} is a genuine two-element algebra with exactly one
    atom, and it is the note's own §2 counterexample carrier."""
    code = "GUARD_ATOMS_EMPTY_PRESENTATION"


class GuardRosterRefusal(AtlasRefusal):
    """A by-name lookup into a declared roster named something the roster does not hold, or named
    it twice (§7.86: a consumer can only be hardened if its requirements are objects — every
    by-name lookup declares its required subset and validates membership at entry). Covers the
    sort roster, the per-sort context-predicate roster P_c, the operation roster, and the value
    observation roster."""
    code = "GUARD_ATOMS_ROSTER"


class ValuationRefusal(AtlasRefusal):
    """A declared value is outside the exact-arithmetic reduct (a float, a complex, a Decimal, or
    any object outside ℤ/ℚ/str/bytes and finite tuples/frozensets over them), or a value
    observation is not TOTAL on its carrier. §3's observations are functions on the atom, and the
    note's separation statements are EQUALITIES of value fibers — a float equality is not an
    equality of values, it is an equality of roundings, so the type is refused at entry rather
    than compared later."""
    code = "GUARD_ATOMS_VALUATION"


class EnumerationBudgetRefusal(AtlasRefusal):
    """An enumeration outside the declared budget was requested: the 2^{|Q_c|} elements of B_c
    above `ATOM_UNION_LIMIT`, the quadratic Boolean-closure route above `CLOSURE_ATOM_LIMIT`, or
    an independent minimum-cover search above `BRUTE_MINIMUM_LIMIT` signatures. |B_c| itself is
    ALWAYS exact — (2.2) gives it as 2^{|Q_c|} without enumerating anything — so this refusal
    never blocks a cardinality, only a listing. The theorems are finite, not cheap."""
    code = "GUARD_ATOMS_ENUMERATION"


# ---- the integrity rung: this module's own certified identities, failing at runtime --------------

class GuardAtomsIntegrityError(AtlasIntegrityError):
    """A certified identity of THIS module failed on well-formed input (§7.75): the returned atoms
    do not partition the carrier or are not common to every context predicate (Thm 2.1 item 3);
    |B_c| is not 2^{|Q_c|} (2.2), or the two enumeration routes disagree; a returned separating
    subroster does not reproduce the full membership kernel (item 1); a descending automaton is
    not deterministic, domain-saturated or representative-independent (Cor 2.2), or the atom-level
    closure test disagrees with the literal enumeration over B_d; an assembled Theorem 3.1
    separator does not recover the complete law's kernel; or Theorem 7.1's cover form (7.5) and
    saturation form (7.6) disagree. Each is a residual that must be zero, so a breach is the
    instrument reading wrong — not a disposition of the input and not a mathematical no-go."""
    code = "GUARD_ATOMS_INTEGRITY"


# ---- exact-value plumbing ------------------------------------------------------------------------

def require_exact(value: Any, where: str) -> None:
    """The exact-arithmetic guard, PARAMETERIZED (never a module-level assertion) so a gate can
    feed it poison and read the typed refusal — §7.82's callable-guard rule."""
    stack: List[Any] = [value]
    seen = 0
    while stack:
        item = stack.pop()
        seen += 1
        if seen > 4096:
            raise ValuationRefusal(
                f"the value declared at {where} nests deeper than the exact-value budget allows",
                where=where)
        if isinstance(item, bool) or isinstance(item, EXACT_SCALARS):
            continue
        if isinstance(item, (tuple, frozenset)):
            stack.extend(item)
            continue
        raise ValuationRefusal(
            f"the value {item!r} declared at {where} has type {type(item).__name__}, which is "
            "outside the exact-arithmetic reduct (int, Fraction, str, bytes, and finite "
            "tuples/frozensets over them) -- a float equality is an equality of roundings, not "
            "of values", where=where, offending_type=type(item).__name__)


def _pos(carrier: Tuple[Any, ...]) -> Dict[Any, int]:
    return {x: i for i, x in enumerate(carrier)}


def _pair_key(pos: Dict[Any, int]):
    def key(pair: FrozenSet) -> Tuple[int, ...]:
        return tuple(sorted(pos[x] for x in pair))
    return key


def _off_diagonal(carrier: Tuple[Any, ...]) -> Tuple[FrozenSet, ...]:
    return tuple(frozenset((carrier[i], carrier[j]))
                 for i in range(len(carrier)) for j in range(i + 1, len(carrier)))


def _classes(carrier: Tuple[Any, ...], label: Dict[Any, Any]) -> Tuple[Tuple[FrozenSet, ...],
                                                                      Tuple[Any, ...]]:
    """Group a carrier by a label map, in canonical order (the first carrier position at which
    each label appears). Returns the blocks and the parallel roster of labels."""
    index: Dict[Any, int] = {}
    groups: List[List[Any]] = []
    labels: List[Any] = []
    for x in carrier:
        key = label[x]
        if key not in index:
            index[key] = len(groups)
            groups.append([])
            labels.append(key)
        groups[index[key]].append(x)
    return tuple(frozenset(g) for g in groups), tuple(labels)


def _splits(label: Dict[Any, Any], pair: FrozenSet) -> bool:
    x, y = tuple(pair)
    return label[x] != label[y]


# ---- the declared reduct (§1) ---------------------------------------------------------------------

@dataclass(frozen=True)
class GuardOperation:
    """One primitive typed partial operation g_a : D_a ⊆ X_c → X_d (1.5).

    `table` IS the operation together with its exact domain: its KEYS are the explicitly
    enumerated D_a. Nothing is totalized — the note is explicit that typed partial maps are the
    native formulation (§6, last paragraph), and that totalizing into a coproduct with REFUSE /
    STOP / INVALID tags keeps the outcomes distinct only when the singleton tag predicates are
    admitted in the TARGET algebra or the tags occupy distinct protected sorts (§2, Cor 2.2's
    closing paragraph)."""
    name: str
    source: str
    target: str
    table: Dict[Any, Any]

    @property
    def domain(self) -> FrozenSet:
        """D_a, as a set."""
        return frozenset(self.table)


@dataclass(frozen=True)
class GuardPresentation:
    """The declared finite reduct: the finite control-sort set C with its realized carriers X_c,
    the finite raw context-predicate family P_c (1.1) per sort, and the finite roster of primitive
    typed partial operations (1.5). Build it through `presentation(...)`, which validates; the
    dataclass itself is a record."""
    carriers: Dict[str, Tuple[Any, ...]]
    predicates: Dict[str, Dict[str, FrozenSet]]
    operations: Tuple[GuardOperation, ...]

    @property
    def sorts(self) -> Tuple[str, ...]:
        return tuple(self.carriers)

    def predicate_names(self, sort: str) -> Tuple[str, ...]:
        return tuple(self.predicates[sort])

    def operations_from(self, sort: str) -> Tuple[GuardOperation, ...]:
        return tuple(op for op in self.operations if op.source == sort)


def presentation(carriers: Mapping[str, Iterable[Any]],
                 predicates: Optional[Mapping[str, Mapping[str, Iterable[Any]]]] = None,
                 operations: Iterable[GuardOperation] = ()) -> GuardPresentation:
    """Build and VALIDATE a declared reduct. Parameterized (never an import-time assertion) so a
    gate can feed it poison and read the typed refusal — §7.82's callable-guard rule."""
    carrier_map = {s: tuple(xs) for s, xs in carriers.items()}
    raw = dict(predicates or {})
    pred_map: Dict[str, Dict[str, FrozenSet]] = {}
    for sort in carrier_map:
        pred_map[sort] = {name: frozenset(members)
                          for name, members in dict(raw.get(sort, {})).items()}
    stray_pred_sorts = tuple(sorted(s for s in raw if s not in carrier_map))
    pres = GuardPresentation(carriers=carrier_map, predicates=pred_map,
                             operations=tuple(operations))
    if stray_pred_sorts:
        raise GuardRosterRefusal(
            f"context predicates were declared for sort(s) {stray_pred_sorts}, which are not in "
            "the declared sort roster", undeclared_sorts=stray_pred_sorts,
            declared_sorts=pres.sorts)
    require_presentation(pres)
    return pres


def require_presentation(pres: GuardPresentation) -> None:
    """Every clause of the declared reduct, as EXPLICIT raises (§4 ruling 5; identical under
    `python -O`). Parameterized so a gate can feed it a forged presentation (§7.82)."""
    if not pres.carriers:
        raise EmptyGuardPresentationRefusal(
            "the control-sort roster C is empty -- there is no guard presentation to atomize, and "
            "the global typed guard quotient (2.1) would be a finite empty disjoint union",
            sorts=())
    empty = tuple(s for s, xs in pres.carriers.items() if not xs)
    if empty:
        raise EmptyGuardPresentationRefusal(
            f"realized carrier(s) {empty} are empty -- an uninhabited carrier satisfies every "
            "item of Thm 2.1 vacuously (SS7.80), and Bool of the empty carrier reports one atom "
            "that no point inhabits", empty_sorts=empty)
    for sort, xs in pres.carriers.items():
        if not isinstance(sort, str) or not sort:
            raise GuardPresentationRefusal(f"a control sort carries a non-string name {sort!r}")
        try:
            distinct = len(set(xs))
        except TypeError as exc:
            raise GuardPresentationRefusal(
                f"carrier {sort!r} contains an unhashable element -- the declared reduct "
                "enumerates its carriers, and a point must be usable as a table key",
                sort=sort) from exc
        if distinct != len(xs):
            raise GuardPresentationRefusal(
                f"carrier {sort!r} repeats a point -- an explicitly enumerated carrier is a "
                "roster, not a multiset", sort=sort, declared=len(xs), distinct=distinct)
        for x in xs:
            require_exact(x, f"carrier {sort!r}")
    if tuple(pres.predicates) != pres.sorts:
        raise GuardRosterRefusal(
            f"the predicate roster's sorts {tuple(pres.predicates)} do not match the declared "
            f"sort roster {pres.sorts} -- every sort carries a (possibly empty) family P_c",
            predicate_sorts=tuple(pres.predicates), declared_sorts=pres.sorts)
    for sort, family in pres.predicates.items():
        carrier_set = frozenset(pres.carriers[sort])
        for name, members in family.items():
            if not isinstance(name, str) or not name:
                raise GuardPresentationRefusal(
                    f"sort {sort!r} declares a context predicate under the non-string name "
                    f"{name!r}", sort=sort)
            outside = tuple(sorted(map(repr, members - carrier_set)))
            if outside:
                raise GuardPresentationRefusal(
                    f"context predicate {name!r} of sort {sort!r} names point(s) {outside} "
                    "outside its realized carrier -- (1.1) declares P_c inside the powerset of "
                    "X_c", sort=sort, predicate=name, outside=outside)
    names: Dict[str, str] = {}
    for op in pres.operations:
        if not isinstance(op.name, str) or not op.name:
            raise GuardPresentationRefusal(f"an operation carries a non-string name {op.name!r}")
        if op.name in names:
            raise GuardPresentationRefusal(
                f"operation name {op.name!r} is claimed twice (sources {names[op.name]!r} and "
                f"{op.source!r}) -- a blocked-closure witness names its operation, so a name is "
                "registered once (SS7.71)", operation=op.name,
                sources_claiming=(names[op.name], op.source))
        names[op.name] = op.source
        for role, sort in (("source", op.source), ("target", op.target)):
            if sort not in pres.carriers:
                raise GuardRosterRefusal(
                    f"operation {op.name!r} names undeclared {role} sort {sort!r}",
                    operation=op.name, undeclared_sort=sort, declared_sorts=pres.sorts)
        source_set = frozenset(pres.carriers[op.source])
        target_set = frozenset(pres.carriers[op.target])
        for key, value in op.table.items():
            if key not in source_set:
                raise GuardPresentationRefusal(
                    f"operation {op.name!r} has domain point {key!r} outside its source carrier "
                    f"{op.source!r} -- D_a is a subset of X_c (1.5)",
                    operation=op.name, point=key, sort=op.source)
            if value not in target_set:
                raise GuardPresentationRefusal(
                    f"operation {op.name!r} sends {key!r} to {value!r}, outside its target "
                    f"carrier {op.target!r}", operation=op.name, point=key, value=value,
                    sort=op.target)


def require_sort(pres: GuardPresentation, sort: str) -> str:
    """A by-name lookup into the declared sort roster, validated at entry (§7.86)."""
    require_presentation(pres)
    if sort not in pres.carriers:
        raise GuardRosterRefusal(
            f"sort {sort!r} is not in the declared control-sort roster",
            requested=sort, declared_sorts=pres.sorts)
    return sort


def require_predicate_names(pres: GuardPresentation, sort: str,
                            names: Optional[Sequence[str]]) -> Tuple[str, ...]:
    """A by-name lookup into the declared context-predicate roster P_c, validated at entry
    (§7.86). `None` means the COMPLETE declared roster -- the note's "admitted guards"."""
    require_sort(pres, sort)
    declared = pres.predicate_names(sort)
    if names is None:
        return declared
    chosen = tuple(names)
    if len(set(chosen)) != len(chosen):
        raise GuardRosterRefusal(
            f"the requested guard roster {chosen} repeats a name -- a roster is a set of admitted "
            "guards, and a repeat would double-count a rectangle in (7.5)",
            sort=sort, requested=chosen)
    undeclared = tuple(n for n in chosen if n not in declared)
    if undeclared:
        raise GuardRosterRefusal(
            f"guard name(s) {undeclared} are not in the declared roster P_c of sort {sort!r}",
            sort=sort, requested=chosen, undeclared=undeclared, declared=declared)
    return chosen


def require_enumerable(n_atoms: int, limit: int, route: str) -> None:
    """The §7.83 guard AT THE COUNT: |Q_c| selects whether a route enumerates or only counts, so
    the budget check is a parameterized function of that count, never a module-level constant read
    at a call site. |B_c| is exact either way -- (2.2) gives it without enumeration."""
    if route not in ALGEBRA_ROUTES:
        raise GuardRosterRefusal(
            f"enumeration route {route!r} is not one of the declared routes {ALGEBRA_ROUTES}",
            requested=route, declared=ALGEBRA_ROUTES)
    if n_atoms > limit:
        raise EnumerationBudgetRefusal(
            f"the {route} route was requested on {n_atoms} atoms, i.e. 2^{n_atoms} elements of "
            f"B_c, above the declared budget of {limit} atoms -- |B_c| itself is exact by (2.2) "
            "without enumerating anything; ask for the count, or raise the budget deliberately",
            route=route, n_atoms=n_atoms, budget=limit)


# ---- §1: guard equivalence (1.3) and the guard quotient (1.4) --------------------------------------

@dataclass(frozen=True)
class GuardQuotient:
    """Q_c^guard (1.4) — X_c modulo guard equivalence (1.3) — returned as the ordered roster of
    NONEMPTY BOOLEAN ATOMS. Theorem 2.1's closing sentence identifies the two ("the guard classes
    are exactly the nonempty Boolean atoms"), so one computed object answers items 3 and 4.

    `profiles` is the parallel roster of defining membership profiles over the RAW family P_c in
    declared order: comparing the raw family suffices because Boolean operations preserve equality
    of membership profiles (§1, after (1.3)). `collapsed` records the EXTENSIONAL quotient the
    note calls load-bearing (§1.2): two syntactically distinct predicate names denoting the same
    subset are one element of B_c, and the atom roster cannot see the difference."""
    sort: str
    carrier: Tuple[Any, ...]
    predicate_names: Tuple[str, ...]
    atoms: Tuple[FrozenSet, ...]
    profiles: Tuple[Tuple[bool, ...], ...]
    collapsed: Tuple[Tuple[str, ...], ...]

    @property
    def size(self) -> int:
        """|Q_c^guard|."""
        return len(self.atoms)

    def index_of(self, x: Any) -> int:
        for i, atom in enumerate(self.atoms):
            if x in atom:
                return i
        raise GuardRosterRefusal(
            f"{x!r} is not a point of carrier {self.sort!r}", sort=self.sort, point=x)

    def atom_of(self, x: Any) -> FrozenSet:
        return self.atoms[self.index_of(x)]

    def is_boolean(self, subset: Iterable[Any]) -> bool:
        """Membership in B_c: on the declared reduct a subset lies in B_c exactly when it is a
        union of atoms (Thm 2.1 item 3 read as a test).

        ONE IMPLEMENTATION, DELIBERATELY (the s66 falsifier sweep's finding). This delegates to
        `straddler` rather than repeating its loop. Applied to a DECLARED predicate the test is
        structurally vacuous — the atoms ARE the profile classes, so every declared predicate is
        a union of atoms by construction — and a second copy of the loop, only ever called where
        it cannot fail, is a copy that no gate can redden. The test has real content exactly where
        the note applies it: to sets that are NOT declared predicates, i.e. D_a and the preimages
        g_a^{-1}(U) of (1.6)."""
        target = frozenset(subset)
        return target <= frozenset(self.carrier) and self.straddler(target) is None

    def straddler(self, subset: Iterable[Any]) -> Optional[Tuple[Any, Any, int]]:
        """The witness that a subset is NOT a union of atoms: two points of ONE atom on opposite
        sides, with the atom's index, both taken in declared carrier order so the witness is
        canonical. `None` exactly when the subset is a union of atoms."""
        target = frozenset(subset)
        for i, atom in enumerate(self.atoms):
            inside = tuple(x for x in self.carrier if x in atom and x in target)
            outside = tuple(x for x in self.carrier if x in atom and x not in target)
            if inside and outside:
                return inside[0], outside[0], i
        return None


def guard_quotient(pres: GuardPresentation, sort: str) -> GuardQuotient:
    """Q_c^guard (1.4) as the atom roster. Guard equivalence (1.3) is decided on the RAW family
    P_c, which the note licenses: "it is enough to compare the raw family P_c, because Boolean
    operations preserve equality of membership profiles" (§1, after (1.3))."""
    require_sort(pres, sort)
    carrier = pres.carriers[sort]
    family = pres.predicates[sort]
    names = tuple(family)
    label = {x: tuple(x in family[n] for n in names) for x in carrier}
    atoms, profiles = _classes(carrier, label)
    by_subset: Dict[FrozenSet, List[str]] = {}
    for name in names:
        by_subset.setdefault(family[name], []).append(name)
    collapsed = tuple(tuple(group) for group in by_subset.values() if len(group) > 1)
    return GuardQuotient(sort=sort, carrier=carrier, predicate_names=names, atoms=atoms,
                         profiles=profiles, collapsed=collapsed)


# ---- §1/§2: the semantic Boolean algebra B_c (1.2) and its cardinality (2.2) ------------------------

@dataclass(frozen=True)
class GuardAlgebra:
    """B_c = Bool(P_c) (1.2) with |B_c| = 2^{|Q_c|} (2.2). `cardinality` is EXACT whatever route
    ran; `elements` is present only when a route enumerated them, and `route` says which — the
    convention rides as a typed field of the object it governs (§7.74), never as prose a consumer
    has to reconstruct."""
    sort: str
    n_atoms: int
    cardinality: int
    route: str
    elements: Optional[Tuple[FrozenSet, ...]]
    generators_are_elements: bool


def _atom_union_elements(quotient: GuardQuotient) -> Tuple[FrozenSet, ...]:
    """Every union of atoms — the 2^{|Q_c|} elements (2.2) predicts, in canonical bitmask order."""
    atoms = quotient.atoms
    out: List[FrozenSet] = []
    for mask in range(1 << len(atoms)):
        acc: FrozenSet = frozenset()
        for i, atom in enumerate(atoms):
            if mask >> i & 1:
                acc = acc | atom
        out.append(acc)
    return tuple(out)


def _boolean_closure_elements(carrier: Tuple[Any, ...],
                              generators: Sequence[FrozenSet]) -> Tuple[FrozenSet, ...]:
    """B_c by LITERAL closure of the raw family under complement, intersection and union (1.2) —
    the route that never mentions atoms, so it is an independent second computation of the same
    finite object."""
    full = frozenset(carrier)
    elements: set = set()
    queue: List[FrozenSet] = [frozenset(), full] + [frozenset(g) for g in generators]
    while queue:
        item = queue.pop()
        if item in elements:
            continue
        elements.add(item)
        fresh = [full - item]
        for other in elements:
            fresh.append(item & other)
            fresh.append(item | other)
        for candidate in fresh:
            if candidate not in elements:
                queue.append(candidate)
    order = _pos(carrier)
    return tuple(sorted(elements, key=lambda s: (len(s), tuple(sorted(order[x] for x in s)))))


def boolean_algebra(pres: GuardPresentation, sort: str, *,
                    route: str = ROUTE_ATOM_UNIONS) -> GuardAlgebra:
    """B_c (1.2) with its exact cardinality (2.2). Three declared routes: `ROUTE_COUNTED` reports
    2^{|Q_c|} without enumerating anything, `ROUTE_ATOM_UNIONS` lists the unions of atoms, and
    `ROUTE_BOOLEAN_CLOSURE` lists the literal closure of the raw family — the last two are
    INDEPENDENT computations of one finite object and `verify_crystal` ties them."""
    quotient = guard_quotient(pres, sort)
    n = quotient.size
    cardinality = 1 << n
    if route == ROUTE_COUNTED:
        return GuardAlgebra(sort=sort, n_atoms=n, cardinality=cardinality, route=route,
                            elements=None, generators_are_elements=True)
    if route == ROUTE_ATOM_UNIONS:
        require_enumerable(n, ATOM_UNION_LIMIT, route)
        elements = _atom_union_elements(quotient)
    elif route == ROUTE_BOOLEAN_CLOSURE:
        require_enumerable(n, CLOSURE_ATOM_LIMIT, route)
        family = pres.predicates[sort]
        elements = _boolean_closure_elements(quotient.carrier,
                                             [family[name] for name in quotient.predicate_names])
    else:
        raise GuardRosterRefusal(
            f"enumeration route {route!r} is not one of the declared routes {ALGEBRA_ROUTES}",
            requested=route, declared=ALGEBRA_ROUTES)
    present = set(elements)
    family = pres.predicates[sort]
    generators_are_elements = all(family[name] in present for name in quotient.predicate_names)
    return GuardAlgebra(sort=sort, n_atoms=n, cardinality=cardinality, route=route,
                        elements=elements, generators_are_elements=generators_are_elements)


# ---- Theorem 2.1: the finite guard crystal ---------------------------------------------------------

@dataclass(frozen=True)
class SortCrystal:
    """Theorem 2.1 on ONE sort: the four items, each with the finite object its own route
    produced. `separating_roster` is item 1 — a finite subroster of P_c with the same membership
    kernel as the complete family — computed as the SET COVER `basis.minimal_separating` ships,
    with that module's private witnesses and its own breadth bound |Q_c| - 1 (SIGNATURE_BASIS_
    DENSITY Thm 3.1, NOT this note's Thm 3.1 — see the homonym note in `finite_guard_crystal`)."""
    sort: str
    n_predicates: int
    n_distinct_predicates: int
    atoms: Tuple[FrozenSet, ...]
    quotient_size: int
    algebra_size: int
    separating_roster: Tuple[str, ...]
    roster_bound: int
    roster_bound_met: bool
    private_witnesses: Dict[str, Tuple]
    cover_method: str
    predicates_are_atom_unions: bool
    collapsed: Tuple[Tuple[str, ...], ...]
    algebra_routes_tied: Optional[bool]
    items: Dict[str, bool]


@dataclass(frozen=True)
class FiniteGuardCrystal:
    """Theorem 2.1 across the finite control-sort set C, with the global typed guard quotient
    (2.1) Q^guard = ⊔_c Q_c^guard.

    SCOPE, CARRIED AS A FIELD (§7.74). `equivalence_is_automatic` is TRUE on this drawer's
    declared reduct and says so: with a finite carrier and a finite raw family all four items
    hold by construction, so what is certified is that FOUR INDEPENDENT ROUTES compute one object
    with the stated cardinality relations, not the equivalence itself. A consumer reading
    `equivalent=True` off this record must read this field beside it."""
    sorts: Tuple[str, ...]
    per_sort: Dict[str, SortCrystal]
    global_quotient_size: int
    global_algebra_sizes: Dict[str, int]
    equivalent: bool
    equivalence_is_automatic: bool
    items: Dict[str, bool]


def _guard_kernels(pres: GuardPresentation, sort: str,
                   names: Sequence[str]) -> Dict[str, List[FrozenSet]]:
    """Each context predicate as a KERNEL in `basis.py`'s sense: the partition {U, X ∖ U} with
    empty blocks dropped (a predicate equal to ∅ or to X_c is the one-block partition, which is
    a legal kernel that separates nothing)."""
    carrier_set = frozenset(pres.carriers[sort])
    out: Dict[str, List[FrozenSet]] = {}
    for name in names:
        inside = pres.predicates[sort][name]
        outside = carrier_set - inside
        out[name] = [b for b in (inside, outside) if b]
    return out


def finite_guard_crystal(pres: GuardPresentation, *,
                         tie_algebra_routes: bool = True) -> FiniteGuardCrystal:
    """Theorem 2.1's four items, computed by four routes and returned side by side:

      item 1  a finite subroster of P_c with the same membership kernel as the complete family,
              as the shipped SET COVER (`basis.minimal_separating` over the guard kernels);
      item 2  |B_c| = 2^{|Q_c|} (2.2);
      item 3  the nonempty atoms as a partition of X_c, COMMON to every context predicate (every
              declared predicate is a union of atoms);
      item 4  the finiteness of the global typed guard quotient (2.1).

    `tie_algebra_routes` runs `verify_algebra_routes` per sort where |Q_c| fits the quadratic
    closure budget, so item 2's evidence is the algebra EXHIBITED TWICE rather than the (2.2)
    arithmetic restated; the outcome rides as each row's `algebra_routes_tied`, `None` where the
    budget declined the route. It is a cardinality-selected path and is reported, never assumed
    (§7.74/§7.83).

    HOMONYM WARNING, recorded where it bites (§7.71's instrument). "Thm 3.1" names TWO different
    statements inside this one function: this note's Theorem 3.1 is finite stratified partial
    crystallization (see `stratified_separator`), while the bound `roster_bound` reports is
    SIGNATURE_BASIS_DENSITY's Theorem 3.1, the sharp state-basis bound s_σ ≤ k_σ − 1 that
    `basis.py` enforces on its own output. They are unrelated. The bound is basis.py's, and this
    module cites it as basis.py's."""
    require_presentation(pres)
    per_sort: Dict[str, SortCrystal] = {}
    items_global: Dict[str, bool] = {item: True for item in ITEMS}
    total_quotient = 0
    algebra_sizes: Dict[str, int] = {}
    for sort in pres.sorts:
        quotient = guard_quotient(pres, sort)
        names = quotient.predicate_names
        kernels = _guard_kernels(pres, sort, names)
        cover = minimal_separating(kernels, quotient.carrier, sigma=f"guard[{sort}]")
        family = pres.predicates[sort]
        unions = all(quotient.is_boolean(family[name]) for name in names)
        n_distinct = len({family[name] for name in names})
        algebra_size = 1 << quotient.size
        # item 2's evidence, not a restatement of its definition: when the two enumeration routes
        # fit the budget they are RUN and tied here, so `algebra_routes_tied` is the finite
        # algebra actually exhibited twice rather than the (2.2) arithmetic repeated.
        tied: Optional[bool] = None
        if tie_algebra_routes and quotient.size <= CLOSURE_ATOM_LIMIT:
            by_closure, by_atoms = verify_algebra_routes(pres, sort)
            tied = by_closure == by_atoms == algebra_size
        item_values = {
            ITEM_FINITE_SUBROSTER: bool(cover.recovers[f"guard[{sort}]"]),
            ITEM_FINITE_ALGEBRA: algebra_size >= 2 and (tied is not False),
            ITEM_ATOM_PARTITION: unions,
            ITEM_FINITE_QUOTIENT: quotient.size >= 1,
        }
        for item, value in item_values.items():
            items_global[item] = items_global[item] and value
        per_sort[sort] = SortCrystal(
            sort=sort, n_predicates=len(names), n_distinct_predicates=n_distinct,
            atoms=quotient.atoms, quotient_size=quotient.size, algebra_size=algebra_size,
            separating_roster=tuple(cover.basis), roster_bound=cover.bound,
            roster_bound_met=cover.bound_met,
            private_witnesses=dict(cover.private_witnesses), cover_method=cover.method,
            predicates_are_atom_unions=unions, collapsed=quotient.collapsed,
            algebra_routes_tied=tied, items=item_values)
        algebra_sizes[sort] = algebra_size
        total_quotient += quotient.size
    result = FiniteGuardCrystal(
        sorts=pres.sorts, per_sort=per_sort, global_quotient_size=total_quotient,
        global_algebra_sizes=algebra_sizes, equivalent=all(items_global.values()),
        equivalence_is_automatic=True, items=items_global)
    verify_crystal(pres, result)
    return result


def verify_crystal(pres: GuardPresentation, result: FiniteGuardCrystal) -> None:
    """Theorem 2.1's certificate, RE-CHECKED from the returned record alone — the integrity rung
    (§7.75) as a callable a gate can feed a forged record (§7.82). Six independent properties:

      (a) the atoms are nonempty, pairwise disjoint, and cover X_c exactly (item 3's partition);
      (b) every declared context predicate is a UNION of atoms — "common to every context
          predicate" is the load-bearing half of item 3, and it is what makes B_c ≅ P(Q_c);
      (c) the atoms are exactly the guard-equivalence classes (1.3) recomputed here from the raw
          membership profiles, so the record's roster is not merely SOME partition;
      (d) |B_c| = 2^{|Q_c|} (2.2);
      (e) the item-1 subroster REPRODUCES the full membership kernel — recomputed from the roster
          alone, independently of the cover that selected it;
      (f) the global quotient (2.1) is the sum of the per-sort quotients."""
    require_presentation(pres)
    require(tuple(result.per_sort) == pres.sorts and result.sorts == pres.sorts,
            GuardAtomsIntegrityError,
            "the crystal's sort roster is the declared control-sort set C (SS2's finiteness "
            "hypothesis)",
            f"record sorts {result.sorts} vs declared {pres.sorts}",
            record_sorts=result.sorts, declared_sorts=pres.sorts)
    total = 0
    for sort in pres.sorts:
        row = result.per_sort[sort]
        carrier = pres.carriers[sort]
        carrier_set = frozenset(carrier)
        seen: set = set()
        for atom in row.atoms:
            require(bool(atom), GuardAtomsIntegrityError,
                    "every returned atom is NONEMPTY (Thm 2.1 item 3: the NONZERO atoms form the "
                    "partition)", f"sort {sort!r} returned an empty atom", sort=sort)
            require(not (atom & frozenset(seen)), GuardAtomsIntegrityError,
                    "the atoms are pairwise disjoint (Thm 2.1 item 3)",
                    f"sort {sort!r} returned overlapping atoms", sort=sort)
            seen |= atom
        require(frozenset(seen) == carrier_set, GuardAtomsIntegrityError,
                "the atoms cover the realized carrier X_c exactly (Thm 2.1 item 3)",
                f"sort {sort!r} covers {len(seen)} of {len(carrier)} points",
                sort=sort, covered=len(seen), carrier_size=len(carrier))
        family = pres.predicates[sort]
        quotient = guard_quotient(pres, sort)
        for name in quotient.predicate_names:
            require(quotient.is_boolean(family[name]), GuardAtomsIntegrityError,
                    "every context predicate is a UNION of atoms -- the partition is COMMON to "
                    "every predicate (Thm 2.1 item 3)",
                    f"predicate {name!r} of sort {sort!r} straddles an atom",
                    sort=sort, predicate=name)
        require(tuple(row.atoms) == tuple(quotient.atoms), GuardAtomsIntegrityError,
                "the recorded atoms are the guard-equivalence classes (1.3) recomputed from the "
                "raw membership profiles, not merely some partition refining them",
                f"sort {sort!r} recorded {len(row.atoms)} atoms against {quotient.size} "
                "recomputed", sort=sort, recorded=len(row.atoms), recomputed=quotient.size)
        require(row.quotient_size == len(row.atoms)
                and row.algebra_size == (1 << row.quotient_size),
                GuardAtomsIntegrityError,
                "|B_c| = 2^|Q_c| (2.2)",
                f"sort {sort!r} records |B_c| = {row.algebra_size} for |Q_c| = "
                f"{row.quotient_size}", sort=sort, algebra_size=row.algebra_size,
                quotient_size=row.quotient_size)
        roster_label = {x: tuple(x in family[n] for n in row.separating_roster) for x in carrier}
        full_label = {x: tuple(x in family[n] for n in quotient.predicate_names) for x in carrier}
        roster_blocks, _ = _classes(carrier, roster_label)
        full_blocks, _ = _classes(carrier, full_label)
        require(set(roster_blocks) == set(full_blocks), GuardAtomsIntegrityError,
                "the item-1 subroster has the SAME MEMBERSHIP KERNEL as the complete family "
                "(Thm 2.1 item 1), recomputed here from the roster alone",
                f"sort {sort!r}: the roster {row.separating_roster} splits the carrier into "
                f"{len(roster_blocks)} classes against the family's {len(full_blocks)}",
                sort=sort, roster=row.separating_roster, roster_classes=len(roster_blocks),
                family_classes=len(full_blocks))
        require(len(row.separating_roster) <= row.roster_bound or row.quotient_size == 1,
                GuardAtomsIntegrityError,
                "the item-1 subroster respects basis.py's own breadth bound |Q_c| - 1 "
                "(SIGNATURE_BASIS_DENSITY Thm 3.1 -- NOT this note's Thm 3.1)",
                f"sort {sort!r} selected {len(row.separating_roster)} against bound "
                f"{row.roster_bound}", sort=sort, selected=len(row.separating_roster),
                bound=row.roster_bound)
        total += row.quotient_size
    require(result.global_quotient_size == total, GuardAtomsIntegrityError,
            "the global typed guard quotient (2.1) is the disjoint union of the per-sort "
            "quotients", f"recorded {result.global_quotient_size}, recomputed {total}",
            recorded=result.global_quotient_size, recomputed=total)
    require(result.equivalence_is_automatic is True, GuardAtomsIntegrityError,
            "the record states that Thm 2.1's equivalence is AUTOMATIC on the declared finite "
            "reduct -- what is certified is that four routes compute one object, never the "
            "equivalence itself",
            "the record claims the equivalence carries content on finite data")


def verify_algebra_routes(pres: GuardPresentation, sort: str) -> Tuple[int, int]:
    """THE TWO-ROUTE TIE for B_c: the atom-union enumeration and the LITERAL Boolean closure of
    the raw family (1.2) must produce the same finite set, and its size must be the (2.2) count
    2^{|Q_c|}. Two independent computations of one finite object; the residual is the
    verification. Returns (|B_c| by closure, |B_c| by atom unions)."""
    by_atoms = boolean_algebra(pres, sort, route=ROUTE_ATOM_UNIONS)
    by_closure = boolean_algebra(pres, sort, route=ROUTE_BOOLEAN_CLOSURE)
    require(set(by_atoms.elements or ()) == set(by_closure.elements or ()),
            GuardAtomsIntegrityError,
            "B_c by LITERAL Boolean closure of P_c (1.2) equals B_c as the unions of atoms "
            "(Thm 2.1 item 3) -- two independent routes to one finite object",
            f"sort {sort!r}: {len(by_closure.elements or ())} elements by closure against "
            f"{len(by_atoms.elements or ())} by atom unions",
            sort=sort, by_closure=len(by_closure.elements or ()),
            by_atoms=len(by_atoms.elements or ()))
    require(len(by_closure.elements or ()) == by_closure.cardinality
            == (1 << by_closure.n_atoms), GuardAtomsIntegrityError,
            "|B_c| = 2^|Q_c| (2.2), against the ENUMERATED closure",
            f"sort {sort!r}: {len(by_closure.elements or ())} elements for "
            f"{by_closure.n_atoms} atoms", sort=sort)
    require(by_closure.generators_are_elements and by_atoms.generators_are_elements,
            GuardAtomsIntegrityError,
            "every raw generator of P_c is an element of B_c (1.2: B_c is GENERATED by P_c)",
            f"sort {sort!r} lost a generator", sort=sort)
    return len(by_closure.elements or ()), len(by_atoms.elements or ())


# ---- Corollary 2.2: the atom automaton ---------------------------------------------------------

@dataclass(frozen=True)
class AtomTransition:
    """One row of the finite typed deterministic partial automaton Cor 2.2 puts on the guard
    quotient. `defined` is Cor 2.2's first bullet — since D_a is Boolean, an atom is either
    disjoint from D_a or contained in it, so definedness is an ATOM-LEVEL property. When defined,
    `target_atom` is the unique target atom containing g_a(A) (the third bullet)."""
    operation: str
    source_sort: str
    source_atom: int
    defined: bool
    target_sort: str
    target_atom: Optional[int]


@dataclass(frozen=True)
class ClosureFailure:
    """Why (1.6) fails, with the note's own witness shape: two points of ONE atom on opposite
    sides of a set that would have to be Boolean. `kind` is `BLOCK_DOMAIN_NOT_BOOLEAN` (the §2
    counterexample: the indiscrete partition of {0,1} cannot carry an operation whose exact domain
    is {0}) or `BLOCK_PULLBACK_NOT_BOOLEAN` (a target guard with no selected preimage — §6: "no
    Stone action exists until pullback closure is supplied")."""
    kind: str
    operation: str
    source_sort: str
    target_sort: str
    source_atom: int
    target_subset: Optional[FrozenSet]
    inside: Any
    outside: Any
    detail: str


@dataclass(frozen=True)
class AtomAutomaton:
    """Corollary 2.2's conclusion as a record. On `AUTOMATON_DESCENDS` the transitions are the
    finite typed deterministic partial automaton and the three properties Cor 2.2 names hold:
    determinism, saturated domains, representative-independent values — i.e. guard equivalence is
    a STRONG PARTIAL CONGRUENCE. On `AUTOMATON_BLOCKED` no automaton is returned and `failures`
    carries the straddling witnesses: "omitting a primitive domain or pullback closure leaves only
    a partition, not a descended partial law" (§2's closing paragraph).

    `literal_route_run` records whether the ENUMERATION over B_d ran beside the atom-level test —
    the two routes to (1.6), tied by `verify_automaton`. It is a budget-selected route, so it
    rides as a typed field rather than as an assumption (§7.74/§7.83)."""
    verdict: str
    quotients: Dict[str, GuardQuotient]
    transitions: Tuple[AtomTransition, ...]
    failures: Tuple[ClosureFailure, ...]
    pullback_closed: bool
    deterministic: bool
    domains_saturated: bool
    representative_independent: bool
    literal_route_run: bool
    routes_agree: Optional[bool]
    n_operations: int


def _atom_level_failures(pres: GuardPresentation, quotients: Dict[str, GuardQuotient],
                         op: GuardOperation) -> List[ClosureFailure]:
    """(1.6) by Cor 2.2's ATOM-LEVEL test: D_a must not straddle a source atom, and an admitted
    atom's image must lie inside a single target atom."""
    out: List[ClosureFailure] = []
    source = quotients[op.source]
    target = quotients[op.target]
    domain = op.domain
    straddle = source.straddler(domain)
    if straddle is not None:
        inside, outside, index = straddle
        out.append(ClosureFailure(
            kind=BLOCK_DOMAIN_NOT_BOOLEAN, operation=op.name, source_sort=op.source,
            target_sort=op.target, source_atom=index, target_subset=None, inside=inside,
            outside=outside,
            detail=f"D_a of {op.name!r} straddles atom {index} of sort {op.source!r}: {inside!r} "
                   f"is admitted and {outside!r} is not, so D_a is not in B_c and (1.6) fails "
                   "at the domain"))
        return out
    for index, atom in enumerate(source.atoms):
        if not (atom <= domain):
            continue
        images = {target.index_of(op.table[x]) for x in atom}
        if len(images) > 1:
            members = [x for x in source.carrier if x in atom]
            first = members[0]
            other = next(x for x in members if target.index_of(op.table[x])
                         != target.index_of(op.table[first]))
            out.append(ClosureFailure(
                kind=BLOCK_PULLBACK_NOT_BOOLEAN, operation=op.name, source_sort=op.source,
                target_sort=op.target, source_atom=index,
                target_subset=target.atoms[target.index_of(op.table[first])],
                inside=first, outside=other,
                detail=f"atom {index} of sort {op.source!r} is admitted by {op.name!r} but its "
                       f"image meets {len(images)} target atoms ({first!r} lands in atom "
                       f"{target.index_of(op.table[first])}, {other!r} in atom "
                       f"{target.index_of(op.table[other])}), so the preimage of a target atom "
                       "is not in B_c and (1.6) fails at the pullback"))
    return out


def _literal_failures(pres: GuardPresentation, quotients: Dict[str, GuardQuotient],
                      op: GuardOperation) -> List[ClosureFailure]:
    """(1.6) LITERALLY: D_a ∈ B_c, and g_a^{-1}(U) ∈ B_c for EVERY U ∈ B_d — the quantifier
    discharged by enumerating the finite target algebra rather than by the atom shortcut. The
    independent second route to the same verdict."""
    out: List[ClosureFailure] = []
    source = quotients[op.source]
    target = quotients[op.target]
    domain = op.domain
    straddle = source.straddler(domain)
    if straddle is not None:
        inside, outside, index = straddle
        out.append(ClosureFailure(
            kind=BLOCK_DOMAIN_NOT_BOOLEAN, operation=op.name, source_sort=op.source,
            target_sort=op.target, source_atom=index, target_subset=None, inside=inside,
            outside=outside, detail="D_a is not in B_c (literal route)"))
        return out
    require_enumerable(target.size, ATOM_UNION_LIMIT, ROUTE_ATOM_UNIONS)
    for element in _atom_union_elements(target):
        preimage = frozenset(x for x in domain if op.table[x] in element)
        straddle = source.straddler(preimage)
        if straddle is not None:
            inside, outside, index = straddle
            out.append(ClosureFailure(
                kind=BLOCK_PULLBACK_NOT_BOOLEAN, operation=op.name, source_sort=op.source,
                target_sort=op.target, source_atom=index, target_subset=element,
                inside=inside, outside=outside,
                detail="a preimage of an element of B_d is not in B_c (literal route)"))
    return out


def atom_automaton(pres: GuardPresentation, *, literal_check: bool = True) -> AtomAutomaton:
    """Corollary 2.2 — the finite typed deterministic partial automaton the guard quotient carries
    under (1.6), or the typed BLOCKED verdict with the straddling witness.

    Non-closure is a SEMANTIC disposition, returned as a value: the note treats an unclosed guard
    doctrine as a real object ("If a target guard lacks a selected preimage, no Stone action
    exists until pullback closure is supplied", §6's closing paragraph), and its §2 counterexample
    — the indiscrete partition of {0,1} against an operation with exact domain {0} — is the
    sharpest small adversary in the note. A drawer that raised on it could not plant it.

    POINTER (nothing wired): the conclusion "guard equivalence is a strong partial congruence" is
    clauses (2.2)/(2.3) of Definition 2.1 in `atlas/axis_congruence.py`'s note [A-6]. See the
    module docstring."""
    require_presentation(pres)
    quotients = {sort: guard_quotient(pres, sort) for sort in pres.sorts}
    failures: List[ClosureFailure] = []
    transitions: List[AtomTransition] = []
    for op in pres.operations:
        failures.extend(_atom_level_failures(pres, quotients, op))
    routes_agree: Optional[bool] = None
    if literal_check:
        literal: List[ClosureFailure] = []
        for op in pres.operations:
            literal.extend(_literal_failures(pres, quotients, op))
        # the tie is stated as an AGREEMENT ON THE VERDICT, so it has bite on the BLOCKED side
        # too: an atom-level shortcut that missed a failure the enumeration finds is exactly the
        # defect Cor 2.2's three bullets exist to rule out.
        routes_agree = bool(literal) == bool(failures)
    if failures:
        result = AtomAutomaton(
            verdict=AUTOMATON_BLOCKED, quotients=quotients, transitions=(),
            failures=tuple(failures), pullback_closed=False, deterministic=False,
            domains_saturated=False, representative_independent=False,
            literal_route_run=literal_check, routes_agree=routes_agree,
            n_operations=len(pres.operations))
        verify_automaton(pres, result)
        return result
    saturated = True
    independent = True
    for op in pres.operations:
        source = quotients[op.source]
        target = quotients[op.target]
        domain = op.domain
        for index, atom in enumerate(source.atoms):
            meets = atom & domain
            if not meets:
                transitions.append(AtomTransition(
                    operation=op.name, source_sort=op.source, source_atom=index, defined=False,
                    target_sort=op.target, target_atom=None))
                continue
            if meets != atom:
                saturated = False
                continue
            images = {target.index_of(op.table[x]) for x in atom}
            if len(images) != 1:
                independent = False
                continue
            transitions.append(AtomTransition(
                operation=op.name, source_sort=op.source, source_atom=index, defined=True,
                target_sort=op.target, target_atom=images.pop()))
    keys = [(t.operation, t.source_atom) for t in transitions]
    deterministic = len(keys) == len(set(keys))
    result = AtomAutomaton(
        verdict=AUTOMATON_DESCENDS, quotients=quotients, transitions=tuple(transitions),
        failures=(), pullback_closed=True, deterministic=deterministic,
        domains_saturated=saturated, representative_independent=independent,
        literal_route_run=literal_check, routes_agree=routes_agree,
        n_operations=len(pres.operations))
    verify_automaton(pres, result)
    return result


def verify_automaton(pres: GuardPresentation, result: AtomAutomaton) -> None:
    """Corollary 2.2's certificate, RE-CHECKED from the returned record alone (§7.75/§7.82).

      (a) the verdict is one of the DECLARED vocabulary (§7.86 at the verdict grain);
      (b) THE TWO-ROUTE TIE, checked on BOTH sides of the verdict: the atom-level (1.6) test and
          the LITERAL enumeration of every U ∈ B_d find a blockage together or not at all. Tying
          them only on the descending side would leave the shortcut free to miss a failure — the
          direction that matters, since Cor 2.2's three bullets ARE the shortcut;
      (c) on DESCENDS: every transition is re-derived here from the presentation, the domains are
          saturated (Cor 2.2's first bullet), the values are representative-independent (second
          and third bullets), the automaton is a FUNCTION on atoms, and the transition roster is
          complete — one row per (operation, source atom);
      (d) on BLOCKED: at least one failure of a declared kind is present, it names an operation
          the presentation declares, and no automaton is returned."""
    require_presentation(pres)
    require(result.verdict in AUTOMATON_VERDICTS, GuardAtomsIntegrityError,
            "the automaton verdict is one of the declared vocabulary",
            f"record verdict {result.verdict!r} is not in {AUTOMATON_VERDICTS}",
            verdict=result.verdict, declared=AUTOMATON_VERDICTS)
    quotients = {sort: guard_quotient(pres, sort) for sort in pres.sorts}
    recomputed: List[ClosureFailure] = []
    for op in pres.operations:
        recomputed.extend(_atom_level_failures(pres, quotients, op))
    if result.literal_route_run:
        literal: List[ClosureFailure] = []
        for op in pres.operations:
            literal.extend(_literal_failures(pres, quotients, op))
        require(result.routes_agree is (bool(literal) == bool(recomputed)),
                GuardAtomsIntegrityError,
                "THE TWO-ROUTE TIE: Cor 2.2's atom-level (1.6) test agrees with the LITERAL "
                "enumeration of every U in B_d -- on the BLOCKED side as well, where a shortcut "
                "that missed a failure the enumeration finds is the defect the corollary's three "
                "bullets exist to rule out",
                f"record routes_agree={result.routes_agree} with {len(literal)} literal and "
                f"{len(recomputed)} atom-level failure(s)", routes_agree=result.routes_agree,
                literal_failures=len(literal), atom_failures=len(recomputed))
    if result.verdict == AUTOMATON_BLOCKED:
        require(bool(result.failures) and not result.transitions,
                GuardAtomsIntegrityError,
                "AUTOMATON_BLOCKED returns the straddling witnesses and NO automaton (SS2: "
                "omitting a primitive domain or pullback closure leaves only a partition)",
                f"failures={len(result.failures)}, transitions={len(result.transitions)}",
                n_failures=len(result.failures), n_transitions=len(result.transitions))
        declared_ops = {op.name for op in pres.operations}
        for failure in result.failures:
            require(failure.kind in BLOCK_KINDS, GuardAtomsIntegrityError,
                    "every blockage names a declared kind",
                    f"kind {failure.kind!r} is not in {BLOCK_KINDS}", kind=failure.kind)
            require(failure.operation in declared_ops, GuardAtomsIntegrityError,
                    "every blockage names an operation the presentation declares",
                    f"blockage names {failure.operation!r}", operation=failure.operation)
            require(failure.inside != failure.outside, GuardAtomsIntegrityError,
                    "a straddling witness is TWO DISTINCT points of one atom on opposite sides",
                    f"{failure.operation!r} reports {failure.inside!r} twice",
                    operation=failure.operation)
        require(bool(recomputed), GuardAtomsIntegrityError,
                "the recorded blockage is reproduced by recomputing (1.6) from the presentation",
                "the record says BLOCKED where the recomputation finds (1.6) satisfied")
        return
    require(not recomputed, GuardAtomsIntegrityError,
            "AUTOMATON_DESCENDS is returned only when (1.6) holds -- D_a in B_c and every "
            "preimage of a target guard in B_c",
            f"{len(recomputed)} closure failure(s) recomputed under a DESCENDS verdict",
            n_failures=len(recomputed))
    require(result.pullback_closed and result.domains_saturated
            and result.representative_independent and result.deterministic,
            GuardAtomsIntegrityError,
            "a descending automaton is deterministic, its domains are saturated, and its values "
            "are representative-independent -- Cor 2.2's 'guard equivalence is a strong partial "
            "congruence'",
            f"closed={result.pullback_closed}, saturated={result.domains_saturated}, "
            f"independent={result.representative_independent}, "
            f"deterministic={result.deterministic}")
    expected: List[AtomTransition] = []
    for op in pres.operations:
        source = quotients[op.source]
        target = quotients[op.target]
        domain = op.domain
        for index, atom in enumerate(source.atoms):
            if atom & domain:
                images = {target.index_of(op.table[x]) for x in atom}
                require(len(images) == 1 and atom <= domain, GuardAtomsIntegrityError,
                        "an admitted atom is CONTAINED in D_a and its image lies in exactly one "
                        "target atom (Cor 2.2's three bullets)",
                        f"{op.name!r} at atom {index} of {op.source!r}",
                        operation=op.name, source_atom=index)
                expected.append(AtomTransition(
                    operation=op.name, source_sort=op.source, source_atom=index, defined=True,
                    target_sort=op.target, target_atom=images.pop()))
            else:
                expected.append(AtomTransition(
                    operation=op.name, source_sort=op.source, source_atom=index, defined=False,
                    target_sort=op.target, target_atom=None))
    require(tuple(expected) == result.transitions, GuardAtomsIntegrityError,
            "the recorded automaton is the one re-derived from the presentation, complete -- one "
            "row per (operation, source atom)",
            f"{len(result.transitions)} recorded rows against {len(expected)} re-derived",
            recorded=len(result.transitions), rederived=len(expected))


# ---- §9: the idempotent reading (9.1)/(9.2) -------------------------------------------------------

@dataclass(frozen=True)
class IdempotentDecomposition:
    """§9's algebraic reading, on the finite side only. Every guard U is an idempotent e_U = 1_U
    with e_U e_V = e_{U∩V} (9.1); a finite guard algebra supplies finitely many ORTHOGONAL atom
    idempotents summing to 1, and partial pullback is a UNITAL map into the corner with unit
    e_{D_a} (9.2). Values are exact integers (0/1); §9's characterization of Noetherian Boolean
    rings is cited by the module docstring and is NOT certified here."""
    sort: str
    atom_idempotents: Tuple[Tuple[int, ...], ...]
    orthogonal: bool
    sums_to_one: bool
    products_match_intersections: bool
    corner_units: Dict[str, Tuple[int, ...]]
    pullback_matches: bool


def idempotents(pres: GuardPresentation, sort: str) -> IdempotentDecomposition:
    """§9 (9.1)/(9.2) on the declared finite reduct — exact integer indicator vectors in carrier
    order, so orthogonality, the unit decomposition, and the pullback corner are integer
    identities with no arithmetic slack."""
    quotient = guard_quotient(pres, sort)
    carrier = quotient.carrier
    vectors = tuple(tuple(1 if x in atom else 0 for x in carrier) for atom in quotient.atoms)
    orthogonal = all(all(a * b == 0 for a, b in zip(vectors[i], vectors[j]))
                     for i in range(len(vectors)) for j in range(i + 1, len(vectors)))
    sums_to_one = all(sum(v[k] for v in vectors) == 1 for k in range(len(carrier)))
    family = pres.predicates[sort]
    names = quotient.predicate_names
    products = True
    for i, first in enumerate(names):
        for second in names[i:]:
            left = tuple((1 if x in family[first] else 0) * (1 if x in family[second] else 0)
                         for x in carrier)
            right = tuple(1 if x in (family[first] & family[second]) else 0 for x in carrier)
            products = products and left == right
    corners: Dict[str, Tuple[int, ...]] = {}
    pullback = True
    for op in pres.operations_from(sort):
        domain = op.domain
        corners[op.name] = tuple(1 if x in domain else 0 for x in carrier)
        target = guard_quotient(pres, op.target)
        for element in target.atoms:
            preimage = tuple(1 if (x in domain and op.table[x] in element) else 0
                             for x in carrier)
            corner = corners[op.name]
            pullback = pullback and all(p * c == p for p, c in zip(preimage, corner))
    return IdempotentDecomposition(
        sort=sort, atom_idempotents=vectors, orthogonal=orthogonal, sums_to_one=sums_to_one,
        products_match_intersections=products, corner_units=corners, pullback_matches=pullback)


# ---- §9: the pair-space rectangle calculus (9.4)-(9.6) ---------------------------------------------

@dataclass(frozen=True)
class RectangleMesh:
    """§9's "literal discrete-rectangle calculus behind guard crystallization". The mesh (9.5)
    X × X = ⊔_{i,j} A_i × A_j; the guard kernel as its diagonal block union (9.6)
    ≡_B = ⊔_i A_i × A_i; and each guard's exact distinguishing rectangle pair (9.4)
    D_U = (U × U^c) ⊔ (U^c × U). Counts are exact and ORDERED (the pair space is X × X, not the
    unordered pairs `basis.py` covers) — `off_core_unordered` is the translation between the two,
    and it is the universe Theorem 7.1's cover runs on."""
    sort: str
    carrier_size: int
    n_atoms: int
    mesh_cells: int
    diagonal_cells: int
    kernel_ordered: int
    off_kernel_ordered: int
    rectangle_sizes: Dict[str, int]
    rectangles_cover_off_kernel: bool
    off_core_unordered: int


def rectangle_mesh(pres: GuardPresentation, sort: str) -> RectangleMesh:
    """(9.4)–(9.6) computed on the declared finite reduct. The tie the gate uses: the guard kernel
    read off the membership profiles (1.3) and the guard kernel read off the diagonal block union
    (9.6) are the same relation, and the union of the guards' distinguishing rectangles (9.4) is
    exactly its complement."""
    quotient = guard_quotient(pres, sort)
    carrier = quotient.carrier
    family = pres.predicates[sort]
    atoms = quotient.atoms
    kernel_ordered = sum(len(atom) ** 2 for atom in atoms)
    mesh_cells = len(atoms) ** 2
    profile = {x: tuple(x in family[n] for n in quotient.predicate_names) for x in carrier}
    by_profile = {(x, y) for x in carrier for y in carrier if profile[x] == profile[y]}
    by_blocks = {(x, y) for atom in atoms for x in atom for y in atom}
    require(by_profile == by_blocks, GuardAtomsIntegrityError,
            "the guard kernel by membership profile (1.3) equals the diagonal block union (9.6) "
            "of the atom mesh (9.5) -- two independent routes to one relation",
            f"sort {sort!r}: {len(by_profile)} ordered pairs by profile against "
            f"{len(by_blocks)} by blocks", sort=sort)
    sizes: Dict[str, int] = {}
    covered: set = set()
    for name in quotient.predicate_names:
        inside = family[name]
        outside = frozenset(carrier) - inside
        rectangle = {(x, y) for x in inside for y in outside}
        rectangle |= {(x, y) for x in outside for y in inside}
        sizes[name] = len(rectangle)
        covered |= rectangle
    off_kernel = {(x, y) for x in carrier for y in carrier} - by_blocks
    return RectangleMesh(
        sort=sort, carrier_size=len(carrier), n_atoms=len(atoms), mesh_cells=mesh_cells,
        diagonal_cells=len(atoms), kernel_ordered=kernel_ordered,
        off_kernel_ordered=len(off_kernel), rectangle_sizes=sizes,
        rectangles_cover_off_kernel=covered == off_kernel,
        off_core_unordered=len(off_kernel) // 2)


# ---- Theorem 3.1: the finite stratified separator ---------------------------------------------------

@dataclass(frozen=True)
class ValueObservation:
    """One scalar protected value observation (§3's hypothesis 1), TOTAL on its sort's carrier and
    valued in exact arithmetic. §3 selects these PER ATOM: `R_{c,α}` is the atom's own finite-type
    algebra (3.1), and the diagonal-difference theorem picks finitely many with the same value
    fibers on that atom. On the declared finite reduct the selection is the shipped set cover."""
    name: str
    sort: str
    values: Dict[Any, Any]


def observation(name: str, sort: str, values: Mapping[Any, Any]) -> ValueObservation:
    """Build a value observation; the exactness and totality guards live in
    `require_observations`, which every public entry calls (§7.82)."""
    return ValueObservation(name=name, sort=sort, values=dict(values))


def require_observations(pres: GuardPresentation, sort: str,
                         observations: Sequence[ValueObservation]) -> Tuple[str, ...]:
    """Every value observation is declared for THIS sort, TOTAL on its carrier, exactly valued,
    and uniquely named (§7.86 at the observation-roster grain)."""
    require_sort(pres, sort)
    carrier_set = frozenset(pres.carriers[sort])
    names: List[str] = []
    for obs in observations:
        if not isinstance(obs.name, str) or not obs.name:
            raise ValuationRefusal(f"a value observation carries a non-string name {obs.name!r}")
        if obs.name in names:
            raise GuardRosterRefusal(
                f"value observation name {obs.name!r} is claimed twice -- an assembled separator "
                "NAMES its features, so a name is registered once (SS7.71)",
                observation=obs.name)
        names.append(obs.name)
        if obs.sort != sort:
            raise GuardRosterRefusal(
                f"value observation {obs.name!r} is declared for sort {obs.sort!r}, not the "
                f"requested {sort!r}", observation=obs.name, declared_for=obs.sort,
                requested_sort=sort)
        missing = tuple(sorted(map(repr, carrier_set - frozenset(obs.values))))
        if missing:
            raise ValuationRefusal(
                f"value observation {obs.name!r} is not TOTAL on carrier {sort!r}: point(s) "
                f"{missing} carry no value -- SS3's observations are functions on the atom",
                observation=obs.name, missing=len(missing))
        stray = tuple(sorted(map(repr, frozenset(obs.values) - carrier_set)))
        if stray:
            raise ValuationRefusal(
                f"value observation {obs.name!r} assigns values to point(s) {stray} outside "
                f"carrier {sort!r}", observation=obs.name, stray=len(stray))
        for point, value in obs.values.items():
            require_exact(value, f"observation {obs.name!r} at {point!r}")
    return tuple(names)


@dataclass(frozen=True)
class AtomValueSeparator:
    """§3's per-atom selection: the finite value separator chosen on ONE atom `A_{c,α}`. The
    bound is `basis.py`'s own (SIGNATURE_BASIS_DENSITY Thm 3.1), not this note's."""
    sort: str
    atom_index: int
    atom: FrozenSet
    selected: Tuple[str, ...]
    bound: int
    achieved: int
    method: str
    private_witnesses: Dict[str, Tuple]


@dataclass(frozen=True)
class StratifiedSeparator:
    """Theorem 3.1's finite half: "the union of a finite raw guard separator from Theorem 2.1 and
    the finite Noetherian value separators selected on every atom is a finite admitted separator
    for the complete typed guard-and-value future law".

    NOT CLAIMED MINIMUM (the note claims FINITENESS; minimality is asserted only of the pieces,
    and only on `basis.py`'s exact branch). `stratification_load_bearing` is the observable
    content of "selected on EVERY atom" as against one global selection: TWO OR MORE ATOMS MAKE
    DIFFERENT NONEMPTY SELECTIONS, so no single value observation could have been chosen once for
    the whole sort. An atom that selects nothing (its points are already guard-separated, or the
    complete law does not split them) is not evidence either way and does not count."""
    sort: str
    guard_roster: Tuple[str, ...]
    per_atom: Tuple[AtomValueSeparator, ...]
    feature_guards: Tuple[str, ...]
    feature_observations: Tuple[str, ...]
    n_features: int
    n_declared_features: int
    recovers_law: bool
    cross_atom_pairs: int
    within_atom_pairs: int
    stratification_load_bearing: bool


def _law_label(pres: GuardPresentation, sort: str, guards: Sequence[str],
               observations: Sequence[ValueObservation],
               chosen_obs: Sequence[str]) -> Dict[Any, Any]:
    """The kernel of a feature family, as a label map: the guard membership profile beside the
    selected observations' values."""
    family = pres.predicates[sort]
    by_name = {obs.name: obs for obs in observations}
    return {x: (tuple(x in family[g] for g in guards),
                tuple(by_name[o].values[x] for o in chosen_obs))
            for x in pres.carriers[sort]}


def stratified_separator(pres: GuardPresentation, sort: str,
                         observations: Sequence[ValueObservation]) -> StratifiedSeparator:
    """Theorem 3.1's assembly on the declared finite reduct: a finite raw guard separator (Thm 2.1
    item 1) plus a finite value separator chosen on EVERY nonempty atom, unioned into one finite
    admitted separator for the complete typed guard-and-value law.

    WHAT THE REDUCT REPLACES. §3 selects the per-atom value separators by the diagonal-difference
    theorem inside the Noetherian doubled algebra (3.3). That mechanism is outside the reduct;
    what survives is its CONCLUSION — finitely many observations with the same value fibers on the
    atom — and on a finite atom the conclusion is reached by the shipped set cover instead. The
    module docstring names this as the one place the reduct replaces a mechanism rather than
    instantiating it."""
    require_sort(pres, sort)
    require_observations(pres, sort, observations)
    quotient = guard_quotient(pres, sort)
    carrier = pres.carriers[sort]
    names = quotient.predicate_names
    kernels = _guard_kernels(pres, sort, names)
    guard_cover = minimal_separating(kernels, carrier, sigma=f"guard[{sort}]")
    guard_roster = tuple(guard_cover.basis)

    by_name = {obs.name: obs for obs in observations}
    per_atom: List[AtomValueSeparator] = []
    for index, atom in enumerate(quotient.atoms):
        members = tuple(x for x in carrier if x in atom)
        atom_kernels: Dict[str, List[FrozenSet]] = {}
        for obs in observations:
            blocks, _ = _classes(members, {x: by_name[obs.name].values[x] for x in members})
            atom_kernels[obs.name] = list(blocks)
        cover = minimal_separating(atom_kernels, members, sigma=f"value[{sort}#{index}]")
        per_atom.append(AtomValueSeparator(
            sort=sort, atom_index=index, atom=atom, selected=tuple(cover.basis),
            bound=cover.bound, achieved=cover.achieved, method=cover.method,
            private_witnesses=dict(cover.private_witnesses)))

    selected_obs: List[str] = []
    for row in per_atom:
        for name in row.selected:
            if name not in selected_obs:
                selected_obs.append(name)
    assembled = _law_label(pres, sort, guard_roster, observations, selected_obs)
    complete = _law_label(pres, sort, names, observations, [obs.name for obs in observations])
    assembled_blocks, _ = _classes(carrier, assembled)
    complete_blocks, _ = _classes(carrier, complete)
    pairs = _off_diagonal(carrier)
    within = sum(1 for p in pairs if len({quotient.index_of(x) for x in p}) == 1)
    load_bearing = len({row.selected for row in per_atom if row.selected}) > 1
    result = StratifiedSeparator(
        sort=sort, guard_roster=guard_roster, per_atom=tuple(per_atom),
        feature_guards=guard_roster, feature_observations=tuple(selected_obs),
        n_features=len(guard_roster) + len(selected_obs),
        n_declared_features=len(names) + len(observations),
        recovers_law=set(assembled_blocks) == set(complete_blocks),
        cross_atom_pairs=len(pairs) - within, within_atom_pairs=within,
        stratification_load_bearing=load_bearing)
    verify_stratified(pres, result, observations)
    return result


def verify_stratified(pres: GuardPresentation, result: StratifiedSeparator,
                      observations: Sequence[ValueObservation]) -> None:
    """Theorem 3.1's certificate, RE-CHECKED from the returned record alone (§7.75/§7.82).

      (a) THE THEOREM'S CONCLUSION: the assembled family's kernel equals the COMPLETE declared
          law's kernel (all guards, all observations), recomputed here from the record's rosters;
      (b) the stratification does the work it claims: every CROSS-ATOM pair is split by the guard
          roster alone (Thm 2.1 item 1's half), and every WITHIN-ATOM pair the complete law splits
          is split by ITS OWN atom's selected observations (§3's half) — the two halves are what
          make the union a separator, and checking only the union would hide either one failing;
      (c) every atom of the quotient has a row, and every selected feature is declared."""
    require_presentation(pres)
    require_observations(pres, result.sort, observations)
    quotient = guard_quotient(pres, result.sort)
    carrier = pres.carriers[result.sort]
    family = pres.predicates[result.sort]
    by_name = {obs.name: obs for obs in observations}
    declared_guards = quotient.predicate_names
    for name in result.guard_roster:
        require(name in declared_guards, GuardAtomsIntegrityError,
                "every selected guard feature is a declared context predicate",
                f"{name!r} is not in P_c of sort {result.sort!r}", feature=name)
    for name in result.feature_observations:
        require(name in by_name, GuardAtomsIntegrityError,
                "every selected value feature is a declared observation",
                f"{name!r} is not a declared observation", feature=name)
    require(len(result.per_atom) == quotient.size, GuardAtomsIntegrityError,
            "SS3 selects a value separator on EVERY nonempty atom -- one row per atom",
            f"{len(result.per_atom)} rows for {quotient.size} atoms",
            rows=len(result.per_atom), n_atoms=quotient.size)
    assembled = _law_label(pres, result.sort, result.guard_roster, observations,
                           result.feature_observations)
    complete = _law_label(pres, result.sort, declared_guards, observations,
                          [obs.name for obs in observations])
    assembled_blocks, _ = _classes(carrier, assembled)
    complete_blocks, _ = _classes(carrier, complete)
    require(set(assembled_blocks) == set(complete_blocks), GuardAtomsIntegrityError,
            "the assembled separator is a separator for the COMPLETE typed guard-and-value law "
            "(Thm 3.1) -- its kernel equals the full declared family's kernel",
            f"{len(assembled_blocks)} assembled classes against {len(complete_blocks)} complete",
            assembled_classes=len(assembled_blocks), complete_classes=len(complete_blocks))
    require(result.recovers_law is True, GuardAtomsIntegrityError,
            "the record's `recovers_law` field is the recomputed Thm 3.1 conclusion",
            f"the record says {result.recovers_law}")
    guard_label = {x: tuple(x in family[g] for g in result.guard_roster) for x in carrier}
    cross = 0
    within = 0
    for pair in _off_diagonal(carrier):
        left, right = tuple(pair)
        same_atom = quotient.index_of(left) == quotient.index_of(right)
        if not same_atom:
            cross += 1
            require(_splits(guard_label, pair), GuardAtomsIntegrityError,
                    "every CROSS-ATOM pair is split by the guard roster alone (Thm 2.1 item 1) "
                    "-- the half of Thm 3.1's union that the guards pay",
                    f"the roster {result.guard_roster} does not split {left!r} from {right!r}",
                    left=left, right=right)
            continue
        within += 1
        if not _splits(complete, pair):
            continue
        row = result.per_atom[quotient.index_of(left)]
        atom_label = {x: tuple(by_name[o].values[x] for o in row.selected) for x in carrier}
        require(_splits(atom_label, pair), GuardAtomsIntegrityError,
                "every WITHIN-ATOM pair the complete law splits is split by ITS OWN atom's "
                "selected observations (SS3's per-atom selection) -- the half of Thm 3.1's union "
                "that the value algebras pay",
                f"atom {row.atom_index}'s roster {row.selected} does not split {left!r} from "
                f"{right!r}", atom_index=row.atom_index, left=left, right=right)
    require((cross, within) == (result.cross_atom_pairs, result.within_atom_pairs),
            GuardAtomsIntegrityError,
            "the recorded cross-atom / within-atom pair counts are the recomputed ones",
            f"recorded {(result.cross_atom_pairs, result.within_atom_pairs)}, recomputed "
            f"{(cross, within)}", recorded_cross=result.cross_atom_pairs,
            recomputed_cross=cross)


# ---- Theorem 7.1: the exact finite mixed-state criterion --------------------------------------------

@dataclass(frozen=True)
class MixedCriterion:
    """Theorem 7.1 on the declared finite reduct: which admitted guards complete a polynomial
    separator φ_c (7.1), decided as a SET COVER over the φ-RESTRICTED pair universe (7.5).

    Every convention rides as a typed field (§7.74): `cover_method` is `basis._min_cover`'s own
    exact/greedy branch, `minimum_certified` says whether the exact branch ran (so a consumer
    never has to infer minimality from a count), and `minimum_brute_verified` says whether an
    INDEPENDENT exhaustive search re-proved that no smaller completion exists. The note's own
    consequence list rides as `phi_injective`, `guards_saturated_on_fibers` and
    `mixed_state_is_Y`."""
    sort: str
    verdict: str
    phi_name: str
    pool: Tuple[str, ...]
    completion: Tuple[str, ...]
    n_pairs: int
    n_fiber_pairs: int
    n_off_core_in_fibers: int
    uncovered: Tuple[Tuple[Any, ...], ...]
    cover_method: str
    minimum_certified: bool
    minimum_brute_verified: bool
    saturated: bool
    phi_injective: bool
    guards_saturated_on_fibers: bool
    mixed_state_is_Y: bool
    vacuous: bool
    private_witnesses: Dict[str, Tuple]


def _mixed_labels(pres: GuardPresentation, sort: str, phi: ValueObservation,
                  guards: Sequence[str]) -> Tuple[Dict[Any, Any], Dict[Any, Any]]:
    """(7.2)/(7.3): the φ label and the mixed label Ψ_c = (φ_c, η_c) restricted to the named
    guards. The mixed kernel ∼_mix is the kernel of the second."""
    family = pres.predicates[sort]
    carrier = pres.carriers[sort]
    phi_label = {x: phi.values[x] for x in carrier}
    mixed = {x: (phi_label[x], tuple(x in family[g] for g in guards)) for x in carrier}
    return phi_label, mixed


def mixed_criterion(pres: GuardPresentation, sort: str, phi: ValueObservation, *,
                    pool: Optional[Sequence[str]] = None,
                    brute_verify: bool = True) -> MixedCriterion:
    """Theorem 7.1 — "finitely many admitted guards U_1,…,U_m complete the polynomial separator
    exactly when (7.5)". Both directions are executable here:

      * ∼_mix (7.3) is computed from the COMPLETE declared roster P_c, because it is the kernel of
        the full semantic algebra (the note's ≡_{B_c}), never of the candidate pool;
      * the universe covered is K_φ ∖ ∼_mix — the off-core pairs INSIDE the polynomial fibers —
        which is exactly (7.5)'s left-hand side, and it is why this entry needs `basis`'s cover
        core on a restricted universe rather than its public separating entry (module docstring,
        THE IMPORT);
      * a candidate `pool` that cannot cover it FAILS the criterion, and that is returned as the
        semantic verdict `MIXED_POOL_INCOMPLETE` with the surviving pairs. An "exactly when"
        criterion whose negative side is unreachable has no content.

    The note's consequences are computed beside the verdict: finite B_c is sufficient but not
    necessary; an injective φ needs no guard coordinate at all; and when every guard is already
    saturated on the φ-fibers the mixed point state is Y_c even though the guard cell may remain
    infinitely generated (that last clause is an infinite-side statement — this drawer reports
    only the finite half, that ∼_mix = K_φ)."""
    require_sort(pres, sort)
    require_observations(pres, sort, [phi])
    chosen = require_predicate_names(pres, sort, pool)
    declared = pres.predicate_names(sort)
    carrier = pres.carriers[sort]
    pos = _pos(carrier)
    family = pres.predicates[sort]

    phi_label, mixed_full = _mixed_labels(pres, sort, phi, declared)
    pairs = _off_diagonal(carrier)
    fiber_pairs = [p for p in pairs if not _splits(phi_label, p)]
    universe = frozenset(p for p in fiber_pairs if _splits(mixed_full, p))

    sets_by_sig: Dict[str, set] = {}
    for name in chosen:
        inside = family[name]
        sets_by_sig[name] = {p for p in universe
                             if len({x in inside for x in p}) == 2}
    covered: set = set()
    for name in chosen:
        covered |= sets_by_sig[name]
    uncovered = tuple(sorted(universe - covered, key=_pair_key(pos)))

    phi_injective = len({phi_label[x] for x in carrier}) == len(carrier)
    saturated_on_fibers = all(not _splits({x: x in family[g] for x in carrier}, p)
                              for g in declared for p in fiber_pairs)
    mixed_state_is_Y = not universe
    vacuous = not pairs

    if uncovered:
        result = MixedCriterion(
            sort=sort, verdict=MIXED_POOL_INCOMPLETE, phi_name=phi.name, pool=chosen,
            completion=(), n_pairs=len(pairs), n_fiber_pairs=len(fiber_pairs),
            n_off_core_in_fibers=len(universe),
            uncovered=tuple(tuple(sorted(p, key=lambda x: pos[x])) for p in uncovered),
            cover_method="none", minimum_certified=False, minimum_brute_verified=False,
            saturated=False, phi_injective=phi_injective,
            guards_saturated_on_fibers=saturated_on_fibers, mixed_state_is_Y=mixed_state_is_Y,
            vacuous=vacuous, private_witnesses={})
        verify_mixed(pres, result, phi)
        return result

    basis_names, method = _min_cover(universe, sets_by_sig, list(chosen))
    basis_names = _prune(basis_names, sets_by_sig, universe)
    witnesses = _private(basis_names, sets_by_sig, universe, _pair_key(pos))
    brute = False
    if brute_verify and len(chosen) <= BRUTE_MINIMUM_LIMIT:
        brute = True
        for size in range(len(basis_names)):
            for combo in combinations(chosen, size):
                acc: set = set()
                for name in combo:
                    acc |= sets_by_sig[name]
                require(not (universe <= acc), GuardAtomsIntegrityError,
                        "the returned completion is MINIMUM -- no smaller admitted subfamily "
                        "covers K_phi minus ~mix (7.5), by independent exhaustive search",
                        f"{combo} covers the universe with {len(combo)} guards against the "
                        f"returned {len(basis_names)}", smaller=combo,
                        returned=len(basis_names))

    if vacuous:
        verdict = MIXED_VACUOUS
    elif not universe:
        verdict = MIXED_PHI_COMPLETE
    else:
        verdict = MIXED_GUARDS_REQUIRED
    _, mixed_selected = _mixed_labels(pres, sort, phi, basis_names)
    saturated = all(_splits(mixed_selected, p) == _splits(mixed_full, p) for p in pairs)
    result = MixedCriterion(
        sort=sort, verdict=verdict, phi_name=phi.name, pool=chosen,
        completion=tuple(basis_names), n_pairs=len(pairs), n_fiber_pairs=len(fiber_pairs),
        n_off_core_in_fibers=len(universe), uncovered=(), cover_method=method,
        minimum_certified=method == "exact", minimum_brute_verified=brute, saturated=saturated,
        phi_injective=phi_injective, guards_saturated_on_fibers=saturated_on_fibers,
        mixed_state_is_Y=mixed_state_is_Y, vacuous=vacuous, private_witnesses=witnesses)
    verify_mixed(pres, result, phi)
    return result


def verify_mixed(pres: GuardPresentation, result: MixedCriterion,
                 phi: ValueObservation) -> None:
    """Theorem 7.1's certificate, RE-CHECKED from the returned record alone (§7.75/§7.82).

      (a) THE TWO-ROUTE TIE, and it is the note's own "Equivalently": the COVER form (7.5) — the
          completion's disagreement rectangles cover K_φ ∖ ∼_mix — and the SATURATION form (7.6)
          — the finite feature map (φ_c, 1_{U_1},…,1_{U_m}) has kernel exactly ∼_mix — are
          computed independently here and required to agree. Theorem 7.1 says they are the same
          statement; a drawer that computed only one could not notice if they came apart.
      (b) the verdict is one of the declared vocabulary and matches the recomputed counts —
          `MIXED_VACUOUS` exactly when there is no off-diagonal pair at all, so no consumer can
          read `MIXED_PHI_COMPLETE` off a one-point carrier (§7.80 at the count);
      (c) inclusion-minimality: every member of the completion has a PRIVATE WITNESS, a pair only
          it separates;
      (d) the note's own consequence: an injective φ_c needs no guard coordinate, so
          `phi_injective` forces an empty completion;
      (e) on `MIXED_POOL_INCOMPLETE`: the uncovered pairs are real — each lies in K_φ, is split by
          ∼_mix, and is split by NO guard of the pool."""
    require_presentation(pres)
    require_observations(pres, result.sort, [phi])
    require(result.verdict in MIXED_VERDICTS, GuardAtomsIntegrityError,
            "the mixed verdict is one of the declared vocabulary",
            f"record verdict {result.verdict!r} is not in {MIXED_VERDICTS}",
            verdict=result.verdict, declared=MIXED_VERDICTS)
    declared = pres.predicate_names(result.sort)
    for name in result.pool:
        require(name in declared, GuardAtomsIntegrityError,
                "the recorded pool is a subfamily of the declared roster P_c",
                f"{name!r} is not declared", guard=name)
    for name in result.completion:
        require(name in result.pool, GuardAtomsIntegrityError,
                "the completion is drawn from the recorded pool",
                f"{name!r} is outside the pool", guard=name)
    carrier = pres.carriers[result.sort]
    pos = _pos(carrier)
    family = pres.predicates[result.sort]
    phi_label, mixed_full = _mixed_labels(pres, result.sort, phi, declared)
    pairs = _off_diagonal(carrier)
    fiber_pairs = [p for p in pairs if not _splits(phi_label, p)]
    universe = frozenset(p for p in fiber_pairs if _splits(mixed_full, p))
    require((len(pairs), len(fiber_pairs), len(universe))
            == (result.n_pairs, result.n_fiber_pairs, result.n_off_core_in_fibers),
            GuardAtomsIntegrityError,
            "the recorded pair counts are the recomputed ones (|X choose 2|, |K_phi| off the "
            "diagonal, |K_phi minus ~mix| = (7.5)'s left side)",
            f"recorded {(result.n_pairs, result.n_fiber_pairs, result.n_off_core_in_fibers)}, "
            f"recomputed {(len(pairs), len(fiber_pairs), len(universe))}",
            recorded_universe=result.n_off_core_in_fibers, recomputed_universe=len(universe))
    require(result.vacuous == (not pairs), GuardAtomsIntegrityError,
            "the vacuity flag is the recomputed inhabitation of the pair universe (SS7.80 at the "
            "count: a one-point carrier separates everything vacuously)",
            f"record says vacuous={result.vacuous} on {len(pairs)} pair(s)",
            vacuous=result.vacuous, n_pairs=len(pairs))

    if result.verdict == MIXED_POOL_INCOMPLETE:
        require(bool(result.uncovered) and not result.completion, GuardAtomsIntegrityError,
                "MIXED_POOL_INCOMPLETE returns the surviving pairs and NO completion -- (7.5) "
                "FAILING is a fact about the pool, returned as a value",
                f"uncovered={len(result.uncovered)}, completion={len(result.completion)}",
                n_uncovered=len(result.uncovered))
        for entry in result.uncovered:
            pair = frozenset(entry)
            require(pair in universe, GuardAtomsIntegrityError,
                    "every reported surviving pair lies in K_phi and is split by ~mix",
                    f"{entry!r} is not in K_phi minus ~mix", pair=entry)
            for name in result.pool:
                require(not _splits({x: x in family[name] for x in carrier}, pair),
                        GuardAtomsIntegrityError,
                        "a reported surviving pair is split by NO guard of the pool",
                        f"guard {name!r} does split {entry!r}", guard=name, pair=entry)
        return

    covered: set = set()
    for name in result.completion:
        covered |= {p for p in universe if len({x in family[name] for x in p}) == 2}
    require(universe <= covered, GuardAtomsIntegrityError,
            "(7.5) THE COVER FORM: the completion's distinguishing rectangles (9.4) cover "
            "K_phi minus ~mix",
            f"{len(universe - covered)} pair(s) of the universe are uncovered",
            uncovered=len(universe - covered), completion=result.completion)
    _, mixed_selected = _mixed_labels(pres, result.sort, phi, result.completion)
    saturation = all(_splits(mixed_selected, p) == _splits(mixed_full, p) for p in pairs)
    require(saturation, GuardAtomsIntegrityError,
            "(7.6) THE SATURATION FORM: the finite feature map (phi, 1_U1, ..., 1_Um) has kernel "
            "exactly ~mix -- Thm 7.1's 'Equivalently', computed by the independent route",
            "the selected feature map's kernel differs from ~mix",
            completion=result.completion)
    require(result.saturated is saturation, GuardAtomsIntegrityError,
            "the record's `saturated` field is the recomputed (7.6) test",
            f"record says {result.saturated}, recomputed {saturation}")
    for name in result.completion:
        own = {p for p in universe if len({x in family[name] for x in p}) == 2}
        others: set = set()
        for other in result.completion:
            if other != name:
                others |= {p for p in universe if len({x in family[other] for x in p}) == 2}
        require(bool(own - others), GuardAtomsIntegrityError,
                "the completion is INCLUSION-MINIMAL: every member has a PRIVATE WITNESS, a pair "
                "of K_phi minus ~mix that only it separates",
                f"guard {name!r} separates no pair the others miss", guard=name)
        recorded = tuple(result.private_witnesses.get(name, ()))
        require(set(recorded) == {frozenset(p) for p in (own - others)},
                GuardAtomsIntegrityError,
                "the recorded private witnesses are the recomputed ones",
                f"guard {name!r} records {len(recorded)} against {len(own - others)} recomputed",
                guard=name, recorded=len(recorded), recomputed=len(own - others))
    expected = (MIXED_VACUOUS if not pairs
                else MIXED_PHI_COMPLETE if not universe
                else MIXED_GUARDS_REQUIRED)
    require(result.verdict == expected, GuardAtomsIntegrityError,
            "the verdict matches the recomputed counts (VACUOUS when no pair exists at all, "
            "PHI_COMPLETE when (7.5)'s universe is empty on an inhabited pair set, "
            "GUARDS_REQUIRED otherwise)",
            f"record says {result.verdict}, recomputed {expected}",
            verdict=result.verdict, recomputed=expected)
    injective = len({phi_label[x] for x in carrier}) == len(carrier)
    require(result.phi_injective is injective, GuardAtomsIntegrityError,
            "the record's `phi_injective` field is the recomputed injectivity of phi_c",
            f"record says {result.phi_injective}, recomputed {injective}")
    require(not injective or not result.completion, GuardAtomsIntegrityError,
            "an injective phi_c needs NO guard coordinate for point separation (SS7's third "
            "consequence)",
            f"phi is injective yet {len(result.completion)} guard(s) were selected",
            completion=result.completion)
    require(result.mixed_state_is_Y == (not universe), GuardAtomsIntegrityError,
            "the record's `mixed_state_is_Y` field is the recomputed ~mix = K_phi test (SS7's "
            "fourth consequence, finite half)",
            f"record says {result.mixed_state_is_Y} on a universe of {len(universe)}")
    on_fibers = all(not _splits({x: x in family[g] for x in carrier}, p)
                    for g in declared for p in fiber_pairs)
    require(result.guards_saturated_on_fibers is on_fibers, GuardAtomsIntegrityError,
            "the record's `guards_saturated_on_fibers` field is the recomputed per-guard test",
            f"record says {result.guards_saturated_on_fibers}, recomputed {on_fibers}")
    require(on_fibers == result.mixed_state_is_Y, GuardAtomsIntegrityError,
            "SS7's fourth consequence, computed by TWO routes: 'every guard already saturated on "
            "the phi-fibers' (a per-guard test) and '~mix = K_phi' (a pair-universe count) agree "
            "-- the note states the implication, and on the declared finite roster it is an "
            "equivalence",
            f"per-guard route says {on_fibers}, pair-universe route says "
            f"{result.mixed_state_is_Y}", per_guard=on_fibers, by_universe=result.mixed_state_is_Y)
