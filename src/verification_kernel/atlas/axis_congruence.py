"""atlas/axis_congruence.py — axis-relative ledger quotients and canonical crystallization

(the s65 translation of the MECHANICS development
`developments/AXIS_RELATIVE_LEDGER_QUOTIENTS_AND_CANONICAL_CRYSTALLIZATION.md`, working-tree
sha256 `d96f2799a8aa9de8d1e0e499627e371504979841dc4ca2ade64908d66106cbbe`, authority
WORKING_DRAFT — statement citations below are `(n.n)` equation / `Thm n.n` numbers of THAT
note at THAT digest. Chartered at DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §3 item 3 [A-6].)

WHAT THIS DRAWER IS. A proposed quotient is not simply valid or invalid — it is valid RELATIVE
TO A DECLARED ROSTER OF DESCENDED AXES (the note's §0). This drawer makes that roster an
executable object: declare the sorts (quotientable vs rigid), declare the axes as finitary
partial operations with EXPLICITLY ENUMERATED domains, hand it a proposed relation `E`, and it
returns which identifications survive, which are forced apart, and the finite context that
forces each one.

  `core(...)`             Core_S(E) — the GREATEST exact S-congruence contained in E (Thm 3.2,
                          (3.6)–(3.9)), computed by the Theorem 4.4 fair sweep (4.17). E read as
                          a MAY-IDENTIFY CEILING; the quotient is the coarsest exact refinement.
                          Carries the forced-split set 𝔉_S(E) = E \\ Core_S(E) (Cor 3.3, (3.12))
                          with a FINITE CONTEXTUAL WITNESS per forced distinction.
  `beta(...)`             β_S (3.3) — the top of Con_S(P), i.e. Core_S(the indiscrete ceiling).
                          Generally NOT the indiscrete relation: partial domains, typing, and
                          rigid labels force it to retain distinctions (§3 after (3.4)).
  `congruence_hull(...)`  Cg_S(E) (3.14) — the LEAST exact S-congruence CONTAINING E. E read as
                          MUST-IDENTIFY DATA. It MAY NOT EXIST ((3.13): it exists exactly when
                          E ⊆ β_S), and its absence is a SEMANTIC VERDICT RETURNED AS A VALUE
                          (`HULL_ABSENT` + a typed obstruction), never an exception — the two
                          columns of §7.72 kept apart (a mathematical no-go is not a refusal).
  `is_congruence(...)`    Def 2.1 verbatim, componentwise: rigid diagonality, EXACT-DOMAIN
                          SATURATION (2.2), value compatibility (2.3), and the protected-label
                          clause (2.4) reported by its own name.
  `descend(...)`          Thm 2.2 — the unique exact partial operation on P/θ (2.7), together
                          with q_θ (2.6), which preserves AND reflects definedness.
  `verify_core/_hull`     the two certificates re-checked FROM THE RETURNED RECORD ALONE — the
                          integrity rung as callables a gate can hand a forged record (§7.82).

THE LAW BEHIND A SHIPPED CONVENTION. Def 2.1 clause (2.2), exact-domain saturation —
x θ y ⟹ (x ∈ D_f ⟺ y ∈ D_f) — is the theorem behind `atlas/crystallize.py`'s
totalize-with-DISTINCT-terminal-outcomes convention: (2.2) "prevents one quotient class from
containing both a legal continuation and a refusal, or both a defined recovery and an undefined
one" (note §2 after (2.3)). At the general grain the convention is not needed at all — a partial
operation is admitted with its enumerated domain and (2.2) does the work that totalization was
standing in for. The silent self-loop totalization is exactly the impostor: it is a DIFFERENT
declared signature (note §1.2, last paragraph), and its core is strictly coarser.

RELATION TO `crystallize.py` (§7.71's register payment; the two drawers are tied by a GATE CELL,
not by delegation — independence is the value, napkin 0p's standing-witness pattern).
`crystallize.py` computes note 6's §5 deterministic-future specialization: its `signature_h`
fixed point IS (5.3)'s Ψ greatest fixed point on the unary total case, and its strict-rounds
bound is the ONE-SORT case of Thm 4.4's bound (4.19). The two implementations agree exactly on
total unary systems and are independent everywhere else — that agreement is the cheapest
available regression net between the general operator and its special case.

THE DECLARED REDUCT (TRANSCRIBED CANDIDATE — the §7.69 instantiation clause this drawer owes; no
MECHANICS statement licenses it, and it is stated here to be paid upstream). The drawer computes
Theorems 3.1/3.2/4.4 and Corollary 3.3 on the declared reduct in which the sort roster is finite,
every quotientable carrier P_s is finite and explicitly enumerated, Σ_S is a finite roster of
finitary partial operations each supplied with an explicitly enumerated domain D_f, and every
protected coordinate λ is supplied as a total function into an explicitly enumerated rigid sort.
On this reduct Core_S(E) is computed by the Theorem 4.4 fair sweep, which the note's own bound
(4.19) shows terminates; the contextual quantification in (3.7)–(3.8) is therefore discharged by
FIXPOINT STABILIZATION rather than by enumerating contexts. That last sentence is load-bearing:
the note's §11 explicitly does NOT prove "that finite carrier or finite presentation makes the
path quotient finite or its word problem decidable", so the finite-carrier restriction does real
work here and is named, not assumed away.

NONCLAIMS (the note's §11, carried; each is a permanent scope ceiling of this drawer, not a debt).
No claim that an arbitrary refinement of a safe relation is safe; no claim that a failed
must-identify request always has an exact coarsening (Prop 7.3 exhibits one that does not); and
in particular NO CLAIM THAT THE JOINT CORE IS THE INTERSECTION OF SEPARATELY COMPUTED ONE-AXIS
CORES — (4.10) is FALSE, (4.11) is the correct formula, and Prop 4.3 is the standing
counterexample (the gate plants it as a permanent RED against that natural wrong optimization).
No sourcewise lifting, surjectivity, coverage, or pullback exactness is supplied (§0 last
paragraph, §11); those are separate packet obligations. Nothing here is semialgebraic, regular,
local, or finitely presented off the declared finite reduct. Exact discrete arithmetic only —
hashable elements, ints, and frozensets; no floats anywhere, no model, no forward.

REFUSALS (atlas/refusal.py owns the taxonomy). Malformed input is declined at the META-LEVEL rung
— `PresentationRefusal`, `RelationRefusal`, `AxisRosterRefusal`, `EmptySortRefusal` — each with a
registered machine-readable code. The identities this MODULE asserts about ITS OWN OUTPUT ride the
INTEGRITY rung (§7.75) as `AxisCongruenceIntegrityError`: the returned Core is Φ-fixed and passes
the INDEPENDENT componentwise Def 2.1 check, every returned forced-split witness is re-applied and
verified to separate, the (4.19) bound is re-checked against the observed strict-split count, and
the hull's existence verdict computed by upward closure is required to agree with the DOWNWARD
route (3.13) `E ⊆ β_S`. Nothing here rides `assert`; the taxonomy is identical under `python -O`.
"""
from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import Any, Dict, FrozenSet, Iterable, List, Optional, Sequence, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- Def 2.1's clauses, named so a violation cites the equation it broke ---------------------

CLAUSE_RIGID = "2.1(1)"       # θ_s is equality on every rigid sort
CLAUSE_DOMAIN = "2.2"         # exact-domain saturation: x θ y ⟹ (x ∈ D_f ⟺ y ∈ D_f)
CLAUSE_VALUE = "2.3"          # f(x) θ_t f(y) whenever both tuples lie in D_f
CLAUSE_PROTECTED = "2.4"      # θ_s ⊆ ker λ — (2.3) at a RIGID target, reported by its own name
CLAUSES = (CLAUSE_RIGID, CLAUSE_DOMAIN, CLAUSE_VALUE, CLAUSE_PROTECTED)

# ---- the hull's SEMANTIC verdicts (values in this drawer's codomain — never exceptions) ------

HULL_EXISTS = "HULL_EXISTS"   # (3.13) holds: E ⊆ β_S, and Cg_S(E) is returned
HULL_ABSENT = "HULL_ABSENT"   # (3.13) fails: no exact S-coarsening of E exists (Prop 7.3's class)
HULL_VERDICTS = (HULL_EXISTS, HULL_ABSENT)

OBSTRUCTION_DOMAIN = "exact_domain"     # the request would relate a defined and an undefined input
OBSTRUCTION_RIGID = "rigid_collapse"    # the request would collapse two distinct rigid values

# ---- the forced-split witness kinds (Cor 3.3 item 2's two disjuncts) -------------------------

WITNESS_DEFINEDNESS = "definedness"   # C[-] is defined at exactly one of x, y
WITNESS_VALUE = "value"               # C[-] is defined at both and returns E-inequivalent values
WITNESS_KINDS = (WITNESS_DEFINEDNESS, WITNESS_VALUE)


# ---- the meta-level rung: malformed input, declined ------------------------------------------

class PresentationRefusal(AtlasRefusal):
    """The declared reduct is not a complete finite typed presentation: an undeclared sort, a
    carrier with repeats or unhashable elements, a domain key of the wrong length or with an
    entry outside its carrier, a value outside the result carrier, or two operations claiming
    one name (§7.71 at the operation-name grain — a witness context names its operations, so a
    duplicated name makes the witness unreadable)."""
    code = "AXIS_CONGRUENCE_PRESENTATION"


class EmptySortRefusal(EmptyPresentationRefusal):
    """An empty sort roster, an empty carrier, or an empty operation roster. Not a small instance
    of the problem — the ABSENCE of a presentation, on which every congruence clause is vacuously
    satisfied (§7.80: ∀x∈∅ is true, so `holds=True` off nothing at all is exactly the verdict this
    family exists to prevent)."""
    code = "AXIS_CONGRUENCE_EMPTY_SORT"


class RelationRefusal(AtlasRefusal):
    """A supplied relation is not a member of Eqv(P) (note §3): its blocks are not a partition of
    the declared carrier, or it identifies two distinct elements of a RIGID sort. Eqv(P) is defined
    as the sortwise equivalence families that are equality on the rigid sorts; a relation outside it
    is malformed input, not a relation whose core we quietly compute."""
    code = "AXIS_CONGRUENCE_RELATION"


class AxisRosterRefusal(AtlasRefusal):
    """The selected axis set S is not a nonempty duplicate-free subset of the declared axes. The
    EMPTY roster is refused on the §7.80 inhabitation law rather than answered: Core_∅(E) = E is a
    true statement, but "exact for every axis in S" reported over S = ∅ is a vacuous positive
    verdict, and a consumer cannot tell it from a discharged one."""
    code = "AXIS_CONGRUENCE_AXIS_ROSTER"


# ---- the integrity rung: this module's own certified identities, failing at runtime ------------

class AxisCongruenceIntegrityError(AtlasIntegrityError):
    """A certified identity of THIS module failed on well-formed input (§7.75): the returned Core
    is not Φ-fixed or fails the INDEPENDENT componentwise Def 2.1 check; a returned forced-split
    witness does not separate its pair when re-applied; the observed strict-split count exceeds the
    note's own bound (4.19); or the hull's upward-closure verdict disagrees with the downward
    (3.13) test E ⊆ β_S. Each is a residual that must be zero, so a breach is the instrument
    reading wrong — not a disposition of the input and not a mathematical no-go."""
    code = "AXIS_CONGRUENCE_INTEGRITY"


# ---- the declared reduct ------------------------------------------------------------------------

@dataclass(frozen=True)
class Operation:
    """One finitary typed partial operation f: D_f ⊆ P_{s_1}×…×P_{s_n} → P_t of axis α ((1.3)).

    `table` IS the operation together with its exact domain: its KEYS are the explicitly
    enumerated D_f. A protected coordinate λ (2.4) is exactly a total unary operation whose
    result sort is rigid — this drawer needs no separate notion for it."""
    name: str
    axis: str
    arg_sorts: Tuple[str, ...]
    result_sort: str
    table: Dict[Tuple[Any, ...], Any]

    @property
    def domain(self) -> Tuple[Tuple[Any, ...], ...]:
        """D_f, in declared order."""
        return tuple(self.table)


def unary(name: str, axis: str, arg_sort: str, result_sort: str,
          mapping: Dict[Any, Any]) -> Operation:
    """An `Operation` from a plain element→value mapping — the §5 unary shape (primitive partial
    actions g_a, the current-label c, the per-action edge labels ℓ_a). Absent keys are exactly the
    points where the operation is UNDEFINED; nothing is totalized here."""
    return Operation(name=name, axis=axis, arg_sorts=(arg_sort,), result_sort=result_sort,
                     table={(x,): v for x, v in mapping.items()})


@dataclass(frozen=True)
class Presentation:
    """The declared finite reduct: one fixed sort roster (§1.1), its quotientable/rigid partition,
    and the finite operation roster carrying the axes. Build it through `presentation(...)`, which
    validates; the dataclass itself is a record."""
    carriers: Dict[str, Tuple[Any, ...]]
    rigid: FrozenSet[str]
    operations: Tuple[Operation, ...]

    @property
    def sorts(self) -> Tuple[str, ...]:
        return tuple(self.carriers)

    @property
    def quotientable(self) -> Tuple[str, ...]:
        return tuple(s for s in self.carriers if s not in self.rigid)

    @property
    def axes(self) -> Tuple[str, ...]:
        seen: List[str] = []
        for op in self.operations:
            if op.axis not in seen:
                seen.append(op.axis)
        return tuple(seen)

    def ops_of(self, axes: Sequence[str]) -> Tuple[Operation, ...]:
        chosen = set(axes)
        return tuple(op for op in self.operations if op.axis in chosen)


def presentation(carriers: Dict[str, Iterable[Any]], operations: Iterable[Operation],
                 rigid: Iterable[str] = ()) -> Presentation:
    """Build and VALIDATE a declared reduct. Parameterized (never an import-time assertion) so a
    gate can feed it poison and read the typed refusal — §7.82's callable-guard rule."""
    carrier_map = {s: tuple(xs) for s, xs in carriers.items()}
    rigid_set = frozenset(rigid)
    ops = tuple(operations)
    pres = Presentation(carriers=carrier_map, rigid=rigid_set, operations=ops)
    require_presentation(pres)
    return pres


def require_presentation(pres: Presentation) -> None:
    """Every clause of the declared reduct, as EXPLICIT raises (§4 ruling 5)."""
    if not pres.carriers:
        raise EmptySortRefusal("the sort roster is empty — there is no presentation to quotient",
                               sorts=())
    empty = tuple(s for s, xs in pres.carriers.items() if not xs)
    if empty:
        raise EmptySortRefusal(
            f"carrier(s) {empty} are empty — an uninhabited sort satisfies every congruence "
            "clause vacuously (§7.80)", empty_sorts=empty)
    for sort, xs in pres.carriers.items():
        try:
            distinct = len(set(xs))
        except TypeError as exc:
            raise PresentationRefusal(
                f"carrier {sort!r} contains an unhashable element — the declared reduct enumerates "
                "its carriers, and an element must be usable as a domain key", sort=sort) from exc
        if distinct != len(xs):
            raise PresentationRefusal(
                f"carrier {sort!r} repeats an element — an explicitly enumerated carrier is a "
                "roster, not a multiset", sort=sort, declared=len(xs), distinct=distinct)
    stray = tuple(sorted(s for s in pres.rigid if s not in pres.carriers))
    if stray:
        raise PresentationRefusal(f"rigid sort(s) {stray} are not in the declared sort roster",
                                  undeclared_rigid=stray)
    if not pres.operations:
        raise EmptySortRefusal(
            "the operation roster is empty — no axis is declared, so no descent obligation exists",
            sorts=pres.sorts)
    names: Dict[str, str] = {}
    for op in pres.operations:
        if not isinstance(op.name, str) or not op.name:
            raise PresentationRefusal(f"an operation carries a non-string name {op.name!r}")
        if not isinstance(op.axis, str) or not op.axis:
            raise PresentationRefusal(f"operation {op.name!r} carries a non-string axis {op.axis!r}",
                                      operation=op.name)
        if op.name in names:
            raise PresentationRefusal(
                f"operation name {op.name!r} is claimed twice (axes {names[op.name]!r} and "
                f"{op.axis!r}) — a contextual witness names its operations, so a name is registered "
                "once (§7.71)", operation=op.name, axes_claiming=(names[op.name], op.axis))
        names[op.name] = op.axis
        if not op.arg_sorts:
            raise PresentationRefusal(f"operation {op.name!r} is nullary — the note's operations "
                                      "are finitary with at least one argument", operation=op.name)
        for s in op.arg_sorts + (op.result_sort,):
            if s not in pres.carriers:
                raise PresentationRefusal(
                    f"operation {op.name!r} names undeclared sort {s!r}", operation=op.name,
                    undeclared_sort=s)
        result_carrier = set(pres.carriers[op.result_sort])
        arg_carriers = [set(pres.carriers[s]) for s in op.arg_sorts]
        for args, value in op.table.items():
            if not isinstance(args, tuple) or len(args) != len(op.arg_sorts):
                raise PresentationRefusal(
                    f"operation {op.name!r} has domain key {args!r} of the wrong shape (expected a "
                    f"{len(op.arg_sorts)}-tuple)", operation=op.name, key=args)
            for i, (a, carrier) in enumerate(zip(args, arg_carriers)):
                if a not in carrier:
                    raise PresentationRefusal(
                        f"operation {op.name!r} has domain key {args!r} whose coordinate {i} is "
                        f"outside carrier {op.arg_sorts[i]!r}", operation=op.name, key=args,
                        position=i)
            if value not in result_carrier:
                raise PresentationRefusal(
                    f"operation {op.name!r} sends {args!r} outside carrier {op.result_sort!r}",
                    operation=op.name, key=args, value=value)


def require_axes(pres: Presentation, axes: Optional[Sequence[str]]) -> Tuple[str, ...]:
    """Normalize and validate the selected axis set S. `None` means every declared axis."""
    if axes is None:
        return pres.axes
    chosen = tuple(axes)
    if not chosen:
        raise AxisRosterRefusal(
            "the selected axis set is empty — Core_∅(E) = E is true but reports a vacuous positive "
            "verdict (§7.80); declare the axes the quotient must carry", declared=pres.axes)
    if len(set(chosen)) != len(chosen):
        raise AxisRosterRefusal(f"the selected axis set {chosen} repeats an axis", selected=chosen)
    undeclared = tuple(a for a in chosen if a not in pres.axes)
    if undeclared:
        raise AxisRosterRefusal(
            f"axis/axes {undeclared} are not declared by any operation", selected=chosen,
            undeclared=undeclared, declared=pres.axes)
    return chosen


# ---- typed equivalence families (Eqv(P), note §3) ----------------------------------------------

@dataclass(frozen=True)
class TypedPartition:
    """A typed equivalence family θ = (θ_s) (2.1), as one canonical block roster per sort. Blocks
    are ordered by the first declared carrier position they contain, so two partitions are equal
    exactly when they identify the same pairs."""
    blocks: Dict[str, Tuple[FrozenSet, ...]]

    def __post_init__(self) -> None:
        object.__setattr__(self, "_index", {
            s: {x: i for i, blk in enumerate(bs) for x in blk}
            for s, bs in self.blocks.items()})

    def block_of(self, sort: str, x: Any) -> int:
        return self._index[sort][x]                       # type: ignore[attr-defined]

    def related(self, sort: str, x: Any, y: Any) -> bool:
        idx = self._index[sort]                           # type: ignore[attr-defined]
        return idx[x] == idx[y]

    def n_blocks(self, sort: Optional[str] = None) -> int:
        if sort is not None:
            return len(self.blocks[sort])
        return sum(len(bs) for bs in self.blocks.values())

    def refines(self, other: "TypedPartition") -> bool:
        """θ ⊆ φ — a finer quotient carrying more state (3.2)."""
        for sort, bs in self.blocks.items():
            for blk in bs:
                if len({other.block_of(sort, x) for x in blk}) != 1:
                    return False
        return True


def _canonical(carrier: Sequence[Any], label: Dict[Any, Any]) -> Tuple[FrozenSet, ...]:
    order: Dict[Any, int] = {}
    for x in carrier:
        if label[x] not in order:
            order[label[x]] = len(order)
    groups: List[List[Any]] = [[] for _ in range(len(order))]
    for x in carrier:
        groups[order[label[x]]].append(x)
    return tuple(frozenset(g) for g in groups)


def _partition(pres: Presentation, label: Dict[str, Dict[Any, Any]]) -> TypedPartition:
    return TypedPartition(blocks={s: _canonical(pres.carriers[s], label[s]) for s in pres.sorts})


def discrete(pres: Presentation) -> TypedPartition:
    """Equality on every sort — the bottom of Con_S(P) (Thm 3.1)."""
    require_presentation(pres)
    return _partition(pres, {s: {x: x for x in pres.carriers[s]} for s in pres.sorts})


def indiscrete(pres: Presentation) -> TypedPartition:
    """The TOP OF Eqv(P): one block per quotientable sort, equality on the rigid sorts. This is the
    may-identify ceiling whose core is β_S (3.3) — it is NOT generally an S-congruence itself."""
    require_presentation(pres)
    return _partition(pres, {s: {x: (0 if s not in pres.rigid else x) for x in pres.carriers[s]}
                             for s in pres.sorts})


def relation_from_blocks(pres: Presentation,
                         spec: Dict[str, Iterable[Iterable[Any]]]) -> TypedPartition:
    """A typed relation from explicit blocks; sorts omitted from `spec` get equality."""
    require_presentation(pres)
    label: Dict[str, Dict[Any, Any]] = {}
    for sort in pres.sorts:
        label[sort] = {x: ("=", x) for x in pres.carriers[sort]}
        for i, blk in enumerate(spec.get(sort, ())):
            for x in blk:
                if x not in label[sort]:
                    raise RelationRefusal(
                        f"block {i} of sort {sort!r} names {x!r}, which is not in the carrier",
                        sort=sort, element=x)
                label[sort][x] = ("blk", i)
    rel = _partition(pres, label)
    require_relation(pres, rel)
    return rel


def relation_from_pairs(pres: Presentation,
                        pairs: Iterable[Tuple[str, Any, Any]]) -> TypedPartition:
    """The equivalence closure of the declared pairs (sort, x, y); equality elsewhere."""
    require_presentation(pres)
    label: Dict[str, Dict[Any, Any]] = {s: {x: x for x in pres.carriers[s]} for s in pres.sorts}
    for sort, x, y in pairs:
        if sort not in label:
            raise RelationRefusal(f"pair names undeclared sort {sort!r}", sort=sort)
        if x not in label[sort] or y not in label[sort]:
            raise RelationRefusal(f"pair ({x!r}, {y!r}) leaves carrier {sort!r}",
                                  sort=sort, left=x, right=y)
        a, b = label[sort][x], label[sort][y]
        if a != b:
            for z in pres.carriers[sort]:
                if label[sort][z] == b:
                    label[sort][z] = a
    rel = _partition(pres, label)
    require_relation(pres, rel)
    return rel


def meet(pres: Presentation, *relations: TypedPartition) -> TypedPartition:
    """The sortwise intersection — every nonempty meet in Con_S(P) (Thm 3.1). NOTE that the meet of
    one-axis CORES is not the joint core: (4.10) is false and (4.11) is the correct formula."""
    require_presentation(pres)
    if not relations:
        raise RelationRefusal("the empty meet is not the sortwise intersection — it is the top "
                              "β_S (Thm 3.1); call `beta(...)` for it")
    for rel in relations:
        require_relation(pres, rel)
    return _partition(pres, {
        s: {x: tuple(rel.block_of(s, x) for rel in relations) for x in pres.carriers[s]}
        for s in pres.sorts})


def pairs_of(pres: Presentation, rel: TypedPartition) -> Tuple[Tuple[str, Any, Any], ...]:
    """The distinct related pairs (sort, x, y) in declared carrier order — a relation as a pair set."""
    out: List[Tuple[str, Any, Any]] = []
    for sort in pres.sorts:
        carrier = pres.carriers[sort]
        for i, x in enumerate(carrier):
            for y in carrier[i + 1:]:
                if rel.related(sort, x, y):
                    out.append((sort, x, y))
    return tuple(out)


def require_relation(pres: Presentation, rel: TypedPartition) -> None:
    """Membership in Eqv(P): a genuine partition of every declared carrier, equality on the rigid
    sorts. Parameterized so a gate can feed it a malformed relation (§7.82)."""
    require_presentation(pres)
    if tuple(rel.blocks) != pres.sorts:
        raise RelationRefusal(
            f"the relation's sorts {tuple(rel.blocks)} do not match the declared roster "
            f"{pres.sorts}", relation_sorts=tuple(rel.blocks), declared_sorts=pres.sorts)
    for sort in pres.sorts:
        carrier = pres.carriers[sort]
        seen: List[Any] = []
        for blk in rel.blocks[sort]:
            if not blk:
                raise RelationRefusal(f"sort {sort!r} carries an empty block", sort=sort)
            seen.extend(blk)
        if sorted(map(repr, seen)) != sorted(map(repr, carrier)):
            raise RelationRefusal(
                f"the blocks of sort {sort!r} are not a partition of its carrier "
                f"({len(seen)} block members vs {len(carrier)} carrier elements)",
                sort=sort, block_members=len(seen), carrier_size=len(carrier))
        if sort in pres.rigid:
            big = tuple(sorted(map(repr, blk)) for blk in rel.blocks[sort] if len(blk) > 1)
            if big:
                raise RelationRefusal(
                    f"rigid sort {sort!r} is not diagonal — Eqv(P) is the family of relations that "
                    "are EQUALITY on the rigid sorts (note §3)", sort=sort, collapsed=big)


# ---- typed one-hole contexts (3.5) ---------------------------------------------------------------

@dataclass(frozen=True)
class ContextStep:
    """One layer of a one-hole context: an operation, the argument slot the hole occupies, and the
    FIXED parameters filling the remaining slots in order."""
    operation: str
    hole_index: int
    parameters: Tuple[Any, ...]

    def fill(self, x: Any) -> Tuple[Any, ...]:
        return self.parameters[:self.hole_index] + (x,) + self.parameters[self.hole_index:]


@dataclass(frozen=True)
class Context:
    """A typed one-hole S-context C[-]: s ⇝ t (3.5) — a finite well-typed partial term built from
    Σ_S, one hole of sort s, and fixed parameters from P. `steps` are applied INNERMOST FIRST; the
    empty tuple is the identity context, which (3.8a) includes."""
    hole_sort: str
    steps: Tuple[ContextStep, ...] = ()

    @property
    def depth(self) -> int:
        """The construction depth of (9.1)–(9.3)."""
        return len(self.steps)


def apply_context(pres: Presentation, ctx: Context, x: Any) -> Tuple[bool, Any, str]:
    """Evaluate C[x]: returns (C[x]↓, the value or None, the result sort)."""
    by_name = {op.name: op for op in pres.operations}
    sort = ctx.hole_sort
    if x not in pres.carriers[sort]:
        raise RelationRefusal(f"{x!r} is not in carrier {sort!r}", sort=sort, element=x)
    value = x
    for step in ctx.steps:
        op = by_name.get(step.operation)
        if op is None:
            raise PresentationRefusal(f"context names undeclared operation {step.operation!r}",
                                      operation=step.operation)
        args = step.fill(value)
        if args not in op.table:
            return False, None, op.result_sort
        value = op.table[args]
        sort = op.result_sort
    return True, value, sort


# ---- Def 2.1, componentwise and verbatim ----------------------------------------------------------

@dataclass(frozen=True)
class Violation:
    """One failed clause of Def 2.1, citing the equation it broke and the tuples that broke it."""
    clause: str
    operation: Optional[str]
    axis: Optional[str]
    sort: str
    left: Any
    right: Any
    detail: str


@dataclass(frozen=True)
class CongruenceReport:
    holds: bool
    axes: Tuple[str, ...]
    violations: Tuple[Violation, ...]


def is_congruence(pres: Presentation, rel: TypedPartition,
                  axes: Optional[Sequence[str]] = None) -> CongruenceReport:
    """Definition 2.1 checked COMPONENTWISE and verbatim: for every f ∈ Σ_S and every pair of
    componentwise-related tuples, (2.2) exact-domain saturation and (2.3) value compatibility, plus
    (2.1)(1) rigid diagonality. A (2.3) failure at a RIGID target is reported as (2.4) — the
    protected-coordinate clause θ_s ⊆ ker λ.

    Deliberately independent of the one-hole machinery `core`/`congruence_hull` refine with: this
    is the route the integrity rung re-verifies their output against."""
    require_presentation(pres)
    require_relation(pres, rel)
    chosen = require_axes(pres, axes)
    violations: List[Violation] = []

    for sort in pres.rigid:
        for blk in rel.blocks[sort]:
            if len(blk) > 1:                     # unreachable via require_relation; kept explicit
                members = tuple(sorted(map(repr, blk)))
                violations.append(Violation(CLAUSE_RIGID, None, None, sort, members[0],
                                            members[1], "rigid sort is not diagonal"))

    for op in pres.ops_of(chosen):
        related_pairs = [
            [(x, y) for x in pres.carriers[s] for y in pres.carriers[s] if rel.related(s, x, y)]
            for s in op.arg_sorts]
        for combo in itertools.product(*related_pairs):
            left = tuple(p[0] for p in combo)
            right = tuple(p[1] for p in combo)
            in_l, in_r = left in op.table, right in op.table
            if in_l != in_r:
                violations.append(Violation(
                    CLAUSE_DOMAIN, op.name, op.axis, op.result_sort, left, right,
                    f"{op.name}{left!r} is {'defined' if in_l else 'undefined'} while "
                    f"{op.name}{right!r} is {'defined' if in_r else 'undefined'} — (2.2) exact-"
                    "domain saturation puts a legal continuation and a refusal in one class"))
                continue
            if in_l and not rel.related(op.result_sort, op.table[left], op.table[right]):
                clause = CLAUSE_PROTECTED if op.result_sort in pres.rigid else CLAUSE_VALUE
                violations.append(Violation(
                    clause, op.name, op.axis, op.result_sort, left, right,
                    f"{op.name}{left!r} = {op.table[left]!r} is not related to "
                    f"{op.name}{right!r} = {op.table[right]!r}"))
    return CongruenceReport(holds=not violations, axes=chosen, violations=tuple(violations))


# ---- Theorem 2.2: the exact quotient-descent criterion ---------------------------------------------

@dataclass(frozen=True)
class Descent:
    """The quotient ledger P/θ of Theorem 2.2 with its descended operations (2.7). Carriers are the
    canonical BLOCK INDICES of θ; `q` is the quotient map q_θ (2.6), which preserves and reflects
    definedness by construction."""
    quotient: Presentation
    theta: TypedPartition
    axes: Tuple[str, ...]

    def q(self, sort: str, x: Any) -> int:
        return self.theta.block_of(sort, x)


def descend(pres: Presentation, theta: TypedPartition,
            axes: Optional[Sequence[str]] = None) -> Descent:
    """Theorem 2.2: build the unique exact partial operation on P/θ (2.7). Refuses when θ is not a
    strong S-congruence — the theorem's whole content is that descent and Def 2.1 are the same
    condition, so a non-congruence has no descended ledger to return."""
    report = is_congruence(pres, theta, axes)
    if not report.holds:
        first = report.violations[0]
        raise RelationRefusal(
            f"the relation is not a strong {report.axes}-congruence: clause ({first.clause}) fails "
            f"at {first.detail} — Theorem 2.2 gives a descended operation exactly for strong "
            "congruences", clause=first.clause, failing_operation=first.operation,
            violations=len(report.violations))
    carriers = {s: tuple(range(len(theta.blocks[s]))) for s in pres.sorts}
    rigid = frozenset(pres.rigid)
    ops: List[Operation] = []
    for op in pres.ops_of(report.axes):
        table: Dict[Tuple[Any, ...], Any] = {}
        for args, value in op.table.items():
            key = tuple(theta.block_of(s, a) for s, a in zip(op.arg_sorts, args))
            image = theta.block_of(op.result_sort, value)
            prior = table.get(key)
            require(prior is None or prior == image, AxisCongruenceIntegrityError,
                    "the descended operation (2.7) is representative-independent (Thm 2.2)",
                    f"{op.name} sends quotient tuple {key!r} to both {prior!r} and {image!r}",
                    operation=op.name, quotient_key=key, images=(prior, image))
            table[key] = image
        ops.append(Operation(name=op.name, axis=op.axis, arg_sorts=op.arg_sorts,
                             result_sort=op.result_sort, table=table))
    quotient = presentation(carriers, ops, rigid)
    return Descent(quotient=quotient, theta=theta, axes=report.axes)


# ---- the contextual core (Thm 3.2) via the Theorem 4.4 fair sweep -----------------------------------

@dataclass(frozen=True)
class ForcedSplit:
    """One element of 𝔉_S(E) = E \\ Core_S(E) (3.12) with the FINITE CONTEXTUAL WITNESS Cor 3.3
    item 2 guarantees: a typed S-context defined at exactly one of x, y, or defined at both and
    returning E-inequivalent values. The witness is the whole content of the corollary — it names
    a distinction EVERY exact refinement must make, not merely one workable refinement."""
    sort: str
    left: Any
    right: Any
    context: Context
    kind: str
    left_defined: bool
    right_defined: bool
    left_value: Any
    right_value: Any
    value_sort: str


@dataclass(frozen=True)
class CoreResult:
    """Core_S(E) with the record of how it was reached."""
    axes: Tuple[str, ...]
    seed: TypedPartition
    core: TypedPartition
    forced: Tuple[ForcedSplit, ...]
    strict_steps: int
    bound: int
    sweeps: int

    @property
    def bound_met(self) -> bool:
        return self.strict_steps <= self.bound


def _slots(pres: Presentation, ops: Sequence[Operation]) -> Dict[str, Tuple[Any, ...]]:
    """Every depth-1 typed one-hole context (3.5), grouped by hole sort, enumerated in DECLARED
    order (operations, then hole slot, then parameters in carrier order) so the witness a split
    reports is canonical rather than iteration-order noise."""
    out: Dict[str, List[Any]] = {s: [] for s in pres.sorts}
    for op in ops:
        for i, s in enumerate(op.arg_sorts):
            others = op.arg_sorts[:i] + op.arg_sorts[i + 1:]
            for params in itertools.product(*(pres.carriers[t] for t in others)):
                out[s].append((op, i, params))
    return {s: tuple(v) for s, v in out.items()}


def _key(carrier_pos: Dict[Any, int], x: Any, y: Any) -> Tuple[Any, Any]:
    return (x, y) if carrier_pos[x] <= carrier_pos[y] else (y, x)


def _refine_pass(pres: Presentation, slots: Dict[str, Tuple[Any, ...]],
                 label: Dict[str, Dict[Any, int]], witness: Dict[Tuple[str, Any, Any], Context],
                 positions: Dict[str, Dict[Any, int]]) -> bool:
    """One application of Φ, the depth-1 one-hole refinement whose greatest fixed point below E is
    Core_S(E). Returns whether the partition strictly refined, and records a canonical contextual
    witness for every pair separated by this pass.

    Contexts compose, so the fixed point of the DEPTH-1 refinement is the full contextual relation
    (3.7)–(3.8) — this is the (9.1)–(9.2) depth filtration read as an algorithm, and it is why the
    finite reduct discharges the contextual quantification without enumerating contexts."""
    changed = False
    for sort in pres.sorts:
        if sort in pres.rigid:                       # rigid sorts are diagonal and stay diagonal
            continue
        sort_slots = slots[sort]
        if not sort_slots:
            continue
        sig: Dict[Any, Tuple[Any, ...]] = {}
        for x in pres.carriers[sort]:
            row: List[Any] = []
            for op, i, params in sort_slots:
                args = params[:i] + (x,) + params[i:]
                if args in op.table:
                    row.append((True, label[op.result_sort][op.table[args]]))
                else:
                    row.append((False, None))
            sig[x] = tuple(row)
        new_label: Dict[Any, Any] = {x: (label[sort][x], sig[x]) for x in pres.carriers[sort]}
        if len(set(new_label.values())) == len(set(label[sort].values())):
            continue
        changed = True
        carrier = pres.carriers[sort]
        for a, x in enumerate(carrier):
            for y in carrier[a + 1:]:
                if label[sort][x] != label[sort][y] or sig[x] == sig[y]:
                    continue
                j = next(k for k in range(len(sort_slots)) if sig[x][k] != sig[y][k])
                op, i, params = sort_slots[j]
                step = ContextStep(operation=op.name, hole_index=i, parameters=params)
                dx, dy = sig[x][j][0], sig[y][j][0]
                if dx != dy:
                    ctx = Context(hole_sort=sort, steps=(step,))
                else:
                    ux = op.table[params[:i] + (x,) + params[i:]]
                    uy = op.table[params[:i] + (y,) + params[i:]]
                    sub = witness[(op.result_sort,) + _key(positions[op.result_sort], ux, uy)]
                    ctx = Context(hole_sort=sort, steps=(step,) + sub.steps)
                witness.setdefault((sort,) + _key(positions[sort], x, y), ctx)
        order: Dict[Any, int] = {}
        for x in carrier:
            if new_label[x] not in order:
                order[new_label[x]] = len(order)
        label[sort] = {x: order[new_label[x]] for x in carrier}
    return changed


def core(pres: Presentation, seed: Optional[TypedPartition] = None,
         axes: Optional[Sequence[str]] = None) -> CoreResult:
    """Core_S(E) — the unique greatest strong S-congruence contained in E (Thm 3.2, (3.9)),
    computed by the Theorem 4.4 FAIR SWEEP (4.17): full passes of the one-axis interiors
    I_m ⋯ I_1 iterated to the common fixed point E_ω (4.18). `seed=None` means the indiscrete
    ceiling, whose core is β_S.

    Returns the core, the forced-split set 𝔉_S(E) with a finite contextual witness per pair
    (Cor 3.3), and the strict-split count beside the note's own bound (4.19)."""
    require_presentation(pres)
    chosen = require_axes(pres, axes)
    seed_rel = indiscrete(pres) if seed is None else seed
    require_relation(pres, seed_rel)

    positions = {s: {x: i for i, x in enumerate(pres.carriers[s])} for s in pres.sorts}
    label = {s: {x: seed_rel.block_of(s, x) for x in pres.carriers[s]} for s in pres.sorts}
    witness: Dict[Tuple[str, Any, Any], Context] = {}
    for sort in pres.sorts:                     # seed stage: E-inequivalent pairs, identity context
        carrier = pres.carriers[sort]
        for a, x in enumerate(carrier):
            for y in carrier[a + 1:]:
                if not seed_rel.related(sort, x, y):
                    witness[(sort,) + _key(positions[sort], x, y)] = Context(hole_sort=sort)

    axis_slots = {ax: _slots(pres, pres.ops_of((ax,))) for ax in chosen}
    strict_steps = 0
    sweeps = 0
    while True:
        before = {s: dict(label[s]) for s in pres.sorts}
        for ax in chosen:                                  # I_ax, iterated to its own fixed point
            while _refine_pass(pres, axis_slots[ax], label, witness, positions):
                strict_steps += 1
        sweeps += 1
        if all(before[s] == label[s] for s in pres.sorts):
            break

    result_rel = _partition(pres, label)
    forced: List[ForcedSplit] = []
    for sort, x, y in pairs_of(pres, seed_rel):
        if result_rel.related(sort, x, y):
            continue
        ctx = witness[(sort,) + _key(positions[sort], x, y)]
        dx, vx, vsort = apply_context(pres, ctx, x)
        dy, vy, _ = apply_context(pres, ctx, y)
        forced.append(ForcedSplit(
            sort=sort, left=x, right=y, context=ctx,
            kind=WITNESS_DEFINEDNESS if dx != dy else WITNESS_VALUE,
            left_defined=dx, right_defined=dy, left_value=vx, right_value=vy, value_sort=vsort))

    result = CoreResult(axes=chosen, seed=seed_rel, core=result_rel, forced=tuple(forced),
                        strict_steps=strict_steps, sweeps=sweeps,
                        bound=sum(max(len(pres.carriers[s]) - 1, 0) for s in pres.quotientable))
    verify_core(pres, result)
    return result


def verify_core(pres: Presentation, result: CoreResult) -> None:
    """Theorem 3.2's certificate, RE-CHECKED from the returned record alone — the integrity rung
    (§7.75) as a callable a gate can feed a forged record (§7.82: a gate can only certify a check
    it can feed). Four independent properties:

      (a) the core is a strong S-congruence, by the COMPONENTWISE Def 2.1 route — independent of
          the one-hole refinement that produced it;
      (b) Core_S(E) ⊆ E, the identity context (3.8a);
      (c) 𝔉_S(E) is exactly E \\ Core_S(E) (3.12), and every listed witness, RE-APPLIED here,
          separates its pair in the sense of Cor 3.3 item 2 — a Core that is merely SOME exact
          refinement fails this, because its extra splits carry no separating context;
      (d) the strict-split count respects the note's own bound (4.19)."""
    require_presentation(pres)
    require_relation(pres, result.core)
    require_relation(pres, result.seed)
    report = is_congruence(pres, result.core, result.axes)
    require(report.holds, AxisCongruenceIntegrityError,
            "Core_S(E) is a strong S-congruence (Thm 3.2), verified by the INDEPENDENT "
            "componentwise Def 2.1 route",
            "; ".join(v.detail for v in report.violations[:2]),
            failing_clauses=tuple(v.clause for v in report.violations))
    require(result.core.refines(result.seed), AxisCongruenceIntegrityError,
            "Core_S(E) ⊆ E — the identity context (3.8a)",
            "the core identifies a pair the seed does not")
    split = tuple(p for p in pairs_of(pres, result.seed)
                  if not result.core.related(p[0], p[1], p[2]))
    listed = tuple((f.sort, f.left, f.right) for f in result.forced)
    require(listed == split, AxisCongruenceIntegrityError,
            "𝔉_S(E) = E \\ Core_S(E) exactly (3.12)",
            f"{len(listed)} forced splits listed for {len(split)} split E-pairs",
            listed=len(listed), split_pairs=len(split))
    for f in result.forced:
        dx, vx, vsort = apply_context(pres, f.context, f.left)
        dy, vy, _ = apply_context(pres, f.context, f.right)
        separates = (dx != dy) or not result.seed.related(vsort, vx, vy)
        require(separates, AxisCongruenceIntegrityError,
                "every forced split carries a context that SEPARATES it (Cor 3.3 item 2)",
                f"the witness for ({f.left!r}, {f.right!r}) at sort {f.sort!r} is defined at both "
                f"and returns E-EQUIVALENT values {vx!r}, {vy!r}",
                sort=f.sort, left=f.left, right=f.right, context_depth=f.context.depth)
        require((dx, dy) == (f.left_defined, f.right_defined)
                and f.kind == (WITNESS_DEFINEDNESS if dx != dy else WITNESS_VALUE),
                AxisCongruenceIntegrityError,
                "a forced split's reported definedness and witness kind match the re-applied "
                "context (Cor 3.3 item 2's two disjuncts)",
                f"reported {(f.left_defined, f.right_defined, f.kind)} vs observed "
                f"{(dx, dy, WITNESS_DEFINEDNESS if dx != dy else WITNESS_VALUE)}",
                sort=f.sort, left=f.left, right=f.right)
    require(result.strict_steps <= result.bound, AxisCongruenceIntegrityError,
            "the fair sweep's strict partition-splitting steps respect the note's bound (4.19)",
            f"{result.strict_steps} strict steps exceed Σ_s max(|P_s|-1, 0) = {result.bound}",
            strict_steps=result.strict_steps, bound_4_19=result.bound)


def beta(pres: Presentation, axes: Optional[Sequence[str]] = None) -> TypedPartition:
    """β_S (3.3) — the greatest equivalence through which every selected axis descends exactly, and
    the top of Con_S(P). P/β_S is the terminal coarsest exact S-quotient (3.4). It is generally NOT
    the indiscrete relation: partial domains, typing, and rigid labels force it to retain
    distinctions."""
    return core(pres, indiscrete(pres), axes).core


def forced_splits(pres: Presentation, seed: TypedPartition,
                  axes: Optional[Sequence[str]] = None) -> Tuple[ForcedSplit, ...]:
    """𝔉_S(E) (3.12) with its finite contextual witnesses — Corollary 3.3's forced DECLARATIONS of
    an axis extension."""
    return core(pres, seed, axes).forced


# ---- the congruence hull (3.14) and its existence boundary (3.13) -------------------------------

@dataclass(frozen=True)
class HullObstruction:
    """Why no exact S-coarsening of E exists — the concrete form of (3.13) failing. Proper partial
    domains and protected labels are the two sources the note names; further collapse cannot repair
    either (note §3.2, last paragraph)."""
    kind: str
    sort: str
    left: Any
    right: Any
    operation: Optional[str]
    hole_index: Optional[int]
    parameters: Optional[Tuple[Any, ...]]
    detail: str


@dataclass(frozen=True)
class HullResult:
    """Cg_S(E) or the typed verdict that it does not exist. `verdict` is a SEMANTIC disposition —
    a value in this drawer's codomain, never an exception (§7.72): "the requested exact quotient is
    absent" is a mathematical fact about the request, not a complaint about the input."""
    verdict: str
    axes: Tuple[str, ...]
    seed: TypedPartition
    hull: Optional[TypedPartition]
    obstruction: Optional[HullObstruction]
    admissible: bool


def congruence_hull(pres: Presentation, seed: TypedPartition,
                    axes: Optional[Sequence[str]] = None) -> HullResult:
    """Cg_S(E) (3.14) — the least strong S-congruence containing E, by upward closure: propagate the
    requested equations through Σ_S until stable. E is read as MUST-IDENTIFY DATA, so the result is
    a COARSENING (3.15), and every exact quotient retaining E's identifications factors through it.

    Existence is exactly (3.13) E ⊆ β_S. This function computes the verdict TWICE by independent
    routes — upward closure here, the downward `beta` there — and the integrity rung requires them
    to agree."""
    require_presentation(pres)
    chosen = require_axes(pres, axes)
    require_relation(pres, seed)
    ops = pres.ops_of(chosen)
    slots = _slots(pres, ops)
    label = {s: {x: seed.block_of(s, x) for x in pres.carriers[s]} for s in pres.sorts}

    def related(sort: str, x: Any, y: Any) -> bool:
        return label[sort][x] == label[sort][y]

    obstruction: Optional[HullObstruction] = None
    changed = True
    while changed and obstruction is None:
        changed = False
        for sort in pres.sorts:
            carrier = pres.carriers[sort]
            for op, i, params in slots[sort]:
                for a, x in enumerate(carrier):
                    for y in carrier[a + 1:]:
                        if not related(sort, x, y):
                            continue
                        ax_, ay_ = params[:i] + (x,) + params[i:], params[:i] + (y,) + params[i:]
                        dx, dy = ax_ in op.table, ay_ in op.table
                        if dx != dy:
                            obstruction = HullObstruction(
                                kind=OBSTRUCTION_DOMAIN, sort=op.result_sort, left=x, right=y,
                                operation=op.name, hole_index=i, parameters=params,
                                detail=f"the requested identification of {x!r} and {y!r} makes "
                                       f"{op.name} defined on one side only — (2.2) cannot be "
                                       "repaired by further collapse")
                            break
                        if not dx:
                            continue
                        ux, uy = op.table[ax_], op.table[ay_]
                        if related(op.result_sort, ux, uy):
                            continue
                        if op.result_sort in pres.rigid:
                            obstruction = HullObstruction(
                                kind=OBSTRUCTION_RIGID, sort=op.result_sort, left=ux, right=uy,
                                operation=op.name, hole_index=i, parameters=params,
                                detail=f"the requested identification forces the distinct rigid "
                                       f"values {ux!r} and {uy!r} of sort {op.result_sort!r} "
                                       "together — the protected-label boundary (2.4)")
                            break
                        keep, drop = label[op.result_sort][ux], label[op.result_sort][uy]
                        for z in pres.carriers[op.result_sort]:
                            if label[op.result_sort][z] == drop:
                                label[op.result_sort][z] = keep
                        changed = True
                    if obstruction is not None:
                        break
                if obstruction is not None:
                    break
            if obstruction is not None:
                break

    if obstruction is not None:
        result = HullResult(verdict=HULL_ABSENT, axes=chosen, seed=seed, hull=None,
                            obstruction=obstruction, admissible=False)
    else:
        result = HullResult(verdict=HULL_EXISTS, axes=chosen, seed=seed,
                            hull=_partition(pres, label), obstruction=None, admissible=True)
    verify_hull(pres, result)
    return result


def verify_hull(pres: Presentation, result: HullResult) -> None:
    """The hull certificate, RE-CHECKED from the returned record alone — the integrity rung (§7.75)
    as a callable a gate can feed a forged record (§7.82).

      (a) THE TWO-ROUTE IDENTITY. The verdict produced by UPWARD CLOSURE must agree with the
          DOWNWARD test (3.13) E ⊆ β_S, recomputed here from `beta`. Two independent computations
          of one boundary; the residual is the verification.
      (b) On HULL_EXISTS: the hull is a strong S-congruence by the componentwise Def 2.1 route and
          RETAINS every requested identification, E ⊆ Cg_S(E) (3.15).
      (c) On HULL_ABSENT: an obstruction of a declared kind is present and no hull is returned —
          the absence is a VALUE, and it carries its reason."""
    require_presentation(pres)
    require_relation(pres, result.seed)
    admissible = result.seed.refines(beta(pres, result.axes))
    require((result.verdict == HULL_EXISTS) == admissible, AxisCongruenceIntegrityError,
            "the hull's existence verdict agrees with (3.13) E ⊆ β_S — two independent routes "
            "(upward closure vs the downward core)",
            f"the record says {result.verdict} while E ⊆ β_S is {admissible}",
            verdict=result.verdict, admissible_by_beta=admissible)
    require(result.admissible == admissible, AxisCongruenceIntegrityError,
            "the record's `admissible` field is the recomputed (3.13) test",
            f"record says {result.admissible}, E ⊆ β_S is {admissible}")
    if result.verdict == HULL_EXISTS:
        require(result.hull is not None and result.obstruction is None,
                AxisCongruenceIntegrityError,
                "HULL_EXISTS returns the hull and no obstruction (3.14)",
                f"hull={result.hull is not None}, obstruction={result.obstruction is not None}")
        report = is_congruence(pres, result.hull, result.axes)
        require(report.holds, AxisCongruenceIntegrityError,
                "Cg_S(E) is a strong S-congruence (3.14), verified by the INDEPENDENT "
                "componentwise Def 2.1 route",
                "; ".join(v.detail for v in report.violations[:2]),
                failing_clauses=tuple(v.clause for v in report.violations))
        require(result.seed.refines(result.hull), AxisCongruenceIntegrityError,
                "E ⊆ Cg_S(E) — the hull RETAINS the requested identifications (3.15)",
                "the hull separates a pair the request identifies")
    else:
        require(result.hull is None and result.obstruction is not None
                and result.obstruction.kind in (OBSTRUCTION_DOMAIN, OBSTRUCTION_RIGID),
                AxisCongruenceIntegrityError,
                "HULL_ABSENT returns no hull and names its obstruction (§3.2's two sources)",
                f"hull={result.hull is not None}, obstruction="
                f"{None if result.obstruction is None else result.obstruction.kind}")
