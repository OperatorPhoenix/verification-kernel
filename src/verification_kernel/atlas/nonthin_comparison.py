"""atlas/nonthin_comparison.py — the nonthin realized comparison compositor, its augmented witness
obstructions, and typed totalization

(the s66 tier-1 translation of the MECHANICS development
`developments/NONTHIN_REALIZED_COMPARISONS_AND_TYPED_TOTALIZATION.md`, working-tree digest
3b4ab8bd9e361e76, dated 2026-07-22; charter DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §3 item 6,
row 61. The note is WORKING_DRAFT authority, NOT an adopted MCH- theorem — its §10 final nonclaim
says so in as many words, and its review of record repeats it in the last superseding section — so
nothing here carries adoption authority. What this drawer IS: the note's own §9 "exact certificate
owed", paid executably and independently, plus the reads §9 does not ask for that the executable
side can supply — the exact minimality search behind §0's (1,2,1) measure, the nondiscrete-mediator
edge calculus, and the thin-case correspondence with the shipped `span_coherence` comparator.)

WHAT THE NOTE BUYS. A truth-valued comparison matrix remembers WHETHER an exact comparison exists.
It does not remember how many exist, or whether two endpoint-equal comparisons have different path
identity and provenance. Replacing every Boolean entry by an actual finite set (0.1) makes
multiplicity INTENDED PATH SEMANTICS rather than a composition defect (0.10) — and then the
question "do two routes agree?" splits into two questions the Boolean shadow cannot tell apart:

    do the two routes agree?              (the compositor mu is defined and lands where it should)
    do they agree FOR THE SAME REASON?    (every direct comparison has ONE connected family of
                                           factorizations — the boxed criterion (0.6))

THE CENTRAL CRITERION (Thm 1.2, boxed at (0.6)). The direct-comparison compositor
mu_{v,u}(a,c): (M_v (x) M_u)(a,c) -> M_{vu}(a,c) is BIJECTIVE if and only if the witness graph
W_{v,u}(a,c;p) is NONEMPTY and CONNECTED for every direct comparison p. Under augmented integral
homology (2.2) that is exactly the vanishing of the obstruction PAIR

    o_{-1}(p) = H~_{-1}(W_p; Z)   —   a direct comparison with NO factorization (surjectivity)
    o_0(p)    = H~_0(W_p; Z)      —   split factorization components (injectivity)

and (2.3)/(2.4) make both computable as exact integers on a finite graph: H~_{-1} is Z when the
graph is empty and 0 otherwise; H~_0 is Z^{q-1} for q > 0 components. The two degrees are
independent — "H~_0 alone misses empty label fibers, and H~_{-1} alone misses split label fibers"
(§2.1) — which is why this drawer reports the PAIR and never a single number.

THE DECLARED REDUCT (§7.69's instantiation-clause discipline). The note quantifies over finite
categories B, arbitrary finite fiber categories A_i, and profunctors valued in Set; the executable
works on a strictly smaller declared object, and NO statement in the note licenses the restriction,
so the clause is declared here and owed upstream:

  "On the base [2] = (i --u--> j --v--> k) with w = vu, with DISCRETE endpoint fibers A_i and A_k,
   with the mediator fiber A_j presented by a finite generating graph, and with the three
   comparison sets given as finite Set-valued matrices carrying provenance-distinct labels,
   Theorem 1.2, Corollary 2.1, Theorem 2.2, Theorem 3.2, Corollary 3.3, Corollary 3.4,
   Proposition 5.1, Corollary 5.2, Theorem 5.3, the (5.10)/(5.12) factorizations, and the
   Theorem 7.1 boundary are exact finite integer computations, and the compositor verdict is
   decided by exhaustive enumeration of the witness graph."

Three parts of that clause carry their own justification.

  DISCRETE ENDPOINTS. §5's representability theorems are STATED on discrete categories
    (Prop 5.1: "Let X, Y be finite sets regarded as discrete categories"), and Cor 3.3's census
    reads rows and columns of a matrix. The mediator is where the note's own content lives — the
    coend relations (1.7) are induced by arrows in A_j and by nothing else — so that is the fiber
    this drawer leaves general.
  THE MEDIATOR AS A GENERATING GRAPH. (1.7) says the declared edges "are exactly the GENERATING
    coend relations", and every read below consumes only pi_0 of the witness graph (1.8). pi_0 of
    a graph is determined by its generating edges, so composition-closure of the declared arrow
    set is not needed for any verdict this drawer computes — and is therefore not verified. See
    the NONCLAIMS.
  PROVENANCE-DISTINCT LABELS. The note's elements "retain every field declared to bear exact
    comparison identity" (§1.1). Executably that means a label DETERMINES its matrix entry: the
    same label may not appear in two cells of one matrix. This is the reduct's whole grip on
    "provenance-bound" — without it a witness triple (b,x,y) would not recover its mediator b, and
    the label fibers (1.9) would not be well defined.

NAME PROVENANCE (§7.71's register principle; the intake §4 homonym ledger, which flags these names
as EXPOSED). Three different objects in this program are called a comparator, and two are called
kappa. They are kept apart here BY NOTE CITATION, and this module deliberately does not offer a
module-level name `comparator` or `kappa` at all:

  `span_coherence.comparator` / its kappa_KJI (CARRIER_CHANGING_SPAN_COHERENCE.md §§2-3, the H91
    drawer) is the DIRECT-to-COMPOSITE inclusion C_KI -> P_KJI of a witnessed carrier-changing
    refinement tower. It is always injective, and its failure mode is the defect roster Omega.
  THIS module's `nonthin_compositor` / mu_{v,u} (NONTHIN_REALIZED_COMPARISONS §0 (0.4)) is the
    COMPOSITE-to-DIRECT map out of a coend. It is the arrow in the OPPOSITE direction between the
    analogous objects, it need not be injective OR surjective, and it need not exist at all.
  [A-35]'s kappa (FIXED_CARRIER_FOUR_CELL_PACKET_COMPARISON, intake row 35) is a third object — a
    fixed-carrier four-cell packet comparison — and is not implemented here.

  The two are not each other's inverse in general, and the exact relationship is MEASURED rather
  than assumed: see THE THIN-CASE CORRESPONDENCE below. Objects belonging to the compositor keep
  the `nonthin_` prefix or a witness-graph name; nothing here is called a comparator.

THE THIN-CASE CORRESPONDENCE (measured at build time; the gate ties it, and it is a finding about
the FORMAL side, not only about this drawer). A `span_coherence` tower I <= J <= K presents exactly
a note-shaped presentation: the three apices C_JI, C_KJ, C_KI are spans between the discrete
quotient fibers Q_I, Q_J, Q_K, hence Set-valued matrices by (3.11); each is THIN because the
injective apex leg is a mono; the coend of the two legs over the discrete Q_J is literally the
pullback apex P_KJI; and the canonical composition law is intersection — cmp(x, y) is the direct
class carried by the points of x whose image lies in y. That law is TOTAL exactly when Omega is
empty. Therefore, on every such presentation:

    span_coherence BIJECTIVE  <=>  every witness graph is a nonempty singleton  <=>  BIJECTIVE
    span_coherence INJECTIVE_ONLY  <=>  CLOSURE_FAILURE, with |Omega| undefined composable pairs

and H~_{-1} is identically zero there, because kappa's injectivity IS mu's surjectivity. The gap
is precise and worth naming upstream: `span_coherence`'s Omega is the note's §1.2 PRIOR CLOSURE
HAZARD ("no comparison function (1.3), hence no laxator, exists at all") and its §4.4 control 1,
NOT a (H~_{-1}, H~_0) obstruction. A tower with Omega != 0 does not have a lax functor whose
laxator fails to be invertible; it has no lax functor.

THE LAWS IMPLEMENTED (each cites the note's own equation numbers):

  (0.3)/(1.8)    the coend (M_v (x) M_u)(a,c) as pi_0 of the full witness graph (1.6)-(1.7)
  Thm 1.2 (0.6)  mu bijective <=> every label fiber (1.9) nonempty and connected
  Cor 2.1 (2.5)  the same verdict as the vanishing of the augmented obstruction pair (0.7)
  Thm 2.2 (2.7)  the augmented witness exact sequence, as its exact rank ledger
  §2.4           the Boolean support (2.12) and cardinality (2.13) shadows, and the (2.14) split
  §3.1-3.2       the minimal nonthin span plant (3.2)-(3.4), and Thm 3.2 / Cor 3.3's discrete-span
                 representability census on (3.11)
  §0's measure   the (1,2,1) minimality claim, as an exhaustive finite search over object counts
  Cor 3.4        endpoint evaluation is nonfaithful: End(rho) = End(beta) with rho != beta
  §4.1-4.4       the three composition controls and the two pre-lax controls, as typed verdicts
  Prop 5.1       companion <=> one singleton per source row; conjoint <=> one per target column
  Cor 5.2        the exact partial-graph census: companion <=> total; right rep <=> g_D bijective
  Thm 5.3        typed totalization IS companion completion, with (5.9)'s ordinary restriction
  (5.10)/(5.12)  the domain-span and transpose factorizations, and (5.13)'s variance table
  (7.1)/Thm 7.1  the multi-collage and the exact fibration boundary

DISPOSITION DISCIPLINE (§7.72's ladder, kept separate by construction):
  SEMANTIC   — the six compositor verdicts (BIJECTIVE, MISSING_FACTORIZATION,
               AMBIGUOUS_FACTORIZATION, MIXED_OBSTRUCTION, CLOSURE_FAILURE, BALANCE_FAILURE) and
               the representability flags. Values in this drawer's own codomain, never exceptions.
               The two PRE-LAX verdicts matter most: §4.4 says the witness-fiber theorem "begins
               only after the comparison maps satisfy closure, balance, units, and associativity",
               so a closure or balance failure is a statement ABOUT WELL-FORMED DECLARED DATA and
               belongs in the codomain — not in the exception channel, where it would read as the
               caller having handed the drawer something malformed.
  META-LEVEL — malformed presentations are declined through the exception channel as typed
               `AtlasRefusal` leaves with registered `NONTHIN_*` codes.
  INTEGRITY  — the theorem invariants this drawer asserts about its OWN output raise
               `NonthinComparisonIntegrityError` (a RuntimeError, deliberately outside the
               ValueError tree): the THREE-ROUTE agreement of the criterion, the (2.4) component
               rank identity computed twice, Thm 2.2's two exact-sequence identities, balancing's
               partition of the full graph into label fibers, Thm 3.2 against Prop 5.1, Cor 5.2
               against Prop 5.1, Thm 5.3's always-a-companion claim, and the (5.10)/(5.12)
               factorizations. The last three share a shape worth naming: they are THEOREM-
               CONSTANT on well-formed input, so a boolean field carrying them could never come
               out False. A field no valid input can falsify is an identity wearing a verdict's
               clothes; stating it on this rung is what keeps the distinction between a measured
               disposition and a proved one honest.

Every guard is an EXPLICIT raise; nothing rides `assert`, so the taxonomy is identical under
`python -O` (§4 ruling 5). Every load-bearing guard is a PARAMETERIZED FUNCTION of its inputs
(napkin 20c's s65 callable-guard clause, §7.82) so a gate can feed it poison. Exception messages
are ASCII; the Unicode mathematics lives in docstrings only. Exact arithmetic only — ints, tuples,
frozensets, and Fraction for the one linear-algebra route; no floats anywhere.

NONCLAIMS (the note's §10, restated as executable scope, plus the three this reduct adds).
The note does not claim, and this drawer does not compute:
  - that every Set-valued profunctor arises from realized mechanism paths;
  - that a DISCONNECTED FULL witness graph is a defect when its components carry distinct direct
    labels — the (1,2,1) plant's full graph is disconnected and exactly correct (§3.1), which is
    why `nonthin_compositor` decides on the LABEL FIBERS and never on the full graph;
  - that endpoint equality identifies mechanism, route, source, provenance, or packet identity;
  - that degrees -1 and 0 capture higher coherence beyond the TWO-STAGE compositor;
  - that tested state-pair graphs, path-factorization graphs, and cover nerves are one witness
    category (§2.2's three distinct witness categories must not be identified);
  - that set-level sufficient-view factorization is proarrow representability;
  - that typed totalization makes the same forward graph a conjoint without bijectivity, or by
    itself supplies a cartesian lift, bifibration, inverse execution, or physical rollback;
  - that a parent-recovery token proves cartesianness;
  - that a full realized-correspondence equipment has been constructed.
This reduct adds three of its own:
  - ASSOCIATIVITY (1.4a) IS NOT VERIFIED. It needs a four-object base chain (§4.4 control 3); the
    declared base [2] has no three strictly composable nonidentity arrows, so the hypothesis is
    declared, not measured. `lax_functor` therefore reports closure AND balance only, and says so
    in its own field name.
  - UNITS (1.4b) ARE NOT VERIFIED for the same reason: no identity base arrow is declared. On
    discrete endpoint fibers the unit equations at i and k are identity actions and hold trivially;
    at the mediator they are not expressible at this reduct.
  - FUNCTORIALITY OF THE MEDIATOR ACTIONS is not verified. The declared arrows are GENERATORS and
    the actions are validated only for well-typedness and totality on them. This is sound for
    every verdict here because all of them consume pi_0 alone (1.8), and unsound for any future
    read that consumes the mediator category itself.
  - TORSION IS NOT COMPUTED. The obstruction groups are reported by RANK. (2.3)/(2.4) prove them
    free for finite graphs, and that is cited, not measured: `obstruction_pair` returns integers
    naming the ranks of Z^0 / Z / Z^{q-1}, never a group presentation.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- the SEMANTIC rung: values in this drawer's codomain, never exceptions ----------------------

BIJECTIVE = "BIJECTIVE"
# (0.6)/(2.5): every label fiber nonempty and connected; both obstruction degrees vanish.
MISSING_FACTORIZATION = "MISSING_FACTORIZATION"
# some H~_{-1} != 0 and every H~_0 = 0: a direct comparison with no factorization (§4.1).
AMBIGUOUS_FACTORIZATION = "AMBIGUOUS_FACTORIZATION"
# some H~_0 != 0 and every H~_{-1} = 0: split factorization components (§4.2/§4.3).
MIXED_OBSTRUCTION = "MIXED_OBSTRUCTION"
# both degrees are nonzero somewhere. Named separately because the note's two degrees are
# INDEPENDENT (§2.1) and a consumer that saw only one would repair half the defect.
CLOSURE_FAILURE = "CLOSURE_FAILURE"
# PRE-LAX (§1.2's prior closure hazard, §4.4 control 1): a composable witness exists whose
# composite label is not declared. No comparison function (1.3), hence no laxator, exists at all —
# so the witness-fiber theorem has not begun and no obstruction pair is claimed.
BALANCE_FAILURE = "BALANCE_FAILURE"
# PRE-LAX (§4.4 control 2): (1.4) fails, so no function descends from the coend.
COMPOSITOR_VERDICTS: Tuple[str, ...] = (
    BIJECTIVE, MISSING_FACTORIZATION, AMBIGUOUS_FACTORIZATION, MIXED_OBSTRUCTION,
    CLOSURE_FAILURE, BALANCE_FAILURE)
PRELAX_VERDICTS: Tuple[str, ...] = (CLOSURE_FAILURE, BALANCE_FAILURE)

# the §7.86 by-name rosters: a lookup surface declares the subset it accepts as a CONSTANT, and
# refuses anything else at entry rather than raising KeyError three frames down.
MATRIX_NAMES: Tuple[str, ...] = ("m_u", "m_v", "m_w")
SHADOW_KINDS: Tuple[str, ...] = ("boolean", "cardinality")


# ---- the META-LEVEL rung: malformed presentations, declined -------------------------------------

class EmptyComparisonRefusal(EmptyPresentationRefusal):
    """Nothing was presented: an empty fiber, or a presentation with NO composable witness and NO
    direct comparison anywhere. The second is the one §7.80 is about — on it the boxed criterion
    (0.6) quantifies over an empty set of direct comparisons and every label fiber condition holds
    for the reason that there are no labels, so `BIJECTIVE` would be read off a diagram with
    nothing in it. An empty fiber is refused for the same reason one rung up: A_i empty makes every
    row-quantified representability verdict (Prop 5.1) vacuously true."""
    code = "NONTHIN_EMPTY_PRESENTATION"


class FiberRefusal(AtlasRefusal):
    """A declared fiber is malformed (a repeated object, or an unhashable one), or a matrix names a
    row/column object the declared fiber does not contain. A fiber is a finite SET presented in an
    order; a repeat would silently collapse the row/column census that Prop 5.1's two criteria are
    read off, and make the companion/conjoint verdicts wrong by an amount nothing reports."""
    code = "NONTHIN_FIBER"


class ProvenanceRefusal(AtlasRefusal):
    """A comparison label appears in two cells of one matrix, or is unhashable. The reduct's grip
    on "provenance-bound" (§1.1) is that a label DETERMINES its cell: a witness vertex is the
    triple (b, x, y) of (1.6), and if x did not recover its mediator b the vertex set would not be
    well defined, the label fibers (1.9) would not partition, and the whole obstruction calculus
    would be computed over the wrong graph."""
    code = "NONTHIN_PROVENANCE"


class MediatorArrowRefusal(AtlasRefusal):
    """The declared mediator generating graph is malformed: a repeated arrow name, an endpoint
    outside A_j, or an action that is missing or lands in the wrong cell. The actions ARE the
    generating coend relations (1.7); a partial action would silently drop an edge, and a dropped
    edge can only ever make a label fiber look MORE disconnected than it is — i.e. it manufactures
    a degree-zero obstruction that the declared data does not have."""
    code = "NONTHIN_MEDIATOR_ARROW"


class CompositionLawRefusal(AtlasRefusal):
    """The declared composition law is not typed: it names a pair that is not composable (the two
    labels do not meet at one mediator), or sends a composable pair to a label outside
    M_{vu}(a,c). PARTIALITY IS NOT REFUSED HERE — an undeclared composable pair is the note's §1.2
    closure hazard and comes back as the CLOSURE_FAILURE verdict, a value. Only a law that is
    wrong about its own types is malformed input."""
    code = "NONTHIN_COMPOSITION_LAW"


class EndpointRefusal(AtlasRefusal):
    """A read named an endpoint pair or a direct comparison label the declared presentation does
    not carry — `witness_graph` asked for a label fiber (1.9) of a label that is not in
    M_{vu}(a,c). The empty graph it would otherwise return is the note's degree -1 obstruction
    (2.10), and returning it for a typo would print `H~_{-1} = Z` as a mathematical finding."""
    code = "NONTHIN_ENDPOINT"


class SpanRefusal(AtlasRefusal):
    """A discrete-span read (§3.2) is malformed: a leg is not a total function on the apex, a leg
    lands outside its declared endpoint set, or an endpoint set is malformed. Thm 3.2's census
    reads the fibers of r and f, and a partial leg has no fiber decomposition at all."""
    code = "NONTHIN_SPAN"


class PartialFunctionRefusal(AtlasRefusal):
    """A §5 partial-function read is malformed: the declared domain is not a subset of X, the
    partial function lands outside Y, or a declared disposition object collides with an ordinary
    output. The last is the sharp one — §5.2 ADJOINS the refusal to the codomain (Y-hat = Y + {R}),
    and a disposition that is already an ordinary output makes (5.9)'s ordinary-output restriction
    unable to distinguish a refusal from a value, which is exactly the semantics §5.2's closing
    paragraph forbids ("a refusal singleton is not an empty comparison entry")."""
    code = "NONTHIN_PARTIAL_FUNCTION"


class NondeterministicTotalizationRefusal(AtlasRefusal):
    """A missing source was assigned a number of declared dispositions other than exactly one.
    §4.4's closing paragraph, verbatim: "a missing source assigned two refusal outcomes is not a
    deterministic totalization: its forward row has two elements and is not a companion. Typed
    totalization in Theorem 5.3 requires exactly one declared disposition per missing source." A
    zero-length roster is the same defect from below: the row stays empty and the graph stays
    non-total, so Thm 5.3's conclusion would be claimed for a function that was never totalized."""
    code = "NONTHIN_NONDETERMINISTIC_TOTALIZATION"


class RosterNameRefusal(AtlasRefusal):
    """A by-name lookup asked for a name outside the declared roster (§7.86): `matrix_by_name` off
    MATRIX_NAMES, or a shadow off SHADOW_KINDS. The required subset is a module constant and the
    refusal fires at entry, so a caller gets the roster back instead of a KeyError from inside a
    computation that had already started."""
    code = "NONTHIN_ROSTER_NAME"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime ----------------

class NonthinComparisonIntegrityError(AtlasIntegrityError):
    """A theorem invariant about THIS drawer's own output failed on well-formed input (§7.75): the
    three independent routes to the compositor verdict disagreed (the set-level criterion (0.6),
    the augmented-homology criterion (2.5), and the literal function mu built and tested); the
    (2.4) component count and the exact rank of the boundary map disagreed; Thm 2.2's exact
    sequence did not balance; balancing failed to partition the full witness graph into its label
    fibers; Thm 3.2 disagreed with the direct Prop 5.1 row/column test; Cor 5.2 disagreed with the
    same; or Thm 5.3's totalized graph was not a companion. Each of these is an identity, so a
    breach is the instrument reading wrong — not a property of the caller's presentation."""
    code = "NONTHIN_COMPARISON_INTEGRITY"


# ---- the finite Set-valued matrix (§1.1's M_u, made inspectable) --------------------------------

@dataclass(frozen=True)
class SetMatrix:
    """A finite Set-valued matrix M: A_src -/-> A_tgt (the note's (1.1) at discrete fibers).

      source, target   the declared row and column objects, in order (sets, no repeats)
      entries          EVERY (row, column) cell, as a tuple of provenance-distinct labels; an
                       absent comparison is the EMPTY tuple, present in the mapping

    Deliberately named SetMatrix, not Matrix: the whole point of the note is that this object is
    Set-valued and its Boolean and natural-number decategorifications (§2.4) are different, lossier
    objects that this module also computes and keeps typed apart. Build with `set_matrix(...)`; do
    not hand-construct, or the provenance discipline is unvalidated."""
    source: Tuple[Any, ...]
    target: Tuple[Any, ...]
    entries: Mapping[Tuple[Any, Any], Tuple[Any, ...]]

    def entry(self, row: Any, column: Any) -> Tuple[Any, ...]:
        if (row, column) not in self.entries:
            raise EndpointRefusal(
                "a matrix read named a cell outside the declared shape",
                cell=(row, column), n_rows=len(self.source), n_columns=len(self.target))
        return self.entries[(row, column)]

    def labels(self) -> Tuple[Any, ...]:
        """Every comparison label, in row-major cell order."""
        return tuple(label for row in self.source for column in self.target
                     for label in self.entries[(row, column)])

    def cardinality_matrix(self) -> Tuple[Tuple[int, ...], ...]:
        """The N-shadow (2.13)'s entrywise cardinalities."""
        return tuple(tuple(len(self.entries[(row, column)]) for column in self.target)
                     for row in self.source)

    def boolean_matrix(self) -> Tuple[Tuple[int, ...], ...]:
        """The Boolean support (2.12): 1 exactly where the comparison set is nonempty."""
        return tuple(tuple(1 if self.entries[(row, column)] else 0 for column in self.target)
                     for row in self.source)

    def row_totals(self) -> Tuple[int, ...]:
        return tuple(sum(len(self.entries[(row, column)]) for column in self.target)
                     for row in self.source)

    def column_totals(self) -> Tuple[int, ...]:
        return tuple(sum(len(self.entries[(row, column)]) for row in self.source)
                     for column in self.target)

    def is_thin(self) -> bool:
        """Truth-valued (§2.3): every entry empty or a singleton."""
        return all(len(labels) <= 1 for labels in self.entries.values())

    def is_companion(self) -> bool:
        """Prop 5.1(1): a companion g_* has exactly one singleton in every SOURCE ROW. On a
        Set-valued matrix a row TOTAL of one is the same condition — one cell, one element — and
        is what makes the representing function g recoverable."""
        return all(total == 1 for total in self.row_totals())

    def is_conjoint(self) -> bool:
        """Prop 5.1(2): a conjoint r^* has exactly one singleton down every TARGET COLUMN."""
        return all(total == 1 for total in self.column_totals())


def set_matrix(source: Iterable[Any], target: Iterable[Any],
               nonempty: Optional[Mapping[Tuple[Any, Any], Iterable[Any]]] = None) -> SetMatrix:
    """Build and VALIDATE a finite Set-valued matrix. `nonempty` gives only the inhabited cells;
    every other cell is filled with the empty tuple, so `entries` is total over the declared shape
    and no read has to distinguish "absent" from "empty".

    Refuses empty source or target (§7.80: `is_companion` and `is_conjoint` are quantified over
    rows and columns, and both come back True on a matrix with none), a malformed fiber, a cell
    naming an object outside the declared fibers, and a label repeated across cells."""
    rows = tuple(source)
    columns = tuple(target)
    _require_fiber(rows, "source")
    _require_fiber(columns, "target")
    provided = dict(nonempty) if nonempty is not None else {}
    row_set, column_set = set(rows), set(columns)
    for cell_key in provided:
        if not isinstance(cell_key, tuple) or len(cell_key) != 2:
            raise FiberRefusal("a matrix cell key is not a (row, column) pair", cell=cell_key)
        row, column = cell_key
        if row not in row_set or column not in column_set:
            raise FiberRefusal(
                "a matrix cell names an object outside the declared fibers",
                cell=cell_key, n_rows=len(rows), n_columns=len(columns))
    entries: Dict[Tuple[Any, Any], Tuple[Any, ...]] = {}
    seen: Dict[Any, Tuple[Any, Any]] = {}
    for row in rows:
        for column in columns:
            labels = tuple(provided.get((row, column), ()))
            for label in labels:
                try:
                    prior = seen.get(label)
                except TypeError as exc:
                    raise ProvenanceRefusal(
                        "a comparison label is unhashable; a label must be a provenance token that "
                        "determines its own cell", cell=(row, column)) from exc
                if prior is not None:
                    raise ProvenanceRefusal(
                        "a comparison label appears in two cells of one matrix; a provenance label "
                        "must determine its cell, or a witness triple cannot recover its mediator",
                        label=label, first_cell=prior, second_cell=(row, column))
                seen[label] = (row, column)
            if len(set(labels)) != len(labels):
                raise ProvenanceRefusal("a matrix cell repeats a comparison label",
                                        cell=(row, column))
            entries[(row, column)] = labels
    return SetMatrix(source=rows, target=columns, entries=entries)


def _label_cells(matrix: SetMatrix) -> Dict[Any, Tuple[Any, Any]]:
    """label -> its (row, column) cell. Well defined by the provenance guard."""
    return {label: cell_key for cell_key, labels in matrix.entries.items() for label in labels}


# ---- the mediator fiber and the declared presentation (§1.1-§1.2) -------------------------------

@dataclass(frozen=True)
class MediatorFiber:
    """A_j, presented by a finite GENERATING graph together with the two profunctor actions the
    coend relations (1.7) are built from.

      objects   the mediator objects b
      arrows    (name, source, target) generating arrows alpha: b -> b'
      act_u     (arrow name, x) -> M_u(a, alpha)x        for x in M_u(a, b)
      act_v     (arrow name, y') -> M_v(alpha, c)y'      for y' in M_v(b', c)

    A DISCRETE mediator is the empty arrow tuple, and then the witness graphs have no edges and
    pi_0 is the vertex set — the §3 route plant's case, and the case in which (2.13)'s cardinality
    shadow is exact."""
    objects: Tuple[Any, ...]
    arrows: Tuple[Tuple[Any, Any, Any], ...]
    act_u: Mapping[Tuple[Any, Any], Any]
    act_v: Mapping[Tuple[Any, Any], Any]


@dataclass(frozen=True)
class ComparisonPresentation:
    """The validated §1.1 data on the base [2] = (i --u--> j --v--> k), w = vu. Build with
    `presentation(...)`; do not hand-construct.

    This is deliberately the GENERAL surface: §4.4's closure and balance failures are both
    EXPRESSIBLE here, which is what lets a gate feed them in. A builder that could not express its
    own adversary could not be trusted to detect it."""
    fiber_i: Tuple[Any, ...]
    mediator: MediatorFiber
    fiber_k: Tuple[Any, ...]
    m_u: SetMatrix
    m_v: SetMatrix
    m_w: SetMatrix
    law: Mapping[Tuple[Any, Any], Any]

    @property
    def fiber_j(self) -> Tuple[Any, ...]:
        return self.mediator.objects

    def endpoints(self) -> Tuple[Tuple[Any, Any], ...]:
        """Every (a, c) the compositor is quantified over."""
        return tuple((a, c) for a in self.fiber_i for c in self.fiber_k)


def presentation(fiber_i: Iterable[Any], fiber_j: Iterable[Any], fiber_k: Iterable[Any],
                 m_u: Mapping[Tuple[Any, Any], Iterable[Any]],
                 m_v: Mapping[Tuple[Any, Any], Iterable[Any]],
                 m_w: Mapping[Tuple[Any, Any], Iterable[Any]],
                 law: Mapping[Tuple[Any, Any], Any],
                 *, arrows: Iterable[Tuple[Any, Any, Any]] = (),
                 act_u: Optional[Mapping[Tuple[Any, Any], Any]] = None,
                 act_v: Optional[Mapping[Tuple[Any, Any], Any]] = None
                 ) -> ComparisonPresentation:
    """Build and VALIDATE a nonthin comparison presentation at the declared reduct.

    `m_u`, `m_v`, `m_w` give the inhabited cells of M_u: A_i -/-> A_j, M_v: A_j -/-> A_k and
    M_{vu}: A_i -/-> A_k. `law` is the exact comparison composition (1.3) on composable label
    pairs, and MAY BE PARTIAL — an undeclared composable pair is §1.2's closure hazard and comes
    back as a verdict, not a refusal. `arrows`/`act_u`/`act_v` declare the mediator's generating
    coend relations (1.7); omitting them declares a discrete mediator."""
    matrix_u = set_matrix(fiber_i, fiber_j, m_u)
    matrix_v = set_matrix(fiber_j, fiber_k, m_v)
    matrix_w = set_matrix(fiber_i, fiber_k, m_w)
    mediator = _validated_mediator(matrix_u, matrix_v, tuple(arrows),
                                   dict(act_u or {}), dict(act_v or {}))
    validated_law = _validated_law(matrix_u, matrix_v, matrix_w, dict(law))
    pres = ComparisonPresentation(
        fiber_i=matrix_u.source, mediator=mediator, fiber_k=matrix_v.target,
        m_u=matrix_u, m_v=matrix_v, m_w=matrix_w, law=validated_law)
    _require_inhabited(pres)
    return pres


def _validated_mediator(matrix_u: SetMatrix, matrix_v: SetMatrix,
                        arrows: Tuple[Tuple[Any, Any, Any], ...],
                        act_u: Dict[Tuple[Any, Any], Any],
                        act_v: Dict[Tuple[Any, Any], Any]) -> MediatorFiber:
    """Every §1.2 hypothesis on the generating graph, checked explicitly. Ordered so each check
    runs on data the earlier ones have made well-formed: shape before totality, so a missing action
    is refused as a missing action and not raised as a KeyError."""
    objects = matrix_u.target
    object_set = set(objects)
    names: set = set()
    for arrow in arrows:
        if not isinstance(arrow, tuple) or len(arrow) != 3:
            raise MediatorArrowRefusal(
                "a declared mediator arrow is not a (name, source, target) triple", arrow=arrow)
        name, src, dst = arrow
        if name in names:
            raise MediatorArrowRefusal("a mediator arrow name is declared twice", arrow_name=name)
        names.add(name)
        if src not in object_set or dst not in object_set:
            raise MediatorArrowRefusal(
                "a declared mediator arrow names an object outside A_j",
                arrow_name=name, endpoints=(src, dst), n_objects=len(objects))
    cells_u = _label_cells(matrix_u)
    cells_v = _label_cells(matrix_v)
    for name, src, dst in arrows:
        for a in matrix_u.source:
            for x in matrix_u.entry(a, src):
                if (name, x) not in act_u:
                    raise MediatorArrowRefusal(
                        "the M_u action of a declared mediator arrow is missing; a partial action "
                        "drops a generating coend relation, and a dropped edge can only make a "
                        "label fiber look more disconnected than the declared data is",
                        arrow_name=name, element=x, cell=(a, src))
                image = act_u[(name, x)]
                if cells_u.get(image) != (a, dst):
                    raise MediatorArrowRefusal(
                        "the M_u action of a declared mediator arrow lands in the wrong cell; "
                        "M_u(a, alpha) must map M_u(a, b) into M_u(a, b')",
                        arrow_name=name, element=x, image=image,
                        expected_cell=(a, dst), actual_cell=cells_u.get(image))
        for c in matrix_v.target:
            for y in matrix_v.entry(dst, c):
                if (name, y) not in act_v:
                    raise MediatorArrowRefusal(
                        "the M_v action of a declared mediator arrow is missing",
                        arrow_name=name, element=y, cell=(dst, c))
                image = act_v[(name, y)]
                if cells_v.get(image) != (src, c):
                    raise MediatorArrowRefusal(
                        "the M_v action of a declared mediator arrow lands in the wrong cell; "
                        "M_v(alpha, c) must map M_v(b', c) into M_v(b, c)",
                        arrow_name=name, element=y, image=image,
                        expected_cell=(src, c), actual_cell=cells_v.get(image))
    return MediatorFiber(objects=objects, arrows=arrows,
                         act_u=dict(act_u), act_v=dict(act_v))


def _validated_law(matrix_u: SetMatrix, matrix_v: SetMatrix, matrix_w: SetMatrix,
                   law: Dict[Tuple[Any, Any], Any]) -> Dict[Tuple[Any, Any], Any]:
    """The comparison composition (1.3), checked for TYPE only. Partiality is a verdict, never a
    refusal — see CLOSURE_FAILURE."""
    cells_u = _label_cells(matrix_u)
    cells_v = _label_cells(matrix_v)
    for key, value in law.items():
        if not isinstance(key, tuple) or len(key) != 2:
            raise CompositionLawRefusal(
                "a composition-law key is not an (x, y) label pair", key=key)
        x, y = key
        cell_x = cells_u.get(x)
        cell_y = cells_v.get(y)
        if cell_x is None or cell_y is None:
            raise CompositionLawRefusal(
                "the composition law names a label that is not declared in M_u / M_v",
                left=x, right=y, left_cell=cell_x, right_cell=cell_y)
        if cell_x[1] != cell_y[0]:
            raise CompositionLawRefusal(
                "the composition law composes a pair that does not meet at one mediator; (1.3) is "
                "defined only on M_u(a,b) x M_v(b,c) for a single b",
                left=x, right=y, left_cell=cell_x, right_cell=cell_y)
        target_cell = (cell_x[0], cell_y[1])
        if value not in matrix_w.entry(*target_cell):
            raise CompositionLawRefusal(
                "the composition law sends a composable pair to a label outside M_{vu}(a,c)",
                left=x, right=y, value=value, target_cell=target_cell)
    return dict(law)


# ---- the guards (parameterized functions, poisonable by a gate; §7.82) --------------------------

def _require_fiber(objects: Tuple[Any, ...], role: str) -> None:
    """A declared fiber is a finite inhabited set presented in an order (§7.80's inhabitation at
    the row/column grain: every representability verdict below is quantified over rows or columns,
    and on an empty fiber each comes back positive for want of a counterexample)."""
    if not objects:
        raise EmptyComparisonRefusal(
            "a declared fiber is empty; every row/column-quantified verdict this drawer computes "
            "(companion, conjoint, right representable) would be vacuously positive on it",
            role=role, size=0)
    try:
        distinct = set(objects)
    except TypeError as exc:
        raise FiberRefusal("a declared fiber holds an unhashable object", role=role) from exc
    if len(distinct) != len(objects):
        raise FiberRefusal("a declared fiber repeats an object; a fiber is a finite SET presented "
                           "in an order, and a repeat collapses the row/column census",
                           role=role, size=len(objects))


def _require_inhabited(pres: ComparisonPresentation) -> None:
    """§7.80 at the presentation grain. The boxed criterion (0.6) is quantified over the direct
    comparisons p, and the coend is quantified over composable witnesses. When BOTH are empty
    everywhere, `BIJECTIVE` is the empty-domain positive verdict on a diagram with no comparisons
    in it at all, and no field of the report distinguishes it from a real one."""
    composable = sum(1 for _ in _composable_pairs(pres))
    direct = len(pres.m_w.labels())
    if composable == 0 and direct == 0:
        raise EmptyComparisonRefusal(
            "the presentation carries no composable witness and no direct comparison; the boxed "
            "criterion (0.6) quantifies over an empty set of direct comparisons, so BIJECTIVE "
            "would be read off a diagram with no comparisons in it",
            n_composable=0, n_direct=0,
            n_left=len(pres.m_u.labels()), n_right=len(pres.m_v.labels()))


def _require_component_rank(n_vertices: int, n_components: int, boundary_rank: int) -> None:
    """(2.4) computed TWICE and tied: for a nonempty finite graph the rank of the augmented
    boundary map is |V| - q, so H~_0 has rank q - 1 whether it is read off a traversal or off an
    exact elimination. The two routes share no code; a disagreement is this drawer's homology
    reading wrong."""
    require(n_vertices == 0 or boundary_rank == n_vertices - n_components,
            NonthinComparisonIntegrityError,
            "the exact rank of the witness boundary map is |V| - q (note (2.4)'s content: H~_0 has "
            "rank q - 1 by either route)",
            "a graph traversal and an exact rank computation disagree on the component count",
            n_vertices=n_vertices, n_components=n_components, boundary_rank=boundary_rank)


def _require_criterion_agreement(set_level: bool, homological: bool,
                                 functional: Optional[bool]) -> None:
    """THE THREE-ROUTE TIE, as an invariant of this drawer's own output. Route 1 is the boxed
    set-level criterion (0.6) read off the label fibers; route 2 is Cor 2.1's (2.5) read off the
    augmented obstruction pair; route 3 builds the literal map mu on pi_0 of the full witness graph
    and tests it for injectivity and surjectivity as a function. The note proves all three name one
    condition; a disagreement is the instrument, not the caller."""
    routes = [set_level, homological] + ([] if functional is None else [functional])
    require(len(set(routes)) == 1, NonthinComparisonIntegrityError,
            "the set-level criterion (0.6), the augmented-homology criterion (2.5), and the "
            "literal compositor mu agree on bijectivity (Thm 1.2 with Cor 2.1)",
            "two independent routes to the compositor verdict disagreed",
            set_level=set_level, homological=homological, functional=functional)


def _require_exact_sequence(image_rank: int, source_rank: int, target_rank: int,
                            h0_total: int, hminus1_total: int) -> None:
    """Thm 2.2 (2.7)'s exactness, as its two sharp rank identities on free abelian groups:

        source_rank - image_rank == sum of H~_0 ranks        (the kernel of Z[mu])
        target_rank - image_rank == sum of H~_{-1} ranks     (the cokernel of Z[mu])

    where image_rank counts the direct labels with at least one witness, source_rank counts the
    factorization components (2.6), and target_rank counts the direct labels. Their difference is
    the alternating-sum residual of (2.7), and it is zero exactly when the four-term sequence is
    exact — the fan-identity pattern at this drawer's grain."""
    require(source_rank - image_rank == h0_total and target_rank - image_rank == hminus1_total,
            NonthinComparisonIntegrityError,
            "the augmented witness exact sequence (2.7) balances: |X| - |im| = sum H~_0 and "
            "|M_vu| - |im| = sum H~_{-1} (Thm 2.2)",
            "the obstruction ledger and the linearized compositor disagree",
            image_rank=image_rank, source_rank=source_rank, target_rank=target_rank,
            h0_total=h0_total, hminus1_total=hminus1_total)


def _require_label_partition(crossing: Tuple[Tuple[Any, Any], ...]) -> None:
    """Balancing "partitions that graph as the disjoint union of the label fibers" (Thm 1.2's
    proof). Executably: no generating edge may join two vertices carrying different composite
    labels. This is the hypothesis the whole label-fiber decomposition rests on, so it is checked
    rather than assumed — and it is checked only AFTER the balance verdict is green, because a
    balance failure is the caller's declared data and a crossing edge under a green balance is
    this drawer's own bookkeeping."""
    require(not crossing, NonthinComparisonIntegrityError,
            "balancing partitions the full witness graph into its label fibers (Thm 1.2's proof; "
            "the (1.9) induced subgraphs are a disjoint union)",
            "a generating edge joins two witnesses with different composite labels while the "
            "balance verdict is green",
            n_crossing=len(crossing), crossing=crossing[:4])


def _require_span_census_agreement(criterion: Tuple[bool, bool],
                                   direct: Tuple[bool, bool]) -> None:
    """Thm 3.2 against Prop 5.1, on this drawer's own output. The criterion route decides
    companion/conjoint representability from the BIJECTIVITY OF THE LEGS r and f; the direct route
    reads the row and column totals of the computed (3.11) matrix. The theorem says they are the
    same two bits; a disagreement is the instrument."""
    require(criterion == direct, NonthinComparisonIntegrityError,
            "the discrete-span representability criterion (Thm 3.2: companion <=> r bijective, "
            "right representable <=> f bijective) agrees with the direct row/column test "
            "(Prop 5.1) on the computed (3.11) matrix",
            "the leg-bijectivity criterion and the matrix census disagree",
            criterion=criterion, direct=direct)


def _require_partial_census_agreement(criterion: Tuple[bool, bool],
                                      direct: Tuple[bool, bool]) -> None:
    """Cor 5.2 against Prop 5.1. The criterion route decides from TOTALITY (D = X) and from
    bijectivity of the restricted g_D; the direct route reads the computed graph's rows and
    columns."""
    require(criterion == direct, NonthinComparisonIntegrityError,
            "the partial-graph census (Cor 5.2: companion <=> D = X, right representable <=> g_D "
            "bijective) agrees with the direct row/column test (Prop 5.1)",
            "the totality/bijectivity criterion and the matrix census disagree",
            criterion=criterion, direct=direct)


def _require_factorization(agrees: bool, transpose_agrees: bool) -> None:
    """(5.10) and (5.12), on this drawer's own output. Both are THEOREMS about objects this drawer
    constructs from one declared partial function, so on well-formed input they cannot come out
    False — which is exactly why they belong on the integrity rung and not in the codomain. A
    boolean field that no valid input can falsify is not a semantic disposition; it is an identity
    wearing a verdict's clothes, and stating it here is what makes the constancy principled."""
    require(agrees and transpose_agrees, NonthinComparisonIntegrityError,
            "the domain-span factorization (5.10) Gamma_g = (g_D)_* (x) i^* and its transpose "
            "(5.12) Gamma_g^T = i_* (x) (g_D)^* reproduce the direct graphs",
            "a constructed factorization disagrees with the direct graph it factors",
            agrees=agrees, transpose_agrees=transpose_agrees)


def _require_totalized_companion(is_companion: bool, n_sources: int, n_missing: int) -> None:
    """Thm 5.3, on this drawer's own output: "totalizing any finite partial function by a declared
    typed disposition for every missing source makes its graph companion-representable". Every
    source has exactly one declared output after totalization, so Prop 5.1(1) applies. This drawer
    CONSTRUCTS the totalization, so the conclusion is an identity of its own output."""
    require(is_companion, NonthinComparisonIntegrityError,
            "a typed totalization is a companion completion (Thm 5.3): every source has exactly "
            "one declared output, so Prop 5.1(1) applies",
            "the totalized forward graph is not a companion",
            n_sources=n_sources, n_missing=n_missing)


# ---- exact linear algebra (the second, independent route to the component count) ----------------

def _exact_rank(rows: Tuple[Tuple[Fraction, ...], ...]) -> int:
    """The rank of an exact rational matrix by Gaussian elimination over Fraction. Used on the
    augmented chain complex's boundary map only, where the matrix is a graph incidence matrix with
    entries in {-1, 0, +1} and the sizes are the witness-graph sizes. Exact throughout: Fraction,
    never float."""
    work = [list(row) for row in rows]
    n_columns = len(work[0]) if work else 0
    rank = 0
    for column in range(n_columns):
        pivot = None
        for index in range(rank, len(work)):
            if work[index][column] != 0:
                pivot = index
                break
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        lead = work[rank][column]
        work[rank] = [value / lead for value in work[rank]]
        for index in range(len(work)):
            if index != rank and work[index][column] != 0:
                factor = work[index][column]
                work[index] = [value - factor * pivot_value
                               for value, pivot_value in zip(work[index], work[rank])]
        rank += 1
    return rank


def _components(n_vertices: int, edges: Tuple[Tuple[int, int], ...]) -> Tuple[FrozenSet[int], ...]:
    """Connected components by union-find on vertex indices — route 1 to pi_0."""
    parent = list(range(n_vertices))

    def find(index: int) -> int:
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    for left, right in edges:
        root_l, root_r = find(left), find(right)
        if root_l != root_r:
            parent[root_l] = root_r
    grouped: Dict[int, List[int]] = {}
    for index in range(n_vertices):
        grouped.setdefault(find(index), []).append(index)
    return tuple(frozenset(members) for members in
                 sorted(grouped.values(), key=lambda members: min(members)))


# ---- the witness graph (§1.2) and its augmented homology (§2.1) ---------------------------------

@dataclass(frozen=True)
class WitnessGraph:
    """W_{v,u}(a,c) (1.6) or its label fiber W_{v,u}(a,c;p) (1.9), with the exact augmented
    obstruction pair (0.7).

    Every homology field is an exact integer RANK of a free abelian group; (2.3) and (2.4) prove
    the groups free for a finite graph and this drawer cites that rather than computing torsion
    (see the module NONCLAIMS). `h1_rank` is measured but carries no verdict: §2.3's connected
    cycle "may have nonzero H_1, but its augmented degrees -1 and zero vanish", and reporting it
    is how a consumer can see that the criterion is about connectivity, not acyclicity."""
    endpoints: Tuple[Any, Any]
    label: Optional[Any]                              # None for the full graph (1.6)
    vertices: Tuple[Tuple[Any, Any, Any], ...]        # (b, x, y) triples, canonical order
    edges: Tuple[Tuple[int, int], ...]                # index pairs into `vertices`
    components: Tuple[FrozenSet[int], ...]
    n_components: int
    boundary_rank: int                                # rank d_1, by exact elimination
    h_minus_1_rank: int                               # (2.3): 1 iff the graph is empty
    h_0_rank: int                                     # (2.4): q - 1
    h1_rank: int                                      # |E| - rank d_1; measured, never a verdict

    def nonempty_and_connected(self) -> bool:
        """The boxed condition of (0.6), as a bit."""
        return bool(self.vertices) and self.n_components == 1

    def obstruction_pair(self) -> Tuple[int, int]:
        """(0.7)'s pair (H~_{-1}, H~_0) as exact integer ranks. Both vanish exactly when the graph
        is nonempty and connected (§2.1's closing line)."""
        return (self.h_minus_1_rank, self.h_0_rank)


def _build_graph(endpoints: Tuple[Any, Any], label: Optional[Any],
                 vertices: Tuple[Tuple[Any, Any, Any], ...],
                 edges: Tuple[Tuple[int, int], ...]) -> WitnessGraph:
    """Assemble a witness graph and compute its augmented homology by TWO routes, tied by the
    integrity guard. Route 1: pi_0 by union-find. Route 2: the exact rank of the boundary map
    d_1: C_1 -> C_0 by Fraction elimination on the incidence matrix. For a nonempty graph
    rank d_1 = |V| - q, so H~_0 = ker(epsilon)/im(d_1) has rank (|V| - 1) - (|V| - q) = q - 1."""
    components = _components(len(vertices), edges)
    n_components = len(components)
    if edges:
        incidence = tuple(
            tuple(Fraction(1) if index == right else Fraction(-1) if index == left else Fraction(0)
                  for index in range(len(vertices)))
            for left, right in edges)
        boundary_rank = _exact_rank(incidence)
    else:
        boundary_rank = 0
    _require_component_rank(len(vertices), n_components, boundary_rank)
    h_minus_1 = 1 if not vertices else 0
    h_0 = 0 if not vertices else n_components - 1
    return WitnessGraph(
        endpoints=endpoints, label=label, vertices=vertices, edges=edges,
        components=components, n_components=n_components, boundary_rank=boundary_rank,
        h_minus_1_rank=h_minus_1, h_0_rank=h_0, h1_rank=len(edges) - boundary_rank)


def _vertices_at(pres: ComparisonPresentation, a: Any, c: Any
                 ) -> Tuple[Tuple[Any, Any, Any], ...]:
    """The (1.6) vertex triples (b, x, y) over one endpoint pair, in declared order."""
    return tuple((b, x, y)
                 for b in pres.fiber_j
                 for x in pres.m_u.entry(a, b)
                 for y in pres.m_v.entry(b, c))


def _edges_at(pres: ComparisonPresentation, a: Any, c: Any,
              index_of: Dict[Tuple[Any, Any, Any], int]) -> Tuple[Tuple[int, int], ...]:
    """The (1.7) generating coend relations over one endpoint pair. For alpha: b -> b',
    x in M_u(a,b) and y' in M_v(b',c), the edge joins (b', M_u(a,alpha)x, y') and
    (b, x, M_v(alpha,c)y'). The mediator actions were validated total and well-typed at
    construction, so both endpoints are vertices by type."""
    edges: List[Tuple[int, int]] = []
    for name, src, dst in pres.mediator.arrows:
        for x in pres.m_u.entry(a, src):
            for y_prime in pres.m_v.entry(dst, c):
                left = index_of[(dst, pres.mediator.act_u[(name, x)], y_prime)]
                right = index_of[(src, x, pres.mediator.act_v[(name, y_prime)])]
                if left != right:
                    edges.append((left, right) if left < right else (right, left))
    return tuple(sorted(set(edges)))


def full_witness_graph(pres: ComparisonPresentation, a: Any, c: Any) -> WitnessGraph:
    """W_{v,u}(a,c) (1.6)-(1.7). Its pi_0 IS the coend (1.8), which is why the compositor's source
    is computed from it and never from the raw product (2.13).

    NOT a verdict surface. §3.1's route plant has a DISCONNECTED full graph and a bijective
    compositor: "its two components are the two intended direct comparisons". The note's §10
    nonclaim says so directly. Decide on the label fibers."""
    _require_endpoint(pres, a, c)
    vertices = _vertices_at(pres, a, c)
    index_of = {vertex: index for index, vertex in enumerate(vertices)}
    return _build_graph((a, c), None, vertices, _edges_at(pres, a, c, index_of))


def witness_graph(pres: ComparisonPresentation, a: Any, c: Any, label: Any) -> WitnessGraph:
    """W_{v,u}(a,c;p) (1.9): the INDUCED subgraph on the witnesses whose composite is `label`.
    This is the object Theorem 1.2 quantifies over."""
    _require_endpoint(pres, a, c)
    if label not in pres.m_w.entry(a, c):
        raise EndpointRefusal(
            "the requested label fiber names a direct comparison the presentation does not carry "
            "at these endpoints; the empty graph this would return is the degree -1 obstruction "
            "(2.10), and returning it for a typo would print H~_{-1} = Z as a finding",
            endpoints=(a, c), label=label, declared=pres.m_w.entry(a, c))
    return _label_graph(pres, a, c, label)


def _label_graph(pres: ComparisonPresentation, a: Any, c: Any, label: Any) -> WitnessGraph:
    full_vertices = _vertices_at(pres, a, c)
    full_index = {vertex: index for index, vertex in enumerate(full_vertices)}
    full_edges = _edges_at(pres, a, c, full_index)
    keep = tuple(vertex for vertex in full_vertices
                 if pres.law.get((vertex[1], vertex[2])) == label)
    local = {vertex: index for index, vertex in enumerate(keep)}
    edges: List[Tuple[int, int]] = []
    for left, right in full_edges:
        left_vertex, right_vertex = full_vertices[left], full_vertices[right]
        if left_vertex in local and right_vertex in local:
            pair = (local[left_vertex], local[right_vertex])
            edges.append(pair if pair[0] < pair[1] else (pair[1], pair[0]))
    return _build_graph((a, c), label, keep, tuple(sorted(set(edges))))


def _require_endpoint(pres: ComparisonPresentation, a: Any, c: Any) -> None:
    if a not in pres.fiber_i or c not in pres.fiber_k:
        raise EndpointRefusal(
            "a witness read named an endpoint outside the declared fibers",
            endpoints=(a, c), n_source=len(pres.fiber_i), n_target=len(pres.fiber_k))


# ---- the compositor (§0.4, Thm 1.2, Cor 2.1, Thm 2.2) ------------------------------------------

def _composable_pairs(pres: ComparisonPresentation
                      ) -> Iterable[Tuple[Any, Any, Any, Any, Any]]:
    """Every (a, b, c, x, y) with x in M_u(a,b) and y in M_v(b,c) — the raw witnesses of (0.3)."""
    for a in pres.fiber_i:
        for b in pres.fiber_j:
            for x in pres.m_u.entry(a, b):
                for c in pres.fiber_k:
                    for y in pres.m_v.entry(b, c):
                        yield (a, b, c, x, y)


@dataclass(frozen=True)
class ClosureDefect:
    """One composable witness with no declared composite (§1.2's prior closure hazard). The
    `direct_codomain_size` field is the sharp one: when it is ZERO the failure is §4.4 control 1
    exactly as the note states it — "the coend contains one composable witness, but there is no
    function 1 -> empty" — and NO declared law could repair it. When it is positive, a
    non-canonical law could send this pair somewhere; the note's hypotheses would then have to be
    re-checked, and this drawer neither performs nor endorses that repair."""
    endpoints: Tuple[Any, Any]
    mediator: Any
    left: Any
    right: Any
    direct_codomain_size: int


@dataclass(frozen=True)
class BalanceDefect:
    """One failure of (1.4) on a generating relation (§4.4 control 2). The two sides are the two
    composites the coend must identify; when they differ, "no function descends from the coend"."""
    arrow: Any
    endpoints: Tuple[Any, Any]
    left: Any                       # x in M_u(a, b)
    right: Any                      # y' in M_v(b', c)
    label_via_u: Optional[Any]      # cmp(M_u(a,alpha)x, y')
    label_via_v: Optional[Any]      # cmp(x, M_v(alpha,c)y')


@dataclass(frozen=True)
class EndpointRow:
    """The compositor's complete reading at one endpoint pair (a, c)."""
    endpoints: Tuple[Any, Any]
    direct_labels: Tuple[Any, ...]                 # M_{vu}(a,c)
    full_graph: WitnessGraph                       # (1.6); its pi_0 is the coend (1.8)
    label_graphs: Tuple[WitnessGraph, ...]         # (1.9), one per direct label
    coend_size: int                                # |pi_0 W(a,c)| = |(M_v (x) M_u)(a,c)|
    component_size: int                            # |X_{v,u}(a,c)| of (2.6)
    image_rank: int                                # direct labels with at least one witness
    h_minus_1_total: int
    h_0_total: int
    bijective: bool                                # (0.6) at these endpoints


@dataclass(frozen=True)
class NonthinCompositorReport:
    """The complete reading of mu_{v,u} on a declared presentation (0.4).

    `verdict` is the SEMANTIC disposition; `lax_functor_hypotheses` records that closure and
    balance are green, and is named for what it measures — associativity (1.4a) and the unit
    equations (1.4b) are NOT expressible on the declared base [2] and are not claimed (see the
    module NONCLAIMS). `pseudofunctor` is Cor 1.3 AT THIS COMPOSABLE PAIR only; the corollary
    quantifies over every composable base pair and every endpoint pair, and a one-pair reduct
    cannot discharge that."""
    verdict: str
    rows: Tuple[EndpointRow, ...]
    closure_defects: Tuple[ClosureDefect, ...]
    balance_defects: Tuple[BalanceDefect, ...]
    obstruction_minus_1: int                       # sum of H~_{-1} ranks over every label fiber
    obstruction_0: int                             # sum of H~_0 ranks
    coend_size: int                                # |coend| summed over endpoints
    direct_size: int                               # |M_{vu}| summed over endpoints
    component_size: int                            # |X| of (2.6) summed over endpoints
    image_rank: int
    exact_sequence_residual: int                   # (2.7)'s alternating-sum residual; 0 = exact
    lax_functor_hypotheses: bool                   # closure AND balance green (NOT associativity)
    pseudofunctor: bool                            # Cor 1.3 at this composable pair


def nonthin_compositor(pres: ComparisonPresentation) -> NonthinCompositorReport:
    """mu_{v,u}: (M_v (x) M_u) -> M_{vu} (0.4), decided by Theorem 1.2's boxed criterion (0.6).

    THE ORDER OF THE READ IS THE NOTE'S OWN STRATIFICATION (§4.4: "The witness-fiber theorem
    begins only after the comparison maps satisfy closure, balance, units, and associativity").
    Closure is checked first, then balance; a failure of either returns a PRE-LAX verdict and NO
    obstruction pair is claimed, because there is no laxator whose invertibility could be at issue.
    Only on green hypotheses are the label fibers built and the (0.7) pair computed.

    Three independent routes decide bijectivity and are tied on the integrity rung: the set-level
    criterion on the label fibers, the augmented-homology criterion (2.5), and the literal function
    mu: pi_0 W(a,c) -> M_{vu}(a,c) built and tested. Theorem 2.2's exact sequence is then checked
    as its two rank identities."""
    closure = _closure_defects(pres)
    balance = _balance_defects(pres)
    rows = tuple(_endpoint_row(pres, a, c) for a, c in pres.endpoints())

    h_minus_1 = sum(row.h_minus_1_total for row in rows)
    h_0 = sum(row.h_0_total for row in rows)
    coend_size = sum(row.coend_size for row in rows)
    direct_size = sum(len(row.direct_labels) for row in rows)
    component_size = sum(row.component_size for row in rows)
    image_rank = sum(row.image_rank for row in rows)

    if closure:
        verdict = CLOSURE_FAILURE
    elif balance:
        verdict = BALANCE_FAILURE
    else:
        _require_label_partition(_crossing_edges(pres))
        _require_exact_sequence(image_rank, component_size, direct_size, h_0, h_minus_1)
        set_level = all(row.bijective for row in rows)
        homological = (h_minus_1 == 0 and h_0 == 0)
        _require_criterion_agreement(set_level, homological, _functional_route(pres, rows))
        verdict = _select_verdict(h_minus_1, h_0)
    residual = (component_size - direct_size) - (h_0 - h_minus_1)
    return NonthinCompositorReport(
        verdict=verdict, rows=rows, closure_defects=closure, balance_defects=balance,
        obstruction_minus_1=h_minus_1, obstruction_0=h_0, coend_size=coend_size,
        direct_size=direct_size, component_size=component_size, image_rank=image_rank,
        exact_sequence_residual=residual,
        lax_functor_hypotheses=not closure and not balance,
        pseudofunctor=verdict == BIJECTIVE)


def _select_verdict(h_minus_1: int, h_0: int) -> str:
    """The §7.83 cardinality-consuming route selection, isolated so it is exercisable directly.
    The two degrees are INDEPENDENT (§2.1), so all four combinations are named: collapsing the
    mixed case into either single-degree verdict would let a consumer repair half the defect and
    read the other half as absent."""
    if h_minus_1 and h_0:
        return MIXED_OBSTRUCTION
    if h_minus_1:
        return MISSING_FACTORIZATION
    if h_0:
        return AMBIGUOUS_FACTORIZATION
    return BIJECTIVE


def _closure_defects(pres: ComparisonPresentation) -> Tuple[ClosureDefect, ...]:
    return tuple(
        ClosureDefect(endpoints=(a, c), mediator=b, left=x, right=y,
                      direct_codomain_size=len(pres.m_w.entry(a, c)))
        for a, b, c, x, y in _composable_pairs(pres)
        if (x, y) not in pres.law)


def _balance_defects(pres: ComparisonPresentation) -> Tuple[BalanceDefect, ...]:
    """(1.4) on every generating relation. A pair whose two sides are BOTH undeclared is a closure
    defect, not a balance defect — it is already reported one rung up, and reporting it twice would
    make a single missing declaration look like two independent failures."""
    defects: List[BalanceDefect] = []
    for name, src, dst in pres.mediator.arrows:
        for a in pres.fiber_i:
            for c in pres.fiber_k:
                for x in pres.m_u.entry(a, src):
                    for y_prime in pres.m_v.entry(dst, c):
                        via_u = pres.law.get((pres.mediator.act_u[(name, x)], y_prime))
                        via_v = pres.law.get((x, pres.mediator.act_v[(name, y_prime)]))
                        if via_u is None and via_v is None:
                            continue
                        if via_u != via_v:
                            defects.append(BalanceDefect(
                                arrow=name, endpoints=(a, c), left=x, right=y_prime,
                                label_via_u=via_u, label_via_v=via_v))
    return tuple(defects)


def _crossing_edges(pres: ComparisonPresentation) -> Tuple[Tuple[Any, Any], ...]:
    """Generating edges joining witnesses with different composite labels. Empty by balancing;
    checked because Thm 1.2's proof rests on it."""
    crossing: List[Tuple[Any, Any]] = []
    for a, c in pres.endpoints():
        vertices = _vertices_at(pres, a, c)
        index_of = {vertex: index for index, vertex in enumerate(vertices)}
        for left, right in _edges_at(pres, a, c, index_of):
            left_label = pres.law.get((vertices[left][1], vertices[left][2]))
            right_label = pres.law.get((vertices[right][1], vertices[right][2]))
            if left_label != right_label:
                crossing.append((vertices[left], vertices[right]))
    return tuple(crossing)


def _endpoint_row(pres: ComparisonPresentation, a: Any, c: Any) -> EndpointRow:
    full = full_witness_graph(pres, a, c)
    labels = pres.m_w.entry(a, c)
    graphs = tuple(_label_graph(pres, a, c, label) for label in labels)
    return EndpointRow(
        endpoints=(a, c), direct_labels=labels, full_graph=full, label_graphs=graphs,
        coend_size=full.n_components,
        component_size=sum(graph.n_components for graph in graphs),
        image_rank=sum(1 for graph in graphs if graph.vertices),
        h_minus_1_total=sum(graph.h_minus_1_rank for graph in graphs),
        h_0_total=sum(graph.h_0_rank for graph in graphs),
        bijective=all(graph.nonempty_and_connected() for graph in graphs))


def _functional_route(pres: ComparisonPresentation,
                      rows: Tuple[EndpointRow, ...]) -> Optional[bool]:
    """ROUTE 3: build mu as a literal function on pi_0 of the full witness graph and test it. Each
    component of W(a,c) carries one composite label (balancing); mu sends it there. Bijectivity is
    then the ordinary function test — injective and surjective — computed without reference to
    either the connectivity criterion or the homology."""
    injective = True
    surjective = True
    for row in rows:
        a, c = row.endpoints
        vertices = _vertices_at(pres, a, c)
        hit: Dict[Any, int] = {}
        for component in row.full_graph.components:
            labels = {pres.law.get((vertices[index][1], vertices[index][2]))
                      for index in component}
            if len(labels) != 1:
                return None                       # not balanced; route 3 does not apply
            label = labels.pop()
            if label is None:
                return None                       # not closed; route 3 does not apply
            hit[label] = hit.get(label, 0) + 1
        if any(count > 1 for count in hit.values()):
            injective = False
        if set(hit) != set(row.direct_labels):
            surjective = False
    return injective and surjective


# ---- the §2.4 shadows, and the by-name roster surfaces (§7.86) ----------------------------------

def matrix_by_name(pres: ComparisonPresentation, name: str) -> SetMatrix:
    """The declared matrix by name. §7.86: the accepted subset is the module constant
    MATRIX_NAMES, and a name outside it refuses at entry."""
    if name not in MATRIX_NAMES:
        raise RosterNameRefusal(
            "a by-name matrix lookup asked for a name outside the declared roster",
            requested=name, roster=MATRIX_NAMES)
    return {"m_u": pres.m_u, "m_v": pres.m_v, "m_w": pres.m_w}[name]


def shadow(pres: ComparisonPresentation, name: str, kind: str) -> Tuple[Tuple[int, ...], ...]:
    """A §2.4 decategorification of one declared matrix, by name. "Neither retains the full
    comparison object": the Boolean support (2.12) detects whether SOME factorization exists, the
    cardinality shadow (2.13) counts occurrences, and neither knows whether two occurrences are
    distinct labels, two disconnected realizations of one label, or two representatives identified
    by a mediator arrow."""
    if kind not in SHADOW_KINDS:
        raise RosterNameRefusal(
            "a shadow read asked for a kind outside the declared roster",
            requested=kind, roster=SHADOW_KINDS)
    matrix = matrix_by_name(pres, name)
    return matrix.boolean_matrix() if kind == "boolean" else matrix.cardinality_matrix()


def cardinality_product(left: SetMatrix, right: SetMatrix) -> Tuple[Tuple[int, ...], ...]:
    """(2.13): ordinary natural-number matrix multiplication of the cardinality shadows.

    EXACT ONLY FOR A DISCRETE MIDDLE FIBER, which is the note's stated hypothesis and its measured
    caution in one: "For a nondiscrete middle category, the raw sum in (2.13) can OVERCOUNT because
    the coend relations identify representatives; one must form the coend before taking
    cardinality." Compare against `full_witness_graph(...).n_components` to see the gap."""
    _require_composable_shape(left, right)
    return tuple(tuple(sum(len(left.entries[(row, middle)]) * len(right.entries[(middle, column)])
                           for middle in left.target)
                       for column in right.target)
                 for row in left.source)


def boolean_product(left: SetMatrix, right: SetMatrix) -> Tuple[Tuple[int, ...], ...]:
    """(2.12)'s composition law: Boolean relation composition. "Because a quotient of a nonempty
    witness set remains nonempty, support sends horizontal coend composition to Boolean relation
    composition" — so this one is exact for any middle fiber, and correspondingly blind."""
    _require_composable_shape(left, right)
    return tuple(tuple(1 if any(left.entries[(row, middle)] and right.entries[(middle, column)]
                                for middle in left.target) else 0
                       for column in right.target)
                 for row in left.source)


def discrete_coend(left: SetMatrix, right: SetMatrix) -> SetMatrix:
    """(0.3) over a DISCRETE middle fiber, where the coend has no identifications and reduces to
    the set of composable pairs. The labels are the pairs themselves, which keeps provenance:
    (5.10)'s and (3.12)'s composites are compared to their direct counterparts by SHAPE (the
    cardinality matrix), never by label, because the labels on the two sides are different objects
    naming the same comparison."""
    _require_composable_shape(left, right)
    nonempty: Dict[Tuple[Any, Any], Tuple[Any, ...]] = {}
    for row in left.source:
        for column in right.target:
            pairs = tuple((x, y) for middle in left.target
                          for x in left.entries[(row, middle)]
                          for y in right.entries[(middle, column)])
            if pairs:
                nonempty[(row, column)] = pairs
    return set_matrix(left.source, right.target, nonempty)


def _require_composable_shape(left: SetMatrix, right: SetMatrix) -> None:
    if left.target != right.source:
        raise FiberRefusal(
            "two matrices are not horizontally composable: the left target fiber and the right "
            "source fiber differ", left_target=left.target, right_source=right.source)


# ---- §3: the discrete span calculus (Thm 3.2, Cor 3.3, Cor 3.4) ---------------------------------

@dataclass(frozen=True)
class SpanCensus:
    """Thm 3.2 and Cor 3.3 on one discrete span X <-r- S -f-> Y.

    Both representability bits are computed TWICE — once from the bijectivity of the legs (the
    theorem's criterion) and once from the row/column totals of the computed (3.11) matrix
    (Prop 5.1's direct test) — and tied on the integrity rung. The theorem is verified on every
    call, not assumed."""
    apex_size: int
    left_bijective: bool                    # r: S -> X
    right_bijective: bool                   # f: S -> Y
    companion_representable: bool           # Thm 3.2(1)
    right_representable: bool               # Thm 3.2(2)
    nonthin: bool                           # some entry carries two or more comparisons
    matrix: SetMatrix
    cardinality: Tuple[Tuple[int, ...], ...]


def discrete_span_proarrow(left_objects: Iterable[Any], apex: Iterable[Any],
                           right_objects: Iterable[Any],
                           left_leg: Mapping[Any, Any],
                           right_leg: Mapping[Any, Any]) -> SetMatrix:
    """(3.11): P_{r,f}(x,y) = {s in S : r(s) = x, f(s) = y}, as a Set-valued matrix whose labels
    ARE the apex points — the provenance the Boolean shadow forgets."""
    x_objects = tuple(left_objects)
    s_objects = tuple(apex)
    y_objects = tuple(right_objects)
    _require_leg(s_objects, x_objects, left_leg, "r")
    _require_leg(s_objects, y_objects, right_leg, "f")
    nonempty: Dict[Tuple[Any, Any], List[Any]] = {}
    for point in s_objects:
        nonempty.setdefault((left_leg[point], right_leg[point]), []).append(point)
    return set_matrix(x_objects, y_objects, nonempty)


def _require_leg(apex: Tuple[Any, ...], endpoint: Tuple[Any, ...],
                 leg: Mapping[Any, Any], name: str) -> None:
    _require_fiber(apex, f"span apex ({name})")
    _require_fiber(endpoint, f"span endpoint ({name})")
    missing = tuple(point for point in apex if point not in leg)
    if missing:
        raise SpanRefusal(
            "a span leg is not total on the apex; Thm 3.2's census reads the FIBERS of the leg, "
            "and a partial leg has no fiber decomposition at all",
            leg=name, n_missing=len(missing), missing=missing[:4])
    outside = tuple(point for point in apex if leg[point] not in endpoint)
    if outside:
        raise SpanRefusal("a span leg lands outside its declared endpoint set",
                          leg=name, n_outside=len(outside), points=outside[:4])


def span_census(left_objects: Iterable[Any], apex: Iterable[Any], right_objects: Iterable[Any],
                left_leg: Mapping[Any, Any], right_leg: Mapping[Any, Any]) -> SpanCensus:
    """Thm 3.2's representability census, verified against Prop 5.1's direct test."""
    x_objects = tuple(left_objects)
    s_objects = tuple(apex)
    y_objects = tuple(right_objects)
    matrix = discrete_span_proarrow(x_objects, s_objects, y_objects, left_leg, right_leg)
    left_bijective = _is_bijective(s_objects, x_objects, left_leg)
    right_bijective = _is_bijective(s_objects, y_objects, right_leg)
    criterion = (left_bijective, right_bijective)
    direct = (matrix.is_companion(), matrix.is_conjoint())
    _require_span_census_agreement(criterion, direct)
    return SpanCensus(
        apex_size=len(s_objects), left_bijective=left_bijective, right_bijective=right_bijective,
        companion_representable=left_bijective, right_representable=right_bijective,
        nonthin=not matrix.is_thin(), matrix=matrix,
        cardinality=matrix.cardinality_matrix())


def _is_bijective(domain: Tuple[Any, ...], codomain: Tuple[Any, ...],
                  leg: Mapping[Any, Any]) -> bool:
    images = [leg[point] for point in domain]
    return len(set(images)) == len(domain) and set(images) == set(codomain)


@dataclass(frozen=True)
class MinimalityCertificate:
    """§0's exact minimality measure, computed rather than quoted.

    "Among discrete span plants whose three fibers are nonempty, the SMALLEST BY TOTAL FIBER-OBJECT
    COUNT whose two legs are oppositely represented and whose composite is nonthin and represented
    in neither direction has singleton endpoint fibers and a two-object mediator fiber." The search
    below enumerates every shape and every pair of legs up to the declared object budget and
    reports the least total that admits a witness, together with every shape achieving it and the
    reason each smaller or sibling shape fails. The note's own justification — "three total objects
    force all three nonempty fibers to be singleton"; "with four total objects, placing the extra
    object in either endpoint leaves ONE SPAN MAP BIJECTIVE" — is recoverable from `rejected`."""
    budget: int
    totals_searched: Tuple[int, ...]
    least_total: Optional[int]
    witness_shapes: Tuple[Tuple[int, int, int], ...]
    rejected: Tuple[Tuple[Tuple[int, int, int], str], ...]
    n_candidates: int


def minimal_nonthin_span(budget: int = 4) -> MinimalityCertificate:
    """The exhaustive finite search behind §0's (1,2,1) claim.

    A shape (n_i, n_j, n_k) with all fibers nonempty QUALIFIES when some pair of legs r: A_j -> A_i,
    f: A_j -> A_k makes M_u = r^* a conjoint but not a companion, M_v = f_* a companion but not a
    conjoint (the note's "oppositely represented"), and the composite P_{r,f} nonthin and
    representable in neither direction."""
    if isinstance(budget, bool) or not isinstance(budget, int) or budget < 3:
        raise SpanRefusal(
            "the minimality search needs an object budget of at least 3; below it no shape has "
            "three nonempty fibers and the search would report 'no witness' for want of a "
            "candidate rather than for a mathematical reason", budget=budget)
    totals: List[int] = []
    rejected: List[Tuple[Tuple[int, int, int], str]] = []
    witness_shapes: List[Tuple[int, int, int]] = []
    least: Optional[int] = None
    n_candidates = 0
    for total in range(3, budget + 1):
        totals.append(total)
        for n_i in range(1, total - 1):
            for n_j in range(1, total - n_i):
                n_k = total - n_i - n_j
                if n_k < 1:
                    continue
                shape = (n_i, n_j, n_k)
                x_objects = tuple(f"x{index}" for index in range(n_i))
                s_objects = tuple(f"s{index}" for index in range(n_j))
                y_objects = tuple(f"y{index}" for index in range(n_k))
                reason = "no leg pair is oppositely represented with a nonthin unrepresented composite"
                qualifies = False
                for r_values in product(x_objects, repeat=n_j):
                    for f_values in product(y_objects, repeat=n_j):
                        n_candidates += 1
                        left_leg = dict(zip(s_objects, r_values))
                        right_leg = dict(zip(s_objects, f_values))
                        conjoint_leg = _conjoint_matrix(x_objects, s_objects, left_leg)
                        companion_leg = _companion_matrix(s_objects, y_objects, right_leg)
                        composite = span_census(x_objects, s_objects, y_objects,
                                                left_leg, right_leg)
                        opposite = (conjoint_leg.is_conjoint() and not conjoint_leg.is_companion()
                                    and companion_leg.is_companion()
                                    and not companion_leg.is_conjoint())
                        unrepresented = not (composite.companion_representable
                                             or composite.right_representable)
                        if opposite and unrepresented and composite.nonthin:
                            qualifies = True
                            break
                        if not opposite:
                            reason = ("some leg is represented in both directions (a bijective "
                                      "span map)")
                        elif not composite.nonthin:
                            reason = "the composite is thin"
                    if qualifies:
                        break
                if qualifies:
                    witness_shapes.append(shape)
                    if least is None:
                        least = total
                else:
                    rejected.append((shape, reason))
        if least is not None:
            break
    return MinimalityCertificate(
        budget=budget, totals_searched=tuple(totals), least_total=least,
        witness_shapes=tuple(witness_shapes), rejected=tuple(rejected),
        n_candidates=n_candidates)


def _conjoint_matrix(x_objects: Tuple[Any, ...], s_objects: Tuple[Any, ...],
                     leg: Mapping[Any, Any]) -> SetMatrix:
    """r^*(x, s) = A_i(x, r s) (5.3): a singleton exactly at x = r(s)."""
    return set_matrix(x_objects, s_objects,
                      {(leg[s], s): (("conj", s),) for s in s_objects})


def _companion_matrix(s_objects: Tuple[Any, ...], y_objects: Tuple[Any, ...],
                      leg: Mapping[Any, Any]) -> SetMatrix:
    """f_*(s, y) = A_k(f s, y) (5.2): a singleton exactly at y = f(s)."""
    return set_matrix(s_objects, y_objects,
                      {(s, leg[s]): (("comp", s),) for s in s_objects})


@dataclass(frozen=True)
class Collage:
    """The multi-collage (7.1): objects are the disjoint union of the fiber objects, and
    Hom((i,a),(j,b)) is the disjoint union of the comparison sets over the base arrows i -> j."""
    objects: Tuple[Tuple[Any, Any], ...]
    n_objects: int
    n_identity_arrows: int
    n_route_arrows: int
    n_morphisms: int
    hom: Mapping[Tuple[Tuple[Any, Any], Tuple[Any, Any]], Tuple[Any, ...]]


def multi_collage(pres: ComparisonPresentation) -> Collage:
    """Coll(M) (7.1) at the declared base [2]. Objects are tagged by their phase so the three
    fibers stay disjoint even when they share object names — the collage is a DISJOINT union, and
    silently merging equal names would be the endpoint erasure of §4.3 one level up."""
    objects = (tuple(("i", a) for a in pres.fiber_i)
               + tuple(("j", b) for b in pres.fiber_j)
               + tuple(("k", c) for c in pres.fiber_k))
    hom: Dict[Tuple[Tuple[Any, Any], Tuple[Any, Any]], Tuple[Any, ...]] = {}
    for a in pres.fiber_i:
        for b in pres.fiber_j:
            if pres.m_u.entry(a, b):
                hom[(("i", a), ("j", b))] = pres.m_u.entry(a, b)
    for b in pres.fiber_j:
        for c in pres.fiber_k:
            if pres.m_v.entry(b, c):
                hom[(("j", b), ("k", c))] = pres.m_v.entry(b, c)
    for a in pres.fiber_i:
        for c in pres.fiber_k:
            if pres.m_w.entry(a, c):
                hom[(("i", a), ("k", c))] = pres.m_w.entry(a, c)
    n_route = sum(len(labels) for labels in hom.values())
    return Collage(objects=objects, n_objects=len(objects), n_identity_arrows=len(objects),
                   n_route_arrows=n_route, n_morphisms=len(objects) + n_route, hom=hom)


@dataclass(frozen=True)
class EndpointEvaluation:
    """Cor 3.4: the endpoint evaluator End (3.15) into the thin phase chain is NOT faithful when
    two distinct route arrows share their phase endpoints. "Any quotient that retains only endpoint
    relations erases exact mechanism identity"."""
    faithful: bool
    collisions: Tuple[Tuple[Any, Any], ...]        # unordered pairs of distinct collapsed arrows
    n_collisions: int
    collapsed_homs: Tuple[Tuple[Tuple[Any, Any], int], ...]   # (phase pair, arrows collapsed)


def endpoint_evaluation(pres: ComparisonPresentation) -> EndpointEvaluation:
    """Evaluate every route arrow of the multi-collage at its PHASE endpoints only and report the
    collisions. The thin target chain E has one arrow per ordered phase pair, so two comparisons
    with the same phase endpoints are identified no matter what provenance they carry."""
    collage = multi_collage(pres)
    by_phase: Dict[Tuple[Any, Any], List[Any]] = {}
    for (source, target), labels in collage.hom.items():
        by_phase.setdefault((source[0], target[0]), []).extend(labels)
    collisions: List[Tuple[Any, Any]] = []
    collapsed: List[Tuple[Tuple[Any, Any], int]] = []
    for phase_pair, labels in sorted(by_phase.items(), key=lambda item: repr(item[0])):
        collapsed.append((phase_pair, len(labels)))
        for index, left in enumerate(labels):
            for right in labels[index + 1:]:
                collisions.append((left, right))
    return EndpointEvaluation(
        faithful=not collisions, collisions=tuple(collisions), n_collisions=len(collisions),
        collapsed_homs=tuple(collapsed))


@dataclass(frozen=True)
class FibrationBoundary:
    """Thm 7.1: the collage projection pi is a fibration if and only if M is a pseudofunctor AND
    every column M_u(-, b) is right representable. Both halves are reported separately because the
    theorem is an equivalence with two independent hypotheses — a presentation can be pseudo with
    unrepresentable columns (the §3 route plant is exactly that) or representable without being
    pseudo."""
    pseudofunctor: bool
    columns_right_representable: bool
    per_matrix: Tuple[Tuple[str, bool], ...]
    is_fibration: bool


def fibration_boundary(pres: ComparisonPresentation) -> FibrationBoundary:
    """Thm 7.1 at the declared reduct. On discrete endpoint fibers, "every column M_u(-,b) is right
    representable" is Prop 5.1(2)'s exactly-one-singleton-per-column test. The identity base arrows
    carry hom profunctors by normality (1.2) and are representable by construction, so only the
    three declared strict arrows are tested; that restriction is part of the reduct."""
    report = tuple((name, matrix_by_name(pres, name).is_conjoint()) for name in MATRIX_NAMES)
    columns = all(flag for _name, flag in report)
    pseudo = nonthin_compositor(pres).pseudofunctor
    return FibrationBoundary(pseudofunctor=pseudo, columns_right_representable=columns,
                             per_matrix=report, is_fibration=pseudo and columns)


# ---- §5: typed partiality, the representability census, and companion completion ----------------

@dataclass(frozen=True)
class PartialGraphCensus:
    """Cor 5.2 on a declared finite partial function g: D subset X -> Y.

    Both bits are computed twice — from the criterion (totality; bijectivity of g_D) and from the
    direct Prop 5.1 row/column test on the computed graph — and tied on the integrity rung. The
    note's (5.7) is the point: "partial forward operation does NOT imply absence of
    opposite-direction right representation"."""
    total: bool                              # D = X
    restricted_bijective: bool               # g_D: D -> Y bijective
    companion_representable: bool            # Cor 5.2(1)
    right_representable: bool                # Cor 5.2(2)
    graph: SetMatrix
    row_totals: Tuple[int, ...]
    column_totals: Tuple[int, ...]


def partial_graph(x_objects: Iterable[Any], y_objects: Iterable[Any],
                  g_map: Mapping[Any, Any]) -> SetMatrix:
    """Gamma_g: X -/-> Y, the exact truth-valued graph (5.6) of a partial function. A source
    outside the declared domain gets an EMPTY ROW — which is a defined exact relation, not a
    missing one (§5.2's closing paragraph)."""
    x_tuple = tuple(x_objects)
    y_tuple = tuple(y_objects)
    _require_partial_function(x_tuple, y_tuple, g_map)
    return set_matrix(x_tuple, y_tuple,
                      {(source, target): (("graph", source),) for source, target in g_map.items()})


def _require_partial_function(x_objects: Tuple[Any, ...], y_objects: Tuple[Any, ...],
                              g_map: Mapping[Any, Any]) -> None:
    _require_fiber(x_objects, "partial-function source")
    _require_fiber(y_objects, "partial-function target")
    outside_domain = tuple(source for source in g_map if source not in x_objects)
    if outside_domain:
        raise PartialFunctionRefusal(
            "the declared partial function has a source outside X",
            n_outside=len(outside_domain), sources=outside_domain[:4])
    outside_codomain = tuple(source for source, target in g_map.items()
                             if target not in y_objects)
    if outside_codomain:
        raise PartialFunctionRefusal(
            "the declared partial function lands outside Y",
            n_outside=len(outside_codomain), sources=outside_codomain[:4])


def partial_graph_census(x_objects: Iterable[Any], y_objects: Iterable[Any],
                         g_map: Mapping[Any, Any]) -> PartialGraphCensus:
    """Cor 5.2's exact census, verified against Prop 5.1 on every call."""
    x_tuple = tuple(x_objects)
    y_tuple = tuple(y_objects)
    graph = partial_graph(x_tuple, y_tuple, g_map)
    domain = tuple(source for source in x_tuple if source in g_map)
    total = len(domain) == len(x_tuple)
    restricted_bijective = _is_bijective(domain, y_tuple, g_map) if domain else False
    criterion = (total, restricted_bijective)
    direct = (graph.is_companion(), graph.is_conjoint())
    _require_partial_census_agreement(criterion, direct)
    return PartialGraphCensus(
        total=total, restricted_bijective=restricted_bijective,
        companion_representable=total, right_representable=restricted_bijective,
        graph=graph, row_totals=graph.row_totals(), column_totals=graph.column_totals())


@dataclass(frozen=True)
class TotalizationReport:
    """Thm 5.3: typed totalization is companion completion.

    `forward_graph` is P_ghat: X -/-> Y-hat, ALWAYS a companion (the theorem, asserted on this
    drawer's own output). `right_representable` is the note's careful second half: ghat_* is also a
    conjoint only when ghat is bijective, and "neither fact by itself supplies a cartesian lift for
    a larger comparison doctrine, a bifibration, or inverse execution".
    `restriction_matches_partial` is (5.9): pointwise restriction along the ordinary-output
    inclusion recovers the partial graph exactly. "A refusal singleton is therefore not an empty
    comparison entry" — the restriction HIDES the refusal, it does not identify the two."""
    ordinary_outputs: Tuple[Any, ...]
    adjoined_outputs: Tuple[Any, ...]
    missing_sources: Tuple[Any, ...]
    forward_graph: SetMatrix
    companion_representable: bool             # Thm 5.3: always True
    right_representable: bool                 # iff ghat is bijective
    totalized_bijective: bool
    restriction: SetMatrix
    restriction_matches_partial: bool         # (5.9)


def totalize(x_objects: Iterable[Any], y_objects: Iterable[Any], g_map: Mapping[Any, Any],
             dispositions: Mapping[Any, Tuple[Any, ...]]) -> TotalizationReport:
    """(5.8)'s typed totalization, for any finite partial function.

    `dispositions` is the declared ROSTER per missing source, and it is a roster on purpose: §4.4
    says in as many words that "a missing source assigned two refusal outcomes is not a
    deterministic totalization", so the arity is the thing being checked and hiding it behind a
    single value would make the adversary inexpressible. Exactly one declared disposition per
    missing source, or the totalization is refused."""
    x_tuple = tuple(x_objects)
    y_tuple = tuple(y_objects)
    _require_partial_function(x_tuple, y_tuple, g_map)
    missing = tuple(source for source in x_tuple if source not in g_map)
    roster = dict(dispositions)
    unassigned = tuple(source for source in missing if source not in roster)
    if unassigned:
        raise NondeterministicTotalizationRefusal(
            "a missing source has no declared disposition; Thm 5.3 totalizes by supplying one "
            "declared typed output for EVERY missing source",
            n_unassigned=len(unassigned), sources=unassigned[:4])
    extra = tuple(source for source in roster if source not in missing)
    if extra:
        raise NondeterministicTotalizationRefusal(
            "a disposition was declared for a source that is not missing; totalization adjoins "
            "outputs for the undefined sources only, and a disposition on a live source would "
            "overwrite a defined value",
            n_extra=len(extra), sources=extra[:4])
    for source in missing:
        outcomes = tuple(roster[source])
        if len(outcomes) != 1:
            raise NondeterministicTotalizationRefusal(
                "a missing source was assigned a number of dispositions other than exactly one; "
                "SS4.4: its forward row would have that many elements and would not be a "
                "companion, so Thm 5.3's conclusion would be claimed for a function that is not "
                "one", source=source, n_outcomes=len(outcomes), outcomes=outcomes)
    adjoined: List[Any] = []
    for source in missing:
        outcome = tuple(roster[source])[0]
        if outcome in y_tuple:
            raise PartialFunctionRefusal(
                "a declared disposition collides with an ordinary output; SS5.2 ADJOINS the "
                "refusal to the codomain, and a disposition that is already an ordinary output "
                "makes (5.9)'s restriction unable to tell a refusal from a value",
                source=source, outcome=outcome)
        if outcome not in adjoined:
            adjoined.append(outcome)
    hat = y_tuple + tuple(adjoined)
    total_map = dict(g_map)
    for source in missing:
        total_map[source] = tuple(roster[source])[0]
    forward = set_matrix(x_tuple, hat,
                         {(source, target): (("total", source),)
                          for source, target in total_map.items()})
    _require_totalized_companion(forward.is_companion(), len(x_tuple), len(missing))
    restriction = set_matrix(x_tuple, y_tuple,
                             {(source, target): forward.entry(source, target)
                              for source in x_tuple for target in y_tuple
                              if forward.entry(source, target)})
    partial = partial_graph(x_tuple, y_tuple, g_map)
    return TotalizationReport(
        ordinary_outputs=y_tuple, adjoined_outputs=tuple(adjoined), missing_sources=missing,
        forward_graph=forward, companion_representable=forward.is_companion(),
        right_representable=forward.is_conjoint(),
        totalized_bijective=_is_bijective(x_tuple, hat, total_map),
        restriction=restriction,
        restriction_matches_partial=(restriction.cardinality_matrix()
                                     == partial.cardinality_matrix()))


@dataclass(frozen=True)
class DomainSpanFactorization:
    """(5.10) Gamma_g = (g_D)_* (x) i^* and (5.12) Gamma_g^T = i_* (x) (g_D)^*, with (5.13)'s
    complete variance table.

    "This factorization removes undefined sources from the operation's domain type. IT DOES NOT
    EMIT A REFUSAL." Domain restriction and refusal-codomain totalization are two DIFFERENT exact
    dispositions of partiality, and this drawer keeps them at two different call sites for exactly
    that reason. (5.10) also carries the second span lesson: composing represented companion and
    conjoint legs need not make the composite represented in either direction."""
    composite: SetMatrix
    direct: SetMatrix
    agrees: bool                                    # (5.10)
    transpose_composite: SetMatrix
    transpose_direct: SetMatrix
    transpose_agrees: bool                          # (5.12)
    variance_table: Tuple[Tuple[str, bool, bool], ...]   # (5.13): (proarrow, companion, right rep)


def domain_span_factorization(x_objects: Iterable[Any], y_objects: Iterable[Any],
                              g_map: Mapping[Any, Any]) -> DomainSpanFactorization:
    """(5.10)/(5.12)/(5.13), computed by forming the two coends and comparing them to the direct
    graphs by SHAPE. Labels differ on the two sides by construction — the composite's labels are
    pairs — so the comparison is of cardinality matrices, which is what "the same proarrow" means
    here."""
    x_tuple = tuple(x_objects)
    y_tuple = tuple(y_objects)
    _require_partial_function(x_tuple, y_tuple, g_map)
    domain = tuple(source for source in x_tuple if source in g_map)
    if not domain:
        raise PartialFunctionRefusal(
            "the declared domain D is empty, so the (5.10) factorization runs through an empty "
            "category; every row/column verdict about (g_D)_* and i^* would then be vacuously "
            "positive (SS7.80)",
            n_sources=len(x_tuple), n_domain=0)
    inclusion_conjoint = set_matrix(x_tuple, domain,
                                    {(d, d): (("incl", d),) for d in domain})
    domain_companion = set_matrix(domain, y_tuple,
                                  {(d, g_map[d]): (("gd", d),) for d in domain})
    composite = discrete_coend(inclusion_conjoint, domain_companion)
    direct = partial_graph(x_tuple, y_tuple, g_map)

    domain_conjoint = set_matrix(y_tuple, domain,
                                 {(g_map[d], d): (("gd*", d),) for d in domain})
    inclusion_companion = set_matrix(domain, x_tuple,
                                     {(d, d): (("incl*", d),) for d in domain})
    transpose_composite = discrete_coend(domain_conjoint, inclusion_companion)
    transpose_direct = _transpose(direct)

    inclusion_bijective = len(domain) == len(x_tuple)
    restricted_bijective = _is_bijective(domain, y_tuple, g_map)
    table = (
        ("Gamma_g", inclusion_bijective, restricted_bijective),
        ("Gamma_g^T", restricted_bijective, inclusion_bijective),
    )
    agrees = composite.cardinality_matrix() == direct.cardinality_matrix()
    transpose_agrees = (transpose_composite.cardinality_matrix()
                        == transpose_direct.cardinality_matrix())
    _require_factorization(agrees, transpose_agrees)
    return DomainSpanFactorization(
        composite=composite, direct=direct, agrees=agrees,
        transpose_composite=transpose_composite, transpose_direct=transpose_direct,
        transpose_agrees=transpose_agrees, variance_table=table)


def _transpose(matrix: SetMatrix) -> SetMatrix:
    """The opposite proarrow, with tagged labels so the transpose's provenance stays distinct from
    the original's (the two are different comparisons, not one comparison read twice)."""
    return set_matrix(matrix.target, matrix.source,
                      {(column, row): tuple(("T", label)
                                            for label in matrix.entries[(row, column)])
                       for row in matrix.source for column in matrix.target
                       if matrix.entries[(row, column)]})


# ---- the note's own plants, verbatim (§3.1 and §4) ---------------------------------------------

def route_plant() -> ComparisonPresentation:
    """The minimal (1,2,1) nonthin span plant of §3.1, entry for entry from (3.2)-(3.4).

    A_2 = {s}, A_1 = {i, b}, A_0 = {t}; M_u(s,i) = {d}, M_u(s,b) = {b1}; M_v(i,t) = {f},
    M_v(b,t) = {b2}; M_w(s,t) = {rho, beta}; f . d = rho and b2 . b1 = beta. The mediator is
    DISCRETE, so "there are no cross-splices ... each leg is typed by its middle route object".

    The middle objects retain two route identities: i is the intended route provenance and b the
    bypass. Both label fibers are singletons, so the compositor is bijective — and the FULL witness
    graph is disconnected, which is not a defect: "its two components are the two intended direct
    comparisons"."""
    return presentation(
        ("s",), ("i", "b"), ("t",),
        {("s", "i"): ("d",), ("s", "b"): ("b1",)},
        {("i", "t"): ("f",), ("b", "t"): ("b2",)},
        {("s", "t"): ("rho", "beta")},
        {("d", "f"): "rho", ("b1", "b2"): "beta"})


def missing_factorization_plant() -> ComparisonPresentation:
    """§4.1's RED: the middle fiber is {i} and only d, f survive, while M_w(s,t) keeps both rho and
    beta. The laxator is the inclusion {rho} -> {rho, beta} and its failure is
    H~_{-1}(W(s,t;beta)) = Z — "the exact obstruction created by an atomic direct bypass for which
    the declared middle phase has no provenance-bearing factorization"."""
    return presentation(
        ("s",), ("i",), ("t",),
        {("s", "i"): ("d",)},
        {("i", "t"): ("f",)},
        {("s", "t"): ("rho", "beta")},
        {("d", "f"): "rho"})


def ambiguous_factorization_plant() -> ComparisonPresentation:
    """§4.2's RED: the direct set is {rho}, the middle fiber is discrete {i1, i2}, and both routes
    are declared equal to rho. The laxator is the fold map and H~_0(W(s,t;rho)) = Z.

    "This is an ambiguity defect ONLY BECAUSE the two factorizations are declared to be one direct
    comparison. If their provenance makes them two direct comparisons, the correct object is the
    plant in Section 3 and there is no defect." The two plants differ in one declared field."""
    return presentation(
        ("s",), ("i1", "i2"), ("t",),
        {("s", "i1"): ("d1",), ("s", "i2"): ("d2",)},
        {("i1", "t"): ("f1",), ("i2", "t"): ("f2",)},
        {("s", "t"): ("rho",)},
        {("d1", "f1"): "rho", ("d2", "f2"): "rho"})


def provenance_erasure_plant() -> ComparisonPresentation:
    """§4.3's RED: start from §3's plant and quotient rho ~ beta solely because the endpoint
    evaluator agrees. "The two singleton witness fibers become one disconnected two-vertex fiber,
    changing an exact bijective compositor into (4.5). Thus endpoint erasure can MANUFACTURE a
    degree-zero composition obstruction that was absent in the provenance-bound category"."""
    return presentation(
        ("s",), ("i", "b"), ("t",),
        {("s", "i"): ("d",), ("s", "b"): ("b1",)},
        {("i", "t"): ("f",), ("b", "t"): ("b2",)},
        {("s", "t"): ("endpoint",)},
        {("d", "f"): "endpoint", ("b1", "b2"): "endpoint"})


def closure_failure_plant() -> ComparisonPresentation:
    """§4.4 control 1: every fiber terminal, M_u = M_v = 1, M_{vu} = empty. "The coend contains one
    composable witness, but there is no function 1 -> empty. No laxator exists."

    The presentation is well formed and the refusal channel is silent: this is a mathematical state
    of declared data, so it comes back as the CLOSURE_FAILURE verdict with `direct_codomain_size`
    zero — the field that says no declared law could have repaired it."""
    return presentation(
        ("s",), ("m",), ("t",),
        {("s", "m"): ("x",)},
        {("m", "t"): ("y",)},
        {},
        {})


def _cycle_skeleton(law: Mapping[Tuple[Any, Any], Any],
                    direct: Mapping[Tuple[Any, Any], Iterable[Any]]) -> ComparisonPresentation:
    """The shared three-mediator triangle used by the two nondiscrete plants below. Three mediators
    b1, b2, b3 each carry one first-leg and one second-leg witness, and three generating arrows
    close the induced edges into a cycle."""
    return presentation(
        ("a",), ("b1", "b2", "b3"), ("c",),
        {("a", "b1"): ("x1",), ("a", "b2"): ("x2",), ("a", "b3"): ("x3",)},
        {("b1", "c"): ("y1",), ("b2", "c"): ("y2",), ("b3", "c"): ("y3",)},
        direct, law,
        arrows=(("al", "b1", "b2"), ("be", "b2", "b3"), ("ga", "b3", "b1")),
        act_u={("al", "x1"): "x2", ("be", "x2"): "x3", ("ga", "x3"): "x1"},
        act_v={("al", "y2"): "y1", ("be", "y3"): "y2", ("ga", "y1"): "y3"})


def connected_cycle_plant() -> ComparisonPresentation:
    """§2.3's GREEN: "A connected cycle is a useful GREEN: it may have nonzero H_1, but its
    augmented degrees -1 and zero vanish. Ordinary Set-valued witness collapse asks for
    CONNECTEDNESS, NOT A TREE."

    Three mediators, three witnesses, three generating edges closing a triangle, all composing to
    one direct label. The label fiber has three vertices and one component, so the compositor is
    bijective while H_1 has rank one. This plant also pays §2.4's caution in the same breath: its
    (2.13) cardinality shadow reads 3 where the coend has 1 element, because "for a nondiscrete
    middle category the raw sum can OVERCOUNT"."""
    return _cycle_skeleton(
        {("x1", "y1"): "p", ("x2", "y2"): "p", ("x3", "y3"): "p"},
        {("a", "c"): ("p",)})


def balance_failure_plant() -> ComparisonPresentation:
    """§4.4 control 2: the same generating relations as the cycle plant, but one composable pair is
    declared to have a DIFFERENT direct label. "If representative composition assigns them distinct
    direct labels, (1.4) fails and no function descends from the coend."

    The only difference from `connected_cycle_plant` is one entry of the composition law, so a
    green on the cycle plant and a red here cannot both be an artifact of the skeleton."""
    return _cycle_skeleton(
        {("x1", "y1"): "p", ("x2", "y2"): "q", ("x3", "y3"): "p"},
        {("a", "c"): ("p", "q")})
