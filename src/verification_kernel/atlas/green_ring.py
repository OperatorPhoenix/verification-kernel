"""atlas/green_ring.py — the prime-cyclic Green ring, the transport-blind channel, and the
closed-form depth of the supported-curvature lattice

(the s66 wave-3 translation of the MECHANICS development
`developments/PRIME_CYCLIC_GREEN_RING_TRANSPORT_SUPPORT_FERMAT_SOURCE_AND_STABLE_PACKET_CALCULUS.md`,
working-tree sha256 `6e42ca4ef6d72d3900b9a5c03fd40a75ff516896887e0e036192dc31c33e6a7e`, 1,913 lines,
authority WORKING_DRAFT, review verdict `PASS_AT_MATHEMATICAL_WORKING_DRAFT_SCOPE` read from the
note's own header and confirmed against the review of record's LAST superseding section per the
intake page's M-C rule; charter row [B-70] at
atlas_tools/docs/DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §8. Every statement below is cited AT ITS
NUMBER in the note at THAT digest; the note is the authority for the mathematics and this module is
the authority for nothing but its own execution. The digest was recomputed at build time and
matches the charter's `6e42ca4e` prefix exactly — no drift.)

WHAT THIS DRAWER IS. Over F_p, a module of the cyclic group C_p is a nilpotent Jordan form and
nothing more: R = F_p[C_p] = k[t]/(t^p) with t = g − 1 (0.1), and every finite-dimensional module is
a sum of the p indecomposables J_r = R/(t^r) (2.1). That makes the note's ENTIRE first half exact
mod-p integer arithmetic on matrices — no cohomology engine, no X2. This drawer computes:

  `green_block_decomposition`  (0.4)/(2.8): Hom_k(J_r,J_s) = J_p^{m−ν} + sum_{i=1..ν} J_{n−m+2i−1},
                        m = min(r,s), n = max(r,s), ν = ν_p(r,s) = min(r,s,p−r,p−s) (0.3). The
                        CLOSED FORM. Its independent partner is `jordan_type` below, which builds
                        the mapping module as an actual matrix over F_p and reads the Jordan type
                        off ranks of powers of t. Krull–Schmidt (2.8) makes the Green-ring identity
                        an actual module decomposition, so the two routes must agree at every
                        lattice point, and they are required to.
  `jordan_type`         the COMPUTED route: for a presented module, #{blocks of size >= i} =
                        rank(t^{i−1}) − rank(t^i), by mod-p Gaussian elimination. Independent of
                        every closed form on this page.
  `cohomology_ranks`    §2.3 (2.12)–(2.14): the periodic resolution alternates t and the norm
                        N = t^{p−1}, so dim H^odd = dim ker N − rank t and dim H^even = dim ker t −
                        rank N. A THIRD route to ν, through linear algebra rather than through any
                        decomposition, and (0.5)'s dim H^q(C_p;Hom_k(J_r,J_s)) = ν_p(r,s) is the
                        agreement of all three.
  `blind_channel_report` §3: the canonical head-to-socle generator b_rs (3.3) of the transport-blind
                        line (0.6), and its class in each parity. Odd (0.7): dim = 1 iff r = s = 1,
                        computed by testing membership of b_rs in im(t_M) and CONFIRMED by
                        re-executing the note's own explicit witnesses (3.6)/(3.7). Even (0.8):
                        dim = 1 iff r + s <= p, computed by testing membership in im(N_M) and
                        CONFIRMED by CONSTRUCTING the projective factorization (3.9)–(3.11) whenever
                        r + s >= p + 1 and verifying v∘u = b_rs on the nose.
  `block_square_depth`  THE HEADLINE COMPUTABLE (0.11)/(3.16): dim TS^{2q}(J_r,J_s) =
                        min(r−1, s−1, p−r, p−s) — the discrete depth of the lattice point (r,s)
                        inside the nontrivial nonprojective block square. Three independent routes
                        are shipped and required to agree everywhere: this closed form; the
                        subtraction (computed ν) − (computed even blind rank); and
                        `nested_rectangle_depth`, (3.27)'s assembly of the rank from nested discrete
                        rectangles. `ts_rank_odd` is (0.10) with the same treatment.
  `projective_wall_census`  §3.28/§11.2, the note's sharpest structural claim made executable: as a
                        pair crosses r+s = p to r+s = p+1, total cohomology drops by one AND the
                        blind rank drops by one, so the supported rank does not jump. "The support
                        quotient cancels the presentation wall that the total cohomology sees."
                        Both deltas are measured, not asserted.
  `wall_asymmetry`      A MEASURED FINDING ABOUT THAT CLAIM, and the one place this drawer reports
                        something the note does not say. (3.28) names the transition
                        "r+s = p -> r+s = p+1" without naming which of the two block indices moves.
                        Exhaustively at p = 2,3,5,7,11,13: incrementing the LARGER index gives the
                        note's (-1, -1, 0) exactly, and incrementing the SMALLER one gives
                        (0, -1, +1) — no nonprojective summand becomes projective, the blind class
                        becomes factorable anyway, and the supported rank RISES by one. So §3.28's
                        mechanism sentence ("one nonprojective Green summand becomes projective") is
                        the precise hypothesis and the cancellation holds exactly where it does;
                        what does not hold is the reading of §11.2 under which every crossing of the
                        wall leaves the supported invariant fixed. Certified on the major step,
                        published on the minor one, and relay-bundled.
  `additive_classifier` §3.5 (3.18)–(3.22): for arbitrary finite endpoint modules presented as
                        multiplicity vectors, the bilinear closed forms, against a FULLY COMPUTED
                        route that builds Hom_k(A,B) as one matrix, takes its Jordan type, and
                        measures the blind image by two constructions of the blind subspace — the
                        decomposition-independent one ({F : F t_A = 0 and t_B F = 0}, which is
                        exactly (1.2)'s image) and the chosen-display one (3.19)/(3.20). The note
                        distinguishes those two in its own words and so does this drawer.
  `operation_verdict`   §5.2/§5.3 (5.6)/(5.7)/(5.13)/(5.15): the operation-preservation ladder,
                        strict -> H^2 class -> TS class, with the last step SEPARATED by an
                        exhibited witness. The note's remark that "the C_3/J_2 plant did not reveal
                        the last step because its blind image in positive degree is zero" is a
                        computed fact here, not a citation.
  `least_admissible_prime`  §11.6 (11.2)/(11.3): a request for d independent supported even channels
                        forces d+1 <= r,s <= p−d hence p >= 2d+1, attained at r = s = d+1 whenever
                        2d+1 is prime and at the least prime above it otherwise. The closed form is
                        tied against an exhaustive search over primes and lattice points. "This
                        turns a declared unresolved curvature rank into a forced declaration bound."
  `fermat_source_census`, `norm_receipt`, `gauge_composition_defects`, `relative_diagonal_census`
                        §4: the universal unconfounded source is pure F_p combinatorics — the
                        Fermat gauge q_p(i,j) = j^{p−1} − i^{p−1} (0.13), its coboundary identity
                        (4.10), the translation sum (4.11), L^p = R^p = 1 and LR = RL (4.12), the
                        relative diagonal δ = L^{-1}R (4.13), the norm receipt (4.14)–(4.18) whose
                        label is Fermat's sum_{x} x^{p−1} = −1 (4.16), and the printed counts
                        (4.22)/(4.23): p / p^2 / p^4 / p^5, which are 2/4/16/32 at p = 2 and
                        3/9/81/243 at p = 3, verbatim.
  `control_table`       §9's fourteen controls, each with its exact lesson and — separately — how
                        THIS drawer knows it.

THE `support` SENSE, DECLARED (§7.71's homonym ledger; the intake page §4 records `support` as an
INTRA-repo homonym with three senses and this drawer is the third). Here, transport support is the
[B-70/87] GREEN-RING sense: the cokernel (0.9) of the map induced on group cohomology by the
canonical blind channel (1.2), Hom((A)_G,(B)^G) -> Hom_k(A,B). It is NOT:

  * the FORMED-MATRIX-CELL sense of [B-80]/[B-84]/[B-89], shipped as `atlas/linear_packets.py`'s and
    `atlas/declaration_graph.py`'s declared-vs-formed support (`SupportCellRoster`, `SupportAction`,
    `SupportShadow`, `SupportVertex`, `support_birth`);
  * the COMPACT-RESOLVER sense of [B-46];
  * `atlas/basis.py`'s separating-basis support of an observation.

No public name in this module is a bare `support`; every one of them says `ts_` (the note's own
abbreviation for its quotient (0.9)) or `blind_channel_`. For the same reason no public name is a
bare `transport` — the word collides with the shipped typed-transport drawer, and this note's
transport is a coefficient action, not a carrier move.

FOUR MORE HOMONYMS THIS ROW WALKS INTO, all recorded rather than smoothed:

  `blind`     `atlas/pair_ideals.py` ships `blind_staircase_area` / `blind_area_in_box` — the
              Nerode–Betti BLIND STAIRCASE, a region of a monomial-ideal exponent lattice. This
              note's blind is a CHANNEL: the subspace of maps that forget all nontrivial transport
              before producing an invariant output (§1.1). Two lattices, two blindnesses, no
              relation. Every name here is `blind_channel_*`.
  `curvature` the live intra-repo trap. In ATLAS-TOOLS `curvature` already means the HESSIAN
              spectrum (`calculus.curvature.curvature_spectrum`, gated by
              `_check_curvature_absspectrum.py` — eigenvalues of a second derivative). In this note
              a curvature is a class κ in H^2(G;Hom_k(A,B)) (0.16). NO public name in this module
              contains `curvature`; the invariant the note calls the supported even curvature rank
              is shipped as `block_square_depth` and `ts_rank_even`.
  `depth`     `atlas/safety_kernel.py`'s exact FAILURE depth (the length of a shortest bad word) and
              `atlas/pair_ideals.py`'s depth horizon are unrelated to (3.16)'s distance to the four
              walls of the block square. Hence `block_square_depth`, never a bare `depth`.
  `packet`    five distinct objects across the corpus already. This drawer builds none and names
              none; §§6.2–8 stay behind the X2 ledger below.

CLASS-NAME GRAIN (the s66 wave's proposed new ledger grain, §4 of the intake page). Swept before
naming: `LedgerRow` is live in `atlas/full_site_control.py`, so this drawer's parallel object is
`X2LedgerRow`; `ControlRow` is live, so this drawer's is `GreenControlRow`; `PresentationRefusal` is
live, so the module-presentation refusal is `FpModuleRefusal`; `X1RequiredRefusal` is live and
`X2RequiredRefusal` is its deliberate, distinct sibling. No name below repeats an existing class.

THE DECLARED REDUCT — TRANSCRIBED CANDIDATE, NOTHING ADOPTED (§7.69's instantiation-clause
discipline; the note licenses no reduction, so the clause is OWED by the formal side and stated here
as a candidate only):

    "Theorem 10.1 in full, Theorem 10.2, and clauses 1–4 of Theorem 10.3 survive verbatim on the
    declared reduct in which p is a prime supplied as an integer, k is F_p represented by the
    residues {0,...,p−1} under exact integer arithmetic modulo p, and every finite-dimensional
    kC_p-module is supplied as a square matrix over those residues giving the action of t = g − 1 on
    a declared ordered basis, validated to satisfy t^p = 0 — which over F_p is exactly the statement
    that g = 1 + t has order dividing p. Every dimension, rank, kernel, image, decomposition,
    cohomology group and quotient displayed in Sections 0–5 and 11 is then computed by Gaussian
    elimination over F_p in exact integer arithmetic; no eigenvalue, no field extension, no
    characteristic-zero lift and no floating point enters. The Green-ring identities (2.5)–(2.11)
    are identities of Jordan types and are decided by the ranks of the powers of t. The source of
    Section 4 is a finite indexed set over F_p with label arithmetic modulo p, and its counts
    (4.22)/(4.23), strictness (4.10)–(4.12) and norm receipt (4.14)–(4.18) are decided by
    enumeration. Sections 6.2, 6.3, 7 and 8 are NOT covered by this reduct: they quantify over
    H^3 of a semidirect product, homotopy fixed points, homotopy pullbacks and a derived fiber, none
    of which is a finite mod-p matrix computation."

THE DISPOSITION LADDER (§7.72, enforced BY TYPE — no consumer can witness one rung by another):

  SEMANTIC (values in this drawer's own codomain, NEVER exceptions)
    OPERATION_STATUSES   (5.15)'s ladder: STRICT / CLASS / TS_ONLY / NONE
    SOURCE_STATUSES      §4.5's separation doctrine: SEPARATED / CONFOUNDED
    ACTION_STATUSES      §1.3's effective-action convention: EFFECTIVE / TRIVIAL
    CONTROL_LABELS       §9's fourteen row labels, verbatim
  EPISTEMIC (values, not exceptions, and never a computed verdict)
    DISCHARGES           how THIS drawer knows a row: COMPUTED / IMPORTED / X2_GATED / DOWNSTREAM
  META-LEVEL refusal (malformed input declined; `GreenRingRefusal` leaves, registered codes)
    a non-prime modulus, a block index outside 1..p, a matrix that is not a valid t-action, a
    multiplicity vector that is empty or names a block outside the range, a display-route call on a
    module with no declared Krull–Schmidt display, an endpoint operation that is not R-linear, a
    gauge that is not a total F_p table, a dimension or design rank above the declared budget, a
    control label outside its roster, and a verdict requested for an X2-gated row.
  INTEGRITY halt (`GreenRingIntegrityError` via `refusal.require`; §7.75)
    a theorem this drawer asserts ABOUT ITS OWN OUTPUT failed on well-formed input: the closed-form
    decomposition and the computed Jordan type disagreeing, a Jordan type whose sizes do not sum to
    the dimension, the rank route and the block route to dim H^q disagreeing, the two blind-subspace
    constructions spanning different subspaces, a constructed projective factorization that does not
    reproduce b_rs, the three depth routes disagreeing, or the operation ladder failing to be a
    chain.

INHABITATION — the §7.80/§7.83 census. THE TRAPS THIS NOTE CARRIES ARE TRUE-BUT-EMPTY POSITIVES:

  r = p or s = p    DATA and the note's own `RED_PROJECTIVE` row. ν = 0, so EVERY positive
                    cohomology group vanishes and every supported rank is 0. A reader that asks
                    "did the supported rank come out zero?" and stops has learned nothing about
                    transport: the pair is projective and the whole positive theory is empty there.
                    `nu_channel_count` is therefore published beside every supported rank, and the
                    gate plants exactly this pair against a reader that concludes blindness from a
                    zero supported rank.
  p = 2             DATA and `RED_BINARY`. Every block pair over F_2 has zero transport-supported
                    positive cohomology in BOTH parities — a completely green-looking sweep in which
                    the invariant is identically zero. The note names it a RED control and so does
                    this drawer.
  r = s = 1         DATA and `RED_TRIVIAL_PAIR`. Total cohomology is one-dimensional and ENTIRELY
                    blind: the one case where the odd blind rank is nonzero. A nonzero total rank
                    with a zero supported rank.
  dim = 0           REFUSED (`EmptyModuleRefusal`). The zero module is not a small module: every
                    displayed rank, decomposition and agreement claim holds vacuously on it.
  empty multiplicity vector   REFUSED (`MultiplicityVectorRefusal`/`EmptyModuleRefusal`). An empty
                    Krull–Schmidt display is the ABSENCE of an endpoint, not an endpoint of
                    dimension zero.

NONCLAIMS. The note's §12 list is carried in full and each item is a permanent scope ceiling of this
drawer: no Green-ring formula for C_{p^a} with a > 1 or for a noncyclic group; no classification of
cup products, Massey products, power operations or multiplicative cohomology; NO independent
degree-4 curvature — the source's degree-4 equality records two-periodicity of the primitive H^2
obstruction (4.21) and nothing more; no claim that the Fermat gauge is the unique strict source with
nonzero norm; no absolute source minimality outside the component-separation doctrine; no claim that
every stable unit lifts to an automorphism of the fixed endpoint module; no claim that orbit
evaluation is injective or annihilates every blind class; no claim that all four cells of the
support/orbit grid are realized; no canonical splitting of (7.8); no one-group screening formula for
a nonisomorphic incidence stabilizer leg; no claim that operation growth is always state-invisible;
no constructible-site globalization or arbitrary-cover descent; no source-grounded nonidentity
3-filler or nonzero higher curvature; and no ATLAS source admission, implementation conformance,
empirical prevalence, formal encoding, theorem-spine adoption, `MCH-` identifier or Section 43
authority.

THIS DRAWER ADDITIONALLY DOES NOT CLAIM the parts of the note it does not implement, and they are
TYPED rather than silently absent: `x2_ledger()` names every one of them with the engine it needs
(§6.2's orbit evaluation into H^3 of a semidirect product, §6.3's diagnostic grid, §7's section
screening and one-leg fiber, §8's realized-state image, and (5.8)/(5.11)'s inhomogeneous-cochain
witness calculus), and `computed_lesson` REFUSES to return a verdict for any of them. A positive
status carried out of this drawer on an X2-gated row would be a phantom green; the type system
prevents it.

Exact arithmetic only: Python ints reduced modulo a declared prime, tuples and frozensets. No
floats anywhere, no eigenvalues, and no linear-algebra library — the elimination is written out.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

Matrix = Tuple[Tuple[int, ...], ...]
Vector = Tuple[int, ...]

# ---- the SEMANTIC disposition vocabularies (§7.72's first rung: values, never exceptions) --------

# (5.15)'s ladder: "the full hierarchy contains two different forgetful steps". Each rung is
# strictly weaker than the one above it, and the drawer asserts that chain about its own output.
OPERATION_STRICT = "OPERATION_STRICT"        # (5.6) Q mu = mu P on the nose
OPERATION_CLASS = "OPERATION_CLASS"          # (5.7) the H^2 class is preserved, the representative is not
OPERATION_TS_ONLY = "OPERATION_TS_ONLY"      # (5.13) only the supported class is preserved
OPERATION_NONE = "OPERATION_NONE"            # not even the supported class
OPERATION_STATUSES: Tuple[str, ...] = (
    OPERATION_STRICT, OPERATION_CLASS, OPERATION_TS_ONLY, OPERATION_NONE)

# §4.5's four separation conditions, as a two-valued verdict on a declared component count.
SOURCE_SEPARATED = "SOURCE_SEPARATED"        # |S| >= p (4.25): endpoint transport is separated
SOURCE_CONFOUNDED = "SOURCE_CONFOUNDED"      # the §9 `CONFOUNDED_SOURCE` row
SOURCE_STATUSES: Tuple[str, ...] = (SOURCE_SEPARATED, SOURCE_CONFOUNDED)

# §1.3's effective-action convention. "For C_p, any nonidentity representation of the generator is
# faithful because p is prime" — so the joint endpoint action image has order 1 or p, never between.
ACTION_EFFECTIVE = "ACTION_EFFECTIVE"        # some endpoint carries a block J_r with r >= 2
ACTION_TRIVIAL = "ACTION_TRIVIAL"            # both endpoints are sums of J_1; positive classes are ghosts
ACTION_STATUSES: Tuple[str, ...] = (ACTION_EFFECTIVE, ACTION_TRIVIAL)

# ---- the EPISTEMIC axis: how THIS drawer knows a row (never a computed verdict) ------------------

DISCHARGE_COMPUTED = "COMPUTED"                  # recomputed here from declared mod-p data
DISCHARGE_IMPORTED = "IMPORTED"                  # a claim recorded from the note; not recomputed
DISCHARGE_X2_GATED = "X2_GATED"                  # needs the finite F_p cochain / group-cohomology engine
DISCHARGE_DOWNSTREAM = "UNDEFINED_DOWNSTREAM"    # an upstream coordinate is not formed here
DISCHARGES: Tuple[str, ...] = (
    DISCHARGE_COMPUTED, DISCHARGE_IMPORTED, DISCHARGE_X2_GATED, DISCHARGE_DOWNSTREAM)

# The discharges that may NOT carry a verdict out of this drawer (the phantom-green guard).
NON_COMPUTED_DISCHARGES: Tuple[str, ...] = (DISCHARGE_X2_GATED, DISCHARGE_DOWNSTREAM)

# §9's control rows, by the note's own labels, in the note's own table order (§7.86: a by-name
# lookup is validated against a declared roster, never a free string).
CONTROL_GREEN_MINIMAL = "GREEN_MINIMAL"
CONTROL_GREEN_ODD_PRIME_J2 = "GREEN_ODD_PRIME_J2"
CONTROL_RED_BINARY = "RED_BINARY"
CONTROL_RED_PROJECTIVE = "RED_PROJECTIVE"
CONTROL_RED_TRIVIAL_PAIR = "RED_TRIVIAL_PAIR"
CONTROL_PARITY = "PARITY_CONTROL"
CONTROL_PROJECTIVE_WALL = "PROJECTIVE_WALL"
CONTROL_RED_INVARIANT_IS_BLIND = "RED_INVARIANT_IS_BLIND"
CONTROL_CONFOUNDED_SOURCE = "CONFOUNDED_SOURCE"
CONTROL_RED_ZERO_NORM = "RED_ZERO_NORM"
CONTROL_RED_BINARY_EXTRAPOLATION = "RED_BINARY_EXTRAPOLATION"
CONTROL_GREEN_SCREENING = "GREEN_SCREENING"
CONTROL_GREEN_DETECTION = "GREEN_DETECTION_CONTROL"
CONTROL_RED_QUOTIENT_COLLAPSE = "RED_QUOTIENT_COLLAPSE"
CONTROL_LABELS: Tuple[str, ...] = (
    CONTROL_GREEN_MINIMAL, CONTROL_GREEN_ODD_PRIME_J2, CONTROL_RED_BINARY, CONTROL_RED_PROJECTIVE,
    CONTROL_RED_TRIVIAL_PAIR, CONTROL_PARITY, CONTROL_PROJECTIVE_WALL,
    CONTROL_RED_INVARIANT_IS_BLIND, CONTROL_CONFOUNDED_SOURCE, CONTROL_RED_ZERO_NORM,
    CONTROL_RED_BINARY_EXTRAPOLATION, CONTROL_GREEN_SCREENING, CONTROL_GREEN_DETECTION,
    CONTROL_RED_QUOTIENT_COLLAPSE)

# ---- declared budgets (§7.83: refuse ABOVE the budget, never quietly start the computation) ------

MAX_PRIME = 31                # the largest modulus accepted anywhere
MAX_MODULE_DIM = 64           # the dimension of one declared endpoint module
MAX_MAPPING_DIM = 256         # the dimension of a BUILT mapping module (the elimination's cost)
MAX_SOURCE_PRIME = 7          # the largest p whose p^4 two-cells this drawer will ENUMERATE
MAX_DESIGN_RANK = 12          # the largest requested supported rank in §11.6's inverse design


# ---- the META-LEVEL rung: malformed input, declined (§7.72; atlas/refusal.py owns the base) ------

class GreenRingRefusal(AtlasRefusal):
    """Family base of this drawer's input-validation refusals. A leaf declines a presentation that
    is not one of the objects the note's theorems quantify over; nothing was computed and nothing
    is claimed."""
    code = "GREEN_RING_REFUSAL"
    vocabulary = False               # a family base, not a raised vocabulary entry


class PrimeModulusRefusal(GreenRingRefusal):
    """The declared modulus is not a prime, or exceeds MAX_PRIME. Every theorem on this page rests
    on p being PRIME twice over: F_p is a field only then (so Gaussian elimination is available at
    all), and §1.3's faithfulness argument -- "any nonidentity representation of the generator is
    faithful because p is prime" -- fails for a prime power. The note's own scope line says G = C_p,
    k = F_p, and its nonclaim 1 says the C_{p^a} formula is NOT proved."""
    code = "GREEN_RING_PRIME_MODULUS"


class BlockIndexRefusal(GreenRingRefusal):
    """A block index r outside 1 <= r <= p. The indecomposables are exactly J_1,...,J_p (2.1);
    R/(t^r) for r > p is not a module over R = k[t]/(t^p) at all, and r = 0 is the zero module,
    which is the absence of a block rather than a small one."""
    code = "GREEN_RING_BLOCK_INDEX"


class FpModuleRefusal(GreenRingRefusal):
    """The supplied presentation is not a finite F_p[C_p]-module: a non-square matrix, a ragged row,
    an entry that is not an integer, or -- the load-bearing one -- t^p != 0. Over F_p the freshman
    identity gives (1+t)^p = 1 + t^p, so t^p = 0 is EXACTLY the statement that g = 1 + t has order
    dividing p. A matrix failing it presents no C_p-action, and every decomposition, cohomology and
    blind-channel claim below quantifies over that hypothesis."""
    code = "GREEN_RING_FP_MODULE"


class MultiplicityVectorRefusal(GreenRingRefusal):
    """A Krull-Schmidt display (3.17) that is not one: a multiplicity that is negative or not an
    integer, a block index outside 1..p, or a display whose blocks are all absent. A_G, B^G and
    every bilinear sum (3.18)-(3.22) are indexed by that display, so a malformed one is not a small
    endpoint."""
    code = "GREEN_RING_MULTIPLICITY"


class KrullSchmidtDisplayRefusal(GreenRingRefusal):
    """A display-route computation was requested for a module carrying no declared Krull-Schmidt
    display. Section 3.5 is explicit that the two are different objects -- "The chosen block display
    calculates these dimensions. The subspace Blind^q_G(A,B) itself is the decomposition-independent
    image of the canonical map (1.2)" -- so a display route on a raw presented matrix is refused
    rather than silently answered by the display-free route."""
    code = "GREEN_RING_DISPLAY"


class EndomorphismRefusal(GreenRingRefusal):
    """A supplied endpoint operation or curvature representative is not R-linear: P with
    t_A P != P t_A, Q with t_B Q != Q t_B, or a representative mu with t_B mu != mu t_A. Section 5.2
    quantifies over P in End_kG(A) and Q in End_kG(B), and (5.2)'s identification of a class with a
    stable map needs mu to be a module map. A merely k-linear table is outside the hypothesis."""
    code = "GREEN_RING_ENDOMORPHISM"


class GaugeRefusal(GreenRingRefusal):
    """The declared source gauge is not a total F_p x F_p table of residues, or the requested source
    prime exceeds MAX_SOURCE_PRIME for an enumerated check. q_p is the whole content of Section 4's
    right action (4.9); a partial or out-of-range table presents no action to test for strictness."""
    code = "GREEN_RING_GAUGE"


class DimensionBudgetRefusal(GreenRingRefusal):
    """A module dimension above MAX_MODULE_DIM, or a mapping module above MAX_MAPPING_DIM. The
    theorems are finite, not cheap (§7.83): a mapping module of dimension n costs a cubic
    elimination, so the drawer refuses rather than start a computation whose size the caller did not
    declare."""
    code = "GREEN_RING_DIMENSION_BUDGET"


class DesignRankRefusal(GreenRingRefusal):
    """An inverse-design rank that is not a positive integer, or exceeds MAX_DESIGN_RANK. Section
    11.6 asks for at least d independent supported channels with d >= 1; d = 0 is the request that
    asks nothing, and its "least admissible prime" would be 2 by vacuity."""
    code = "GREEN_RING_DESIGN_RANK"


class ControlLabelRefusal(GreenRingRefusal):
    """A control row requested by a label outside CONTROL_LABELS, or an X2 coordinate outside its
    roster (§7.86: a by-name lookup validates membership at entry, so the failure lives in a guard
    and not in a bare KeyError three frames down inside a consumer)."""
    code = "GREEN_RING_CONTROL_LABEL"


class X2RequiredRefusal(GreenRingRefusal):
    """A verdict was requested for a row whose discharge is X2_GATED or UNDEFINED_DOWNSTREAM -- the
    finite F_p cochain / group-cohomology engine is not in this toolbox, so this drawer records what
    the note claims and refuses to publish it as something it computed. The STATUS is what the note
    says; the DISCHARGE is how this drawer knows it; a positive status on a non-computed discharge
    is a phantom green and this refusal is the guard against it."""
    code = "GREEN_RING_X2_REQUIRED"


class EmptyModuleRefusal(EmptyPresentationRefusal):
    """The declared module has dimension zero, or the declared display is empty. The zero module is
    not a small module: on it every rank is 0, every decomposition is the empty sum, and every
    agreement claim this drawer makes between two routes holds vacuously (§7.80). An absent endpoint
    is refused, never reported as a green agreement."""
    code = "GREEN_RING_EMPTY_MODULE"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime (§7.75) --------

class GreenRingIntegrityError(AtlasIntegrityError):
    """A theorem this drawer asserts about ITS OWN OUTPUT failed on well-formed input: the closed
    form (0.4) and the computed Jordan type disagreeing, a Jordan type whose sizes do not sum to the
    dimension, dim H^q by ranks disagreeing with the nonprojective block count, the two
    blind-subspace constructions spanning different subspaces, a constructed projective
    factorization (3.9)-(3.11) not reproducing b_rs, the three depth routes disagreeing, or the
    (5.15) operation ladder failing to be a chain. A RuntimeError outside the ValueError tree: a
    caller's malformed-input handler must not swallow the instrument reading wrong."""
    code = "GREEN_RING_INTEGRITY"


# ---- exact F_p arithmetic (written out; no linear-algebra library, no floats) --------------------

def is_prime(n: Any) -> bool:
    """A PARAMETERIZED PREDICATE (§7.82) a gate can feed a composite directly. Trial division to the
    square root, on integers only.

    RECORDED NEAR-DUPLICATE, not repaired here: `atlas/span_coherence.py:624` carries a PRIVATE
    `_is_prime` with identical semantics, guarding its field-characteristic argument. Two six-line
    trial divisions are not a reader, so this is a flag rather than a lift — but if a third site
    ever needs one, the three belong in one place. This module's copy is public because §7.82 wants
    the predicate feedable, and because `_require_prime` needs it before any module exists."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def _require_prime(p: Any, role: str = "modulus") -> int:
    if not is_prime(p):
        raise PrimeModulusRefusal(
            "the declared modulus is not a prime; the note's scope fixes k = F_p with p prime, and "
            "both the field structure the elimination needs and SS1.3's faithfulness argument fail "
            "otherwise (nonclaim 1: the C_{p^a} formula is NOT proved)",
            role=role, supplied=repr(p))
    if p > MAX_PRIME:
        raise DimensionBudgetRefusal(
            "the declared modulus exceeds the budget", role=role, supplied=p, budget=MAX_PRIME)
    return int(p)


def _mat(rows: Any, p: int, role: str) -> Matrix:
    """Normalize a rectangular integer table into residues mod p, refusing anything ragged or
    non-integral."""
    try:
        raw = tuple(tuple(r) for r in rows)
    except TypeError:
        raise FpModuleRefusal("the supplied table is not a sequence of rows", role=role)
    width = len(raw[0]) if raw else 0
    for i, row in enumerate(raw):
        if len(row) != width:
            raise FpModuleRefusal("the supplied table is ragged", role=role, row=i,
                                  expected=width, supplied=len(row))
        for v in row:
            if not isinstance(v, int) or isinstance(v, bool):
                raise FpModuleRefusal("a table entry is not an integer", role=role, entry=repr(v))
    return tuple(tuple(v % p for v in row) for row in raw)


def _shape(m: Matrix) -> Tuple[int, int]:
    return (len(m), len(m[0]) if m else 0)


def _identity(n: int) -> Matrix:
    return tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))


def _transpose(m: Matrix) -> Matrix:
    rows, cols = _shape(m)
    return tuple(tuple(m[i][j] for i in range(rows)) for j in range(cols))


def _mul(a: Matrix, b: Matrix, p: int) -> Matrix:
    ar, ac = _shape(a)
    br, bc = _shape(b)
    if ac != br:
        raise FpModuleRefusal("a matrix product is not conformable", left=(ar, ac), right=(br, bc))
    bt = _transpose(b)
    return tuple(tuple(sum(a[i][k] * bt[j][k] for k in range(ac)) % p for j in range(bc))
                 for i in range(ar))


def _sub(a: Matrix, b: Matrix, p: int) -> Matrix:
    return tuple(tuple((x - y) % p for x, y in zip(ra, rb)) for ra, rb in zip(a, b))


def _is_zero(m: Matrix) -> bool:
    return all(v == 0 for row in m for v in row)


def _rref(rows: Sequence[Sequence[int]], n_cols: int, p: int) -> Tuple[List[List[int]], Dict[int, int]]:
    """Reduced row echelon form over F_p, with the pivot column -> pivot row map. The one place
    division happens: the inverse of a nonzero residue is pow(x, p-2, p) by Fermat's little theorem
    -- the same identity (4.16) the source's norm receipt rests on."""
    mat = [[v % p for v in row] for row in rows]
    pivot_of: Dict[int, int] = {}
    r = 0
    for c in range(n_cols):
        if r >= len(mat):
            break
        piv = None
        for i in range(r, len(mat)):
            if mat[i][c]:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], p - 2, p)
        mat[r] = [(v * inv) % p for v in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c]:
                f = mat[i][c]
                mat[i] = [(x - f * y) % p for x, y in zip(mat[i], mat[r])]
        pivot_of[c] = r
        r += 1
    return mat, pivot_of


def span_dimension(vectors: Sequence[Sequence[int]], p: int) -> int:
    """The dimension of the F_p-span of a list of vectors -- the drawer's single rank primitive.
    Every rank, kernel dimension, image dimension and membership test below is this function."""
    vecs = [list(v) for v in vectors]
    if not vecs:
        return 0
    width = len(vecs[0])
    for v in vecs:
        if len(v) != width:
            raise FpModuleRefusal("a span was requested over vectors of different lengths",
                                  expected=width, supplied=len(v))
    _mat_rref, pivot_of = _rref(vecs, width, p)
    return len(pivot_of)


def _rank(m: Matrix, p: int) -> int:
    """The rank of a matrix = the dimension of its row span = the dimension of its column span."""
    return span_dimension(m, p)


def _in_span(vectors: Sequence[Sequence[int]], target: Sequence[int], p: int) -> bool:
    """Membership in a span, decided by two rank computations. Used for exactly one question, asked
    twice: is the blind generator b_rs a boundary (odd) / a norm (even)?"""
    base = span_dimension(vectors, p)
    return span_dimension(list(vectors) + [list(target)], p) == base


def _null_space(rows: Sequence[Sequence[int]], n_cols: int, p: int) -> Tuple[Vector, ...]:
    """A basis of the solution space of a homogeneous system, from the RREF's free columns. Used to
    build the DECOMPOSITION-INDEPENDENT blind subspace {F : F t_A = 0 and t_B F = 0} = the image of
    the canonical map (1.2)."""
    mat, pivot_of = _rref(rows, n_cols, p)
    basis: List[Vector] = []
    for free_col in range(n_cols):
        if free_col in pivot_of:
            continue
        vec = [0] * n_cols
        vec[free_col] = 1
        for pc, pr in pivot_of.items():
            vec[pc] = (-mat[pr][free_col]) % p
        basis.append(tuple(vec))
    return tuple(basis)


def _columns_as_vectors(m: Matrix) -> Tuple[Vector, ...]:
    """The columns of a matrix, as vectors -- i.e. a spanning set of its image."""
    return tuple(_transpose(m))


# ---- the declared reduct's first object: a finite F_p[C_p]-module presented by a matrix ----------

@dataclass(frozen=True)
class FpCpModule:
    """A finite-dimensional F_p[C_p]-module, presented by the matrix of t = g - 1 on a declared
    ordered basis (0.1). Build with `block_module`, `block_sum_module`, `mapping_module`,
    `tensor_module` or `fp_cp_module`; do not hand-construct.

    `t` is the action of t and `g` that of the generator, g = 1 + t; `t_power` caches t^i for
    i = 0..p so the Jordan type and the norm N = t^{p-1} (2.12) cost no repeated multiplication.
    `display` is the ordered tuple of Krull-Schmidt block sizes WHEN the module was built from one
    (3.17); it is empty for a raw presented matrix, and the display routes refuse there rather than
    guess a decomposition the caller did not declare."""
    name: str
    p: int
    dim: int
    t: Matrix
    g: Matrix
    norm: Matrix                      # N = t^{p-1} = 1 + g + ... + g^{p-1} (2.12)
    display: Tuple[int, ...]


def _require_dim(n: int, role: str, budget: int = MAX_MODULE_DIM) -> None:
    if n <= 0:
        raise EmptyModuleRefusal(
            "the declared module has dimension zero: the zero module is not a small module, and "
            "every rank, decomposition and two-route agreement below would hold vacuously on it",
            role=role)
    if n > budget:
        raise DimensionBudgetRefusal("the declared dimension exceeds the budget",
                                     role=role, supplied=n, budget=budget)


def fp_cp_module(name: str, p: int, t_action: Any, *,
                 display: Sequence[int] = ()) -> FpCpModule:
    """Build and VALIDATE a module from the matrix of t = g - 1.

    The one load-bearing law is t^p = 0. Over F_p, (1 + t)^p = 1 + t^p, so this is EXACTLY the
    statement that g = 1 + t has order dividing p -- the presentation is a C_p-action or it is not
    one, and the check is an equality of integer matrices, not a tolerance."""
    if not isinstance(name, str) or not name:
        raise FpModuleRefusal("a module name must be a nonempty string", supplied=repr(name))
    prime = _require_prime(p, role=f"module {name}")
    t = _mat(t_action, prime, role=f"module {name} t-action")
    rows, cols = _shape(t)
    if rows != cols:
        raise FpModuleRefusal("the t-action is not a square matrix", role=name,
                              rows=rows, cols=cols)
    _require_dim(rows, role=name)
    powers = [_identity(rows)]
    for _ in range(prime):
        powers.append(_mul(powers[-1], t, prime))
    if not _is_zero(powers[prime]):
        raise FpModuleRefusal(
            "the declared t-action is not nilpotent of exponent p: t^p != 0, which over F_p is "
            "exactly the statement that g = 1 + t does NOT have order dividing p, so the matrix "
            "presents no C_p-action at all",
            role=name, prime=prime, dimension=rows)
    disp = tuple(int(v) for v in display)
    return FpCpModule(name=name, p=prime, dim=rows, t=t, g=_add(_identity(rows), t, prime),
                      norm=powers[prime - 1], display=disp)


def _add(a: Matrix, b: Matrix, p: int) -> Matrix:
    return tuple(tuple((x + y) % p for x, y in zip(ra, rb)) for ra, rb in zip(a, b))


def _scale(a: Matrix, c: int, p: int) -> Matrix:
    return tuple(tuple((c * v) % p for v in row) for row in a)


def _inverse_unipotent(t_action: Matrix, p: int) -> Matrix:
    """(1 + t)^{-1} = 1 - t + t^2 - ... , a FINITE sum because t^p = 0. Exact, and the only inverse
    of a matrix this drawer ever forms."""
    n = _shape(t_action)[0]
    out = _identity(n)
    term = _identity(n)
    for k in range(1, p):
        term = _mul(term, t_action, p)
        out = _add(out, _scale(term, (-1) ** k % p, p), p)
    return out


def block_module(p: int, r: int, name: Optional[str] = None) -> FpCpModule:
    """J_r = R/(t^r) (0.2), on the standard basis {1, t, ..., t^{r-1}} of (3.1). J_1 is trivial and
    J_p = R is the unique indecomposable projective (2.1)."""
    prime = _require_prime(p, role="block modulus")
    if not isinstance(r, int) or isinstance(r, bool) or not (1 <= r <= prime):
        raise BlockIndexRefusal(
            "a block index must satisfy 1 <= r <= p: the indecomposables are exactly J_1..J_p (2.1)",
            supplied=repr(r), prime=prime)
    rows = tuple(tuple(1 if i == j + 1 else 0 for j in range(r)) for i in range(r))
    return fp_cp_module(name or f"J{r}", prime, rows, display=(r,))


def block_sum_module(p: int, multiplicities: Any, name: Optional[str] = None) -> FpCpModule:
    """A Krull-Schmidt display (3.17): the direct sum of J_r with multiplicity a_r.

    `multiplicities` is a mapping r -> a_r, or a sequence aligned to r = 1..p. The DISPLAY is
    recorded on the module because Section 3.5's two blind-image routes are genuinely different
    objects and the display route may only run where a display was declared."""
    prime = _require_prime(p, role="display modulus")
    vector = multiplicity_vector(prime, multiplicities)
    sizes: List[int] = []
    for r in range(1, prime + 1):
        sizes.extend([r] * vector[r - 1])
    if not sizes:
        raise EmptyModuleRefusal(
            "the declared Krull-Schmidt display is empty: an absent endpoint is not an endpoint of "
            "dimension zero, and (3.18)-(3.22) are indexed by the display",
            multiplicities=tuple(vector))
    total = sum(sizes)
    _require_dim(total, role=name or "block sum")
    rows = [[0] * total for _ in range(total)]
    offset = 0
    for size in sizes:
        for i in range(1, size):
            rows[offset + i][offset + i - 1] = 1
        offset += size
    label = name or "+".join(f"J{s}" for s in sizes)
    return fp_cp_module(label, prime, rows, display=tuple(sizes))


def multiplicity_vector(p: int, multiplicities: Any) -> Tuple[int, ...]:
    """A validated (a_1, ..., a_p) from a mapping or an aligned sequence -- (3.17)'s display data."""
    prime = _require_prime(p, role="multiplicity modulus")
    out = [0] * prime
    if isinstance(multiplicities, dict):
        items = multiplicities.items()
    else:
        try:
            seq = tuple(multiplicities)
        except TypeError:
            raise MultiplicityVectorRefusal("the display is neither a mapping nor a sequence",
                                            supplied=repr(type(multiplicities).__name__))
        if len(seq) != prime:
            raise MultiplicityVectorRefusal(
                "an aligned display must give one multiplicity per block index 1..p",
                expected=prime, supplied=len(seq))
        items = tuple((i + 1, v) for i, v in enumerate(seq))
    for r, a in items:
        if not isinstance(r, int) or isinstance(r, bool) or not (1 <= r <= prime):
            raise BlockIndexRefusal("a display names a block index outside 1..p",
                                    supplied=repr(r), prime=prime)
        if not isinstance(a, int) or isinstance(a, bool) or a < 0:
            raise MultiplicityVectorRefusal("a multiplicity is not a nonnegative integer",
                                            block=r, supplied=repr(a))
        out[r - 1] += a
    if not any(out):
        raise EmptyModuleRefusal(
            "every declared multiplicity is zero: this is the ABSENCE of an endpoint, on which "
            "every bilinear rank (3.18)-(3.22) is an empty sum and every agreement is vacuous",
            multiplicities=tuple(out))
    return tuple(out)


def mapping_module(a: FpCpModule, b: FpCpModule, name: Optional[str] = None) -> FpCpModule:
    """Hom_k(A,B) with the DIAGONAL endpoint action (5.1): (g.F) = rho_B(g) F rho_A(g)^{-1}.

    Basis: E_{(i,j)} sends the j-th basis vector of A to the i-th of B, vectorized at index
    i*dim(A) + j. The action's matrix is then the Kronecker form g_B (x) (g_A^{-1})^T, because the
    coefficient of F[k][l] in (g_B F g_A^{-1})[i][j] is g_B[i][k] * g_A^{-1}[l][j]. The t-action is
    that matrix minus the identity -- and `fp_cp_module` re-validates t^p = 0 on it, so a wrong
    Kronecker orientation cannot survive construction."""
    _require_same_prime(a, b)
    dim = a.dim * b.dim
    if dim > MAX_MAPPING_DIM:
        raise DimensionBudgetRefusal(
            "the mapping module exceeds the budget", left=a.dim, right=b.dim,
            supplied=dim, budget=MAX_MAPPING_DIM)
    p = a.p
    ga_inv_t = _transpose(_inverse_unipotent(a.t, p))
    rows: List[List[int]] = []
    for i in range(b.dim):
        for j in range(a.dim):
            row = [0] * dim
            for k in range(b.dim):
                gbik = b.g[i][k]
                if not gbik:
                    continue
                for l in range(a.dim):
                    row[k * a.dim + l] = (row[k * a.dim + l] + gbik * ga_inv_t[j][l]) % p
            rows.append(row)
    action = tuple(tuple(r) for r in rows)
    t_action = _sub(action, _identity(dim), p)
    return fp_cp_module(name or f"Hom({a.name},{b.name})", p, t_action)


def tensor_module(a: FpCpModule, b: FpCpModule, name: Optional[str] = None) -> FpCpModule:
    """A (x)_k B with the diagonal action, g_{A(x)B} = g_A (x) g_B. Present because (2.2) claims
    Hom_k(J_r,J_s) = J_r^v (x) J_s = J_r (x) J_s using the self-duality of every J_r -- a claim this
    drawer CHECKS by comparing Jordan types rather than cites."""
    _require_same_prime(a, b)
    dim = a.dim * b.dim
    if dim > MAX_MAPPING_DIM:
        raise DimensionBudgetRefusal("the tensor module exceeds the budget", left=a.dim,
                                     right=b.dim, supplied=dim, budget=MAX_MAPPING_DIM)
    p = a.p
    rows = tuple(
        tuple(a.g[i][k] * b.g[j][l] % p for k in range(a.dim) for l in range(b.dim))
        for i in range(a.dim) for j in range(b.dim))
    return fp_cp_module(name or f"{a.name}(x){b.name}", p, _sub(rows, _identity(dim), p))


def _require_same_prime(a: FpCpModule, b: FpCpModule) -> None:
    for m in (a, b):
        if not isinstance(m, FpCpModule):
            raise FpModuleRefusal("expected a module built with fp_cp_module(...) or a builder",
                                  supplied=repr(type(m).__name__))
    if a.p != b.p:
        raise PrimeModulusRefusal("the two endpoint modules are over different primes",
                                  left=a.p, right=b.p)


# ---- the COMPUTED route: Jordan type and cohomology by mod-p elimination -------------------------

def jordan_type(module: FpCpModule) -> Tuple[int, ...]:
    """The Krull-Schmidt block sizes of a presented module, in decreasing order, computed from the
    ranks of the powers of t and NOTHING else.

    #{blocks of size >= i} = rank(t^{i-1}) - rank(t^i). This is the wholly independent partner of
    every closed form on this page: it never sees r, s, or nu, only a matrix. A type whose sizes do
    not sum to the dimension is an integrity halt, not a result."""
    _require_module(module, "jordan type")
    p = module.p
    ranks = []
    power = _identity(module.dim)
    for _ in range(p + 1):
        ranks.append(_rank(power, p))
        power = _mul(power, module.t, p)
    at_least = [ranks[i - 1] - ranks[i] for i in range(1, p + 1)]
    sizes: List[int] = []
    for i in range(1, p + 1):
        exactly = at_least[i - 1] - (at_least[i] if i < p else 0)
        sizes.extend([i] * exactly)
    out = tuple(sorted(sizes, reverse=True))
    require(sum(out) == module.dim, GreenRingIntegrityError,
            "a Jordan type accounts for the whole module: the block sizes sum to the dimension",
            f"module {module.name!r} produced a type that does not span its dimension",
            module_name=module.name, block_sizes=out, dimension=module.dim)
    require(all(1 <= size <= p for size in out), GreenRingIntegrityError,
            "every indecomposable summand is one of J_1..J_p (2.1)",
            f"module {module.name!r} produced a block size outside 1..p",
            module_name=module.name, block_sizes=out, prime=p)
    return out


def _require_module(module: Any, role: str) -> FpCpModule:
    if not isinstance(module, FpCpModule):
        raise FpModuleRefusal("expected a module built with fp_cp_module(...) or a builder",
                              role=role, supplied=repr(type(module).__name__))
    return module


def cohomology_ranks(module: FpCpModule) -> Tuple[int, int]:
    """(dim H^odd, dim H^even) of C_p with coefficients in a presented module, for odd degrees >= 1
    and even degrees >= 2, by the periodic resolution (2.12).

    Applying Hom_R(-, M) to ... -> R --N--> R --t--> R -> k gives the complex M --t--> M --N--> M,
    so dim H^odd = dim ker N - rank t and dim H^even = dim ker t - rank N with N = t^{p-1}. A THIRD
    route to nu, through elimination rather than through any decomposition: (2.13)/(2.14) say each
    nonprojective summand contributes exactly one dimension in EVERY positive degree and each
    projective summand contributes zero, so both numbers must equal the count of blocks of size < p.
    The drawer asserts that agreement about its own output."""
    _require_module(module, "cohomology ranks")
    p, n = module.p, module.dim
    rank_t = _rank(module.t, p)
    rank_n = _rank(module.norm, p)
    odd = (n - rank_n) - rank_t
    even = (n - rank_t) - rank_n
    nonprojective = sum(1 for size in jordan_type(module) if size < p)
    require(odd == even == nonprojective, GreenRingIntegrityError,
            "SS2.3 (2.13)/(2.14): every positive cohomology group of C_p has dimension equal to the "
            "number of NONPROJECTIVE Jordan blocks -- the rank route and the block route agree",
            f"module {module.name!r} disagrees between the rank route and the block route",
            module_name=module.name, rank_route_odd=odd, rank_route_even=even,
            block_route=nonprojective, rank_of_t=rank_t, rank_of_norm=rank_n)
    return (odd, even)


# ---- the CLOSED-FORM invariants of Section 0 and Section 3 ---------------------------------------

def _require_pair(p: int, r: int, s: int) -> Tuple[int, int, int]:
    prime = _require_prime(p, role="block pair modulus")
    for name, value in (("r", r), ("s", s)):
        if not isinstance(value, int) or isinstance(value, bool) or not (1 <= value <= prime):
            raise BlockIndexRefusal(
                "a block index must satisfy 1 <= index <= p (2.1): J_0 is the zero module, which is "
                "the absence of a block, and R/(t^r) for r > p is not a module over k[t]/(t^p)",
                index_name=name, supplied=repr(value), prime=prime)
    return (prime, int(r), int(s))


def nu_channel_count(p: int, r: int, s: int) -> int:
    """nu_p(r,s) = min(r, s, p-r, p-s) (0.3)/(13.1) -- the number of NONPROJECTIVE channels in the
    mapping module (2.11), and by (0.5) the dimension of EVERY positive cohomology group
    H^q(C_p; Hom_k(J_r,J_s)).

    Published beside every supported rank on purpose: a supported rank of zero means something
    entirely different at nu = 0 (the pair is projective and the positive theory is empty) from what
    it means at nu > 0 (real channels exist and the blind quotient removed them)."""
    prime, ri, si = _require_pair(p, r, s)
    return min(ri, si, prime - ri, prime - si)


def green_block_decomposition(p: int, r: int, s: int) -> Tuple[int, ...]:
    """(0.4)/(2.8): the Krull-Schmidt block sizes of Hom_k(J_r,J_s), in decreasing order.

    J_p with multiplicity m - nu, plus J_{n-m+2i-1} for i = 1..nu, where m = min(r,s), n = max(r,s).
    THE CLOSED FORM -- the partner `jordan_type(mapping_module(...))` computes the same multiset
    from ranks alone, and the two are required to agree wherever both are affordable."""
    prime, ri, si = _require_pair(p, r, s)
    m, n = min(ri, si), max(ri, si)
    nu = min(ri, si, prime - ri, prime - si)
    sizes = [prime] * (m - nu) + [n - m + 2 * i - 1 for i in range(1, nu + 1)]
    out = tuple(sorted(sizes, reverse=True))
    require(sum(out) == ri * si, GreenRingIntegrityError,
            "(0.4): the displayed decomposition of Hom_k(J_r,J_s) has total dimension r*s",
            "the closed-form decomposition does not account for the mapping module's dimension",
            prime=prime, left_block=ri, right_block=si, block_sizes=out, expected_dim=ri * si)
    return out


def stable_green_product(p: int, r: int, s: int) -> Tuple[int, ...]:
    """(2.11): [J_r][J_s]_st = sum_{i=1..nu} [J_{n-m+2i-1}] -- the NONPROJECTIVE part of the Green
    product, in decreasing order. "Thus nu_p(r,s) counts the nonprojective channels in the mapping
    module." """
    prime, ri, si = _require_pair(p, r, s)
    return tuple(size for size in green_block_decomposition(prime, ri, si) if size < prime)


def wall_form_decomposition(p: int, r: int, s: int) -> Tuple[int, ...]:
    """(2.9)/(2.10): the note's SECOND closed form, split at the projective wall.

    Below and at the wall (r+s <= p+1) the decomposition is sum_{i=1..m} J_{n-m+2i-1}, whose final
    summand is exactly J_p when r+s = p+1; above it (r+s > p+1) it is J_p^{r+s-p} plus
    sum_{i=1..p-n} J_{n-m+2i-1}. "There is no double counting at the wall." Shipped as its own
    route so that (0.4) and (2.9)/(2.10) are checked against each other rather than assumed
    equivalent."""
    prime, ri, si = _require_pair(p, r, s)
    m, n = min(ri, si), max(ri, si)
    if ri + si <= prime + 1:
        sizes = [n - m + 2 * i - 1 for i in range(1, m + 1)]
    else:
        sizes = [prime] * (ri + si - prime) + [n - m + 2 * i - 1 for i in range(1, prime - n + 1)]
    return tuple(sorted(sizes, reverse=True))


def blind_channel_rank_odd(p: int, r: int, s: int) -> int:
    """(0.7): dim Blind^{2q+1}(J_r,J_s) = 1 iff r = s = 1, for q >= 0.

    "Only for r = s = 1 is the diagonal differential zero and the blind generator non-boundary."
    The computed partner solves the boundary equation by elimination and the note's own explicit
    witnesses (3.6)/(3.7) are re-executed beside it."""
    prime, ri, si = _require_pair(p, r, s)
    return 1 if (ri == 1 and si == 1) else 0


def blind_channel_rank_even(p: int, r: int, s: int) -> int:
    """(0.8): dim Blind^{2q}(J_r,J_s) = 1 iff r + s <= p, for q >= 1.

    (3.13): [b_rs] is nonzero stably exactly when r + s <= p, because a composite through a
    projective sends 1 into t^{p-r}J_s and can equal t^{s-1} only if p - r <= s - 1 (3.12)."""
    prime, ri, si = _require_pair(p, r, s)
    return 1 if ri + si <= prime else 0


def ts_rank_odd(p: int, r: int, s: int) -> int:
    """(0.10)/(13.2): dim TS^{2q+1}_{C_p}(J_r,J_s) = nu_p(r,s) - [r = s = 1].

    TS is the note's endpoint-relative TRANSPORT-SUPPORTED quotient (0.9), the cokernel of the map
    induced on cohomology by the canonical blind channel (1.2) -- the [B-70/87] sense of the word,
    declared in this module's header."""
    prime, ri, si = _require_pair(p, r, s)
    return nu_channel_count(prime, ri, si) - blind_channel_rank_odd(prime, ri, si)


def ts_rank_even(p: int, r: int, s: int) -> int:
    """(0.11) first line: dim TS^{2q}_{C_p}(J_r,J_s) = nu_p(r,s) - [r + s <= p], for q >= 1. Its
    closed form is `block_square_depth`, and the two are required to agree at every lattice point."""
    prime, ri, si = _require_pair(p, r, s)
    return nu_channel_count(prime, ri, si) - blind_channel_rank_even(prime, ri, si)


def block_square_depth(p: int, r: int, s: int) -> int:
    """THE HEADLINE COMPUTABLE (0.11) second line / (3.16) / (13.3):

        dim TS^{2q}(J_r,J_s) = min(r-1, s-1, p-r, p-s).

    Section 3.6: "the even supported-curvature rank is the distance to the four walls r = 1, s = 1,
    r = p, s = p" -- the discrete depth of the lattice point (r,s) inside the nontrivial
    nonprojective block square. Named `block_square_depth` and not `depth` because the toolbox
    already uses that word for a shortest bad word (`atlas/safety_kernel.py`) and for a monomial
    horizon (`atlas/pair_ideals.py`); named without `curvature` because the toolbox already uses
    THAT word for a Hessian spectrum."""
    prime, ri, si = _require_pair(p, r, s)
    return min(ri - 1, si - 1, prime - ri, prime - si)


def nested_rectangle_depth(p: int, r: int, s: int) -> int:
    """(3.27): the SAME number assembled from nested discrete rectangles,

        min(r-1, s-1, p-r, p-s) = sum_{d >= 1} [ d+1 <= r,s <= p-d ].

    "Thus the supported rank is literally assembled from nested discrete rectangles ... the finite,
    discrete analogue of accumulating area by slices" (SS11.1). A third route to the depth, and the
    one that makes (3.25)/(3.26)'s superlevel description a computation rather than a picture."""
    prime, ri, si = _require_pair(p, r, s)
    return sum(1 for d in range(1, prime + 1)
               if d + 1 <= ri <= prime - d and d + 1 <= si <= prime - d)


def depth_superlevel_set(p: int, d: int) -> Tuple[Tuple[int, int], ...]:
    """(3.25)/(3.26): {(r,s) : dim TS^{2q}(J_r,J_s) >= d}, enumerated over the whole lattice square
    (3.23). The note says it "is exactly the smaller lattice rectangle d+1 <= r,s <= p-d"; this
    returns the enumeration and `_rectangle_points` returns the rectangle, so the claim is an
    equality of two computed sets."""
    prime = _require_prime(p, role="superlevel modulus")
    if not isinstance(d, int) or isinstance(d, bool) or d < 0:
        raise DesignRankRefusal("a superlevel index must be a nonnegative integer", supplied=repr(d))
    return tuple((r, s) for r in range(1, prime + 1) for s in range(1, prime + 1)
                 if block_square_depth(prime, r, s) >= d)


def _rectangle_points(p: int, d: int) -> Tuple[Tuple[int, int], ...]:
    return tuple((r, s) for r in range(d + 1, p - d + 1) for s in range(d + 1, p - d + 1))


def supports_positive_even(p: int, r: int, s: int) -> bool:
    """(0.12): a block pair supports positive even supported curvature exactly when
    2 <= r,s <= p-1. Shipped as a PARAMETERIZED PREDICATE (§7.82) so a gate can feed the wall cases
    directly instead of reading a threshold off a number."""
    prime, ri, si = _require_pair(p, r, s)
    return 2 <= ri <= prime - 1 and 2 <= si <= prime - 1


# ---- Section 3: the transport-blind channel, built and measured ----------------------------------

def _vec(matrix_map: Matrix, a_dim: int) -> Vector:
    """A B-by-A matrix, vectorized at index i*a_dim + j -- the basis `mapping_module` declares."""
    return tuple(v for row in matrix_map for v in row)


def blind_channel_generator(p: int, r: int, s: int) -> Matrix:
    """(3.3): the head-to-socle map b_rs, with b_rs(1) = t^{s-1} and b_rs(t^i) = 0 for i >= 1, as an
    s-by-r matrix on the standard bases (3.1).

    This one map is the whole blind line (0.6): (J_r)_G is one-dimensional spanned by the class of
    1, (J_s)^G is one-dimensional spanned by t^{s-1} (3.2), so Hom((J_r)_G,(J_s)^G) is a line and
    b_rs generates it. It "consists exactly of maps that forget all nontrivial transport before
    producing an invariant output" (SS1.1)."""
    prime, ri, si = _require_pair(p, r, s)
    return tuple(tuple(1 if (i == si - 1 and j == 0) else 0 for j in range(ri))
                 for i in range(si))


def blind_boundary_witness(p: int, r: int, s: int) -> Optional[Matrix]:
    """SS3.2's EXPLICIT solutions of the boundary equation, transcribed and returned so a consumer
    can re-execute them: (3.6) F(t) = -t^{s-1} with F zero elsewhere when r >= 2, and (3.7)
    F(1) = t^{s-2} when r = 1 and s >= 2. None exactly at r = s = 1, where "the diagonal
    differential is zero and the blind generator non-boundary".

    The relation to this module's t-action is exact and worth stating: (3.5) gives
    (theta-1)(F)(1+t) = dF = t_B F - F t_A, and b_rs(1+t) = b_rs, so a solution of dF = b_rs is
    equally a solution of t_M(F) = b_rs, which is what the drawer checks."""
    prime, ri, si = _require_pair(p, r, s)
    out = [[0] * ri for _ in range(si)]
    if ri >= 2:
        out[si - 1][1] = prime - 1                  # (3.6): F(t) = -t^{s-1}
    elif si >= 2:
        out[si - 2][0] = 1                          # (3.7): F(1) = t^{s-2}
    else:
        return None                                 # r = s = 1
    return tuple(tuple(row) for row in out)


def projective_factorization(p: int, r: int, s: int) -> Optional[Tuple[Matrix, Matrix]]:
    """(3.9)-(3.11): the explicit factorization of b_rs through the projective J_p, available
    exactly when r + s >= p + 1.

    u : J_r -> J_p with u(1) = t^{p-r}, v : J_p -> J_s with v(1) = t^{r+s-p-1}; then
    v(u(1)) = t^{p-r} t^{r+s-p-1} = t^{s-1}, so vu = b_rs. Both are built as R-MODULE maps (each
    basis vector t^i goes to t^{exponent+i}, truncated at the target's socle) and the drawer
    verifies R-linearity and vu = b_rs before returning them: a factorization that does not
    reproduce b_rs is an integrity halt, not a near miss."""
    prime, ri, si = _require_pair(p, r, s)
    if ri + si < prime + 1:
        return None
    u = [[0] * ri for _ in range(prime)]
    for i in range(ri):
        u[prime - ri + i][i] = 1
    v = [[0] * prime for _ in range(si)]
    for i in range(prime):
        target = ri + si - prime - 1 + i
        if target < si:
            v[target][i] = 1
    u_mat = tuple(tuple(row) for row in u)
    v_mat = tuple(tuple(row) for row in v)
    j_r, j_p, j_s = block_module(prime, ri), block_module(prime, prime), block_module(prime, si)
    require(_mul(j_p.t, u_mat, prime) == _mul(u_mat, j_r.t, prime), GreenRingIntegrityError,
            "(3.9): the constructed map u : J_r -> J_p is a map of R-modules",
            "the constructed u does not commute with t", prime=prime, left_block=ri, right_block=si)
    require(_mul(j_s.t, v_mat, prime) == _mul(v_mat, j_p.t, prime), GreenRingIntegrityError,
            "(3.10): the constructed map v : J_p -> J_s is a map of R-modules",
            "the constructed v does not commute with t", prime=prime, left_block=ri, right_block=si)
    require(_mul(v_mat, u_mat, prime) == blind_channel_generator(prime, ri, si),
            GreenRingIntegrityError,
            "(3.11): the constructed factorization reproduces the blind generator, v u = b_rs",
            "the constructed projective factorization does not equal b_rs",
            prime=prime, left_block=ri, right_block=si,
            composite=_mul(v_mat, u_mat, prime),
            generator=blind_channel_generator(prime, ri, si))
    return (u_mat, v_mat)


@dataclass(frozen=True)
class BlindChannelReport:
    """Section 3 for one block pair, with every closed form beside its computed partner.

    `odd_closed` / `even_closed` are (0.7)/(0.8); `odd_computed` / `even_computed` solve the
    membership questions [b_rs] in im(t_M) and [b_rs] in im(N_M) by mod-p elimination on the built
    mapping module. `boundary_witness_holds` re-executes (3.6)/(3.7); `factorization_holds`
    constructs (3.9)-(3.11). `agree` is published as a field AND asserted as an invariant: this
    drawer's whole claim about Section 3 is that the two routes cannot part company."""
    prime: int
    left_block: int
    right_block: int
    nu: int
    odd_closed: int
    odd_computed: int
    even_closed: int
    even_computed: int
    boundary_witness_holds: Optional[bool]     # None exactly at r = s = 1, where none exists
    factorization_holds: Optional[bool]        # None below the wall, where none exists
    agree: bool


def blind_channel_report(p: int, r: int, s: int) -> BlindChannelReport:
    """Measure the blind channel for one block pair by BOTH routes.

    Computed odd rank: b_rs generates a trivial-action line, so its class in H^odd = ker N / im t is
    zero exactly when b_rs lies in im(t_M) -- a single span-membership test. Computed even rank:
    likewise in H^even = ker t / im N, zero exactly when b_rs lies in im(N_M), and the image of the
    norm on Hom_k(A,B) is precisely the maps factoring through a projective, which is why (3.13)'s
    stable statement and this linear-algebra statement are the same statement."""
    prime, ri, si = _require_pair(p, r, s)
    j_r, j_s = block_module(prime, ri), block_module(prime, si)
    hom = mapping_module(j_r, j_s)
    b_vec = _vec(blind_channel_generator(prime, ri, si), ri)

    require(all(v == 0 for v in _matvec(hom.t, b_vec, prime)), GreenRingIntegrityError,
            "(3.3): the head-to-socle generator is an invariant of the diagonal action -- it is an "
            "R-module map J_r -> J_s, so t_M kills it",
            "the constructed blind generator is not invariant",
            prime=prime, left_block=ri, right_block=si)

    image_t = _columns_as_vectors(hom.t)
    image_n = _columns_as_vectors(hom.norm)
    odd_computed = 0 if _in_span(image_t, b_vec, prime) else 1
    even_computed = 0 if _in_span(image_n, b_vec, prime) else 1

    witness = blind_boundary_witness(prime, ri, si)
    if witness is None:
        witness_holds = None
    else:
        witness_holds = _matvec(hom.t, _vec(witness, ri), prime) == b_vec

    factored = projective_factorization(prime, ri, si)
    factorization_holds = None if factored is None else True

    odd_closed = blind_channel_rank_odd(prime, ri, si)
    even_closed = blind_channel_rank_even(prime, ri, si)
    agree = (odd_closed == odd_computed and even_closed == even_computed)
    require(agree, GreenRingIntegrityError,
            "(0.7)/(0.8): the closed blind ranks and the computed membership of b_rs in im(t) and "
            "im(N) are two routes to one number",
            "the closed and computed blind ranks disagree",
            prime=prime, left_block=ri, right_block=si, closed_odd=odd_closed,
            computed_odd=odd_computed, closed_even=even_closed, computed_even=even_computed)
    require(witness_holds is not False, GreenRingIntegrityError,
            "SS3.2 (3.6)/(3.7): the note's explicit cochain solves t_M(F) = b_rs wherever it exists",
            "the transcribed boundary witness does not solve the boundary equation",
            prime=prime, left_block=ri, right_block=si)
    require((factored is None) == (ri + si <= prime), GreenRingIntegrityError,
            "(3.12)/(3.13): a projective factorization of b_rs exists exactly when r + s >= p + 1",
            "the projective factorization's existence disagrees with the wall condition",
            prime=prime, left_block=ri, right_block=si, factorization_built=factored is not None)
    return BlindChannelReport(
        prime=prime, left_block=ri, right_block=si, nu=nu_channel_count(prime, ri, si),
        odd_closed=odd_closed, odd_computed=odd_computed, even_closed=even_closed,
        even_computed=even_computed, boundary_witness_holds=witness_holds,
        factorization_holds=factorization_holds, agree=agree)


def _matvec(m: Matrix, v: Sequence[int], p: int) -> Vector:
    rows, cols = _shape(m)
    return tuple(sum(m[i][k] * v[k] for k in range(cols)) % p for i in range(rows))


# ---- the depth, tied across three routes ---------------------------------------------------------

@dataclass(frozen=True)
class DepthReport:
    """The depth of one lattice point by every route this drawer has, plus the context a consumer
    needs to read a zero correctly.

    `closed` is (3.16); `subtracted` is (0.11)'s first line computed from the measured nu and the
    measured even blind rank; `nested` is (3.27). `nu` and `projective_pair` ride beside them
    because a depth of zero at nu = 0 (a projective endpoint: nothing positive exists at all) and a
    depth of zero at nu > 0 (real channels, all of them blind) are different facts, and the note's
    RED_PROJECTIVE and RED_TRIVIAL_PAIR controls are exactly those two."""
    prime: int
    left_block: int
    right_block: int
    nu: int
    closed: int
    subtracted: int
    nested: int
    odd_rank: int
    projective_pair: bool
    supports_positive: bool
    agree: bool


def depth_report(p: int, r: int, s: int, *, computed: bool = True) -> DepthReport:
    """THE FOUNDING TIE of this drawer: the closed-form depth against a route that never sees the
    formula.

    With `computed=True` the subtracted route takes nu from `cohomology_ranks` of the BUILT mapping
    module (elimination on a matrix) and the even blind rank from `blind_channel_report`'s span
    membership (elimination again); the closed route is (3.16) and the nested route is (3.27).
    Three numbers, three derivations, one required answer. With `computed=False` only the two
    closed routes run, for sweeps over primes whose mapping modules exceed the elimination budget."""
    prime, ri, si = _require_pair(p, r, s)
    closed = block_square_depth(prime, ri, si)
    nested = nested_rectangle_depth(prime, ri, si)
    if computed:
        report = blind_channel_report(prime, ri, si)
        hom = mapping_module(block_module(prime, ri), block_module(prime, si))
        nu_measured, nu_even = cohomology_ranks(hom)
        subtracted = nu_even - report.even_computed
        odd_rank = nu_measured - report.odd_computed
        require(nu_measured == nu_channel_count(prime, ri, si), GreenRingIntegrityError,
                "(0.5): dim H^q(C_p; Hom_k(J_r,J_s)) computed from the built module equals "
                "nu_p(r,s) = min(r,s,p-r,p-s)",
                "the measured cohomology rank disagrees with the closed nu",
                prime=prime, left_block=ri, right_block=si, measured=nu_measured,
                closed_nu=nu_channel_count(prime, ri, si))
    else:
        subtracted = ts_rank_even(prime, ri, si)
        odd_rank = ts_rank_odd(prime, ri, si)
    agree = (closed == subtracted == nested)
    require(agree, GreenRingIntegrityError,
            "(0.11)/(3.16)/(3.27): the closed depth, the subtracted depth (nu minus the even blind "
            "rank) and the nested-rectangle sum are three routes to ONE number",
            "the three depth routes disagree",
            prime=prime, left_block=ri, right_block=si, closed_route=closed,
            subtracted_route=subtracted, nested_route=nested)
    return DepthReport(
        prime=prime, left_block=ri, right_block=si, nu=nu_channel_count(prime, ri, si),
        closed=closed, subtracted=subtracted, nested=nested, odd_rank=odd_rank,
        projective_pair=(ri == prime or si == prime),
        supports_positive=supports_positive_even(prime, ri, si), agree=agree)


# ---- Section 3.28 / Section 11.2: the projective wall, regularized --------------------------------

# The two ways a lattice point ON the wall r+s = p can step to r+s = p+1. (3.28) names the step
# without naming which index moves, and the two are NOT interchangeable -- see `wall_asymmetry`.
WALL_STEP_MAJOR = "MAJOR"     # increment max(r,s): the step whose mechanism (3.28) describes
WALL_STEP_MINOR = "MINOR"     # increment min(r,s): the same wall, a different phase transition
WALL_STEPS: Tuple[str, ...] = (WALL_STEP_MAJOR, WALL_STEP_MINOR)


@dataclass(frozen=True)
class WallStep:
    """One crossing of the projective wall (3.28), r+s = p -> r+s = p+1, with all three deltas
    MEASURED rather than asserted.

    The note's claim (SS3.28, restated at SS11.2) is that the first two deltas are both -1 and the
    third is 0: "one nonprojective Green summand becomes projective, so total even cohomology drops
    by one. At exactly the same step, the blind head-to-socle class becomes projective-factorable,
    so the blind-image rank also drops by one. Their difference, the supported even rank, does not
    jump."

    `kind` records WHICH index moved, because the measurement says the claim distinguishes them:
    MAJOR steps (incrementing the larger index) satisfy it exactly and the drawer asserts that;
    MINOR steps (incrementing the smaller one) do not, and the drawer publishes them instead. See
    `wall_asymmetry` for the measured statement."""
    prime: int
    kind: str
    below: Tuple[int, int]
    above: Tuple[int, int]
    delta_total: int          # change in nu = dim H^even
    delta_blind: int          # change in the even blind rank
    delta_depth: int          # change in the supported even rank
    claim_holds: bool         # (-1, -1, 0)
    first_projective_summand: bool   # (2.9): the final summand at r+s = p+1 is J_p


def _wall_step(p: int, below: Tuple[int, int], above: Tuple[int, int], kind: str,
               computed: bool) -> WallStep:
    lo = depth_report(p, below[0], below[1], computed=computed)
    hi = depth_report(p, above[0], above[1], computed=computed)
    d_total = hi.nu - lo.nu
    d_blind = (blind_channel_rank_even(p, above[0], above[1])
               - blind_channel_rank_even(p, below[0], below[1]))
    d_depth = hi.closed - lo.closed
    return WallStep(
        prime=p, kind=kind, below=below, above=above, delta_total=d_total, delta_blind=d_blind,
        delta_depth=d_depth, claim_holds=(d_total == -1 and d_blind == -1 and d_depth == 0),
        first_projective_summand=(p in wall_form_decomposition(p, above[0], above[1])))


def projective_wall_census(p: int, *, computed: bool = True) -> Tuple[WallStep, ...]:
    """Every MAJOR crossing of the wall at a given prime, one per point of the wall r+s = p.

    SS11.2: "endpoint-relative support is not merely subtracting uninteresting classes; it produces
    the invariant whose phase diagram ignores a compensating presentation transition." That is a
    claim about two independent drops cancelling, and this census measures both drops separately
    instead of measuring their difference. Every row is required to satisfy (3.28) exactly."""
    prime = _require_prime(p, role="wall census modulus")
    steps: List[WallStep] = []
    for r in range(1, prime):
        s = prime - r
        above = (r, s + 1) if s >= r else (r + 1, s)
        steps.append(_wall_step(prime, (r, s), above, WALL_STEP_MAJOR, computed))
    for step in steps:
        require(step.claim_holds, GreenRingIntegrityError,
                "(3.28): crossing r+s = p to r+s = p+1 by incrementing the LARGER block index "
                "drops the total rank by one AND the blind rank by one, so the SUPPORTED rank does "
                "not jump",
                "a major wall crossing moved the supported rank",
                prime=step.prime, below_pair=step.below, above_pair=step.above,
                total_delta=step.delta_total, blind_delta=step.delta_blind,
                depth_delta=step.delta_depth)
    return tuple(steps)


def wall_asymmetry(p: int, *, computed: bool = True) -> Tuple[WallStep, ...]:
    """The MINOR crossings of the same wall -- a MEASURED finding about (3.28), published rather
    than asserted.

    (3.28) names the transition "r+s = p -> r+s = p+1" without naming which of the two indices
    moves, and SS11.2 restates it as a general statement about the supported invariant's phase
    diagram. Exhaustive measurement at every prime in scope says the two steps are NOT
    interchangeable. Incrementing the LARGER index gives the note's (-1, -1, 0) exactly.
    Incrementing the SMALLER index gives (0, -1, +1): a nonprojective summand does NOT become
    projective (the mapping module grows and a J_p is ADDED beside the same number of nonprojective
    channels), the blind class becomes projective-factorable just the same, and the supported rank
    therefore RISES by one.

    So the mechanism sentence -- "one nonprojective Green summand becomes projective" -- is the
    precise hypothesis, and the conclusion "their difference does not jump" holds exactly where that
    hypothesis does. The cancellation is real and the drawer certifies it on the major step; what
    is NOT true is that every crossing of the wall leaves the supported rank fixed. This function
    exists so a consumer reading SS3.28 as a statement about the wall AS A SET is corrected by a
    computation instead of by a caveat."""
    prime = _require_prime(p, role="wall census modulus")
    steps: List[WallStep] = []
    for r in range(1, prime):
        s = prime - r
        above = (r, s + 1) if s < r else (r + 1, s)
        if above == ((r, s + 1) if s >= r else (r + 1, s)):
            continue                      # r = s: the two steps coincide, already a MAJOR row
        steps.append(_wall_step(prime, (r, s), above, WALL_STEP_MINOR, computed))
    return tuple(steps)


# ---- Section 3.5: the additive classifier on arbitrary finite endpoint modules --------------------

def blind_subspace_intrinsic(a: FpCpModule, b: FpCpModule) -> Tuple[Vector, ...]:
    """A basis of the blind subspace, computed WITHOUT any Krull-Schmidt display -- the
    decomposition-independent image of the canonical map (1.2).

    A k-linear F factors through A_G = A/I_G A exactly when F t_A = 0, and lands inside B^G exactly
    when t_B F = 0. So the blind subspace is the solution space of one homogeneous linear system,
    and a basis of it comes from the null space. Section 3.5 insists on this distinction in its own
    words: "The chosen block display calculates these dimensions. The subspace Blind^q_G(A,B) itself
    is the decomposition-independent image of the canonical map (1.2)." """
    _require_same_prime(a, b)
    p, dim = a.p, a.dim * b.dim
    if dim > MAX_MAPPING_DIM:
        raise DimensionBudgetRefusal("the blind subspace system exceeds the budget",
                                     supplied=dim, budget=MAX_MAPPING_DIM)
    equations: List[List[int]] = []
    for i in range(b.dim):                       # F t_A = 0
        for j in range(a.dim):
            row = [0] * dim
            for k in range(a.dim):
                row[i * a.dim + k] = a.t[k][j] % p
            equations.append(row)
    for i in range(b.dim):                       # t_B F = 0
        for j in range(a.dim):
            row = [0] * dim
            for k in range(b.dim):
                row[k * a.dim + j] = (row[k * a.dim + j] + b.t[i][k]) % p
            equations.append(row)
    return _null_space(equations, dim, p)


def blind_subspace_display(a: FpCpModule, b: FpCpModule) -> Tuple[Vector, ...]:
    """The SAME subspace from the chosen block displays (3.17): one head-to-socle map (3.3) per
    ordered pair of summands, "a direct sum of the block maps (3.3)".

    Refuses on a module with no declared display -- a raw presented matrix has no chosen
    Krull-Schmidt display, and guessing one would silently answer a different question than the one
    asked."""
    _require_same_prime(a, b)
    for module in (a, b):
        if not module.display:
            raise KrullSchmidtDisplayRefusal(
                "the display route needs a DECLARED Krull-Schmidt display (3.17); this module was "
                "presented as a raw matrix, and SS3.5 keeps the display route and the intrinsic "
                "route apart on purpose",
                module_name=module.name, dimension=module.dim)
    p = a.p
    a_heads: List[int] = []
    offset = 0
    for size in a.display:
        a_heads.append(offset)                   # the head 1 of that summand
        offset += size
    b_socles: List[int] = []
    offset = 0
    for size in b.display:
        b_socles.append(offset + size - 1)       # the socle t^{s-1} of that summand
        offset += size
    basis: List[Vector] = []
    for socle in b_socles:
        for head in a_heads:
            vec = [0] * (a.dim * b.dim)
            vec[socle * a.dim + head] = 1
            basis.append(tuple(vec))
    return tuple(basis)


@dataclass(frozen=True)
class AdditiveClassifierReport:
    """(3.18)-(3.22) for a pair of displays, closed forms beside a fully computed route.

    The computed route builds Hom_k(A,B) as ONE matrix and measures: the total ranks from
    `cohomology_ranks`, and each blind image as (span of the blind subspace together with the
    relevant image) minus (that image) -- for even, im(N_M); for odd, im(t_M). The blind subspace
    enters twice, once from each construction, and the two are required to span the same space."""
    prime: int
    left_display: Tuple[int, ...]
    right_display: Tuple[int, ...]
    total_closed: int
    total_computed: int
    blind_odd_closed: int
    blind_odd_computed: int
    blind_even_closed: int
    blind_even_computed: int
    ts_odd_closed: int
    ts_odd_computed: int
    ts_even_closed: int
    ts_even_computed: int
    blind_routes_agree: bool
    agree: bool


def additive_classifier(p: int, left: Any, right: Any) -> AdditiveClassifierReport:
    """Section 3.5's classifier for arbitrary finite endpoint modules, both ways.

    Closed: (3.18) dim H^q = sum a_r b_s nu_p(r,s); (3.19) dim Blind^odd = a_1 b_1; (3.20)
    dim Blind^even = sum_{r+s<=p} a_r b_s; (3.21)/(3.22) the supported ranks. "Mapping modules and
    their cohomology split blockwise", which is exactly why a bilinear sum is available -- and
    exactly what the computed route tests, since it builds the whole mapping module at once and
    never splits it."""
    prime = _require_prime(p, role="additive classifier modulus")
    a_vec = multiplicity_vector(prime, left)
    b_vec = multiplicity_vector(prime, right)
    total_closed = sum(a_vec[r - 1] * b_vec[s - 1] * nu_channel_count(prime, r, s)
                       for r in range(1, prime + 1) for s in range(1, prime + 1))
    blind_odd_closed = a_vec[0] * b_vec[0]
    blind_even_closed = sum(a_vec[r - 1] * b_vec[s - 1]
                            for r in range(1, prime + 1) for s in range(1, prime + 1)
                            if r + s <= prime)
    ts_odd_closed = sum(a_vec[r - 1] * b_vec[s - 1] * ts_rank_odd(prime, r, s)
                        for r in range(1, prime + 1) for s in range(1, prime + 1))
    ts_even_closed = sum(a_vec[r - 1] * b_vec[s - 1] * block_square_depth(prime, r, s)
                         for r in range(1, prime + 1) for s in range(1, prime + 1))

    a_mod = block_sum_module(prime, a_vec, name="A")
    b_mod = block_sum_module(prime, b_vec, name="B")
    hom = mapping_module(a_mod, b_mod, name="Hom(A,B)")
    total_odd, total_even = cohomology_ranks(hom)

    intrinsic = blind_subspace_intrinsic(a_mod, b_mod)
    display = blind_subspace_display(a_mod, b_mod)
    joint = span_dimension(list(intrinsic) + list(display), prime)
    blind_routes_agree = (span_dimension(intrinsic, prime) == span_dimension(display, prime) == joint
                          == len(a_mod.display) * len(b_mod.display))
    require(blind_routes_agree, GreenRingIntegrityError,
            "SS3.5: the decomposition-independent blind subspace (the image of (1.2)) and the chosen "
            "display's direct sum of head-to-socle maps (3.3) span the SAME subspace, of dimension "
            "(number of A-summands) times (number of B-summands)",
            "the two blind-subspace constructions disagree",
            prime=prime, intrinsic_dim=span_dimension(intrinsic, prime),
            display_dim=span_dimension(display, prime), joint_dim=joint,
            expected_dim=len(a_mod.display) * len(b_mod.display))

    image_t = _columns_as_vectors(hom.t)
    image_n = _columns_as_vectors(hom.norm)
    base_t = span_dimension(image_t, prime)
    base_n = span_dimension(image_n, prime)
    blind_odd_computed = span_dimension(list(image_t) + list(intrinsic), prime) - base_t
    blind_even_computed = span_dimension(list(image_n) + list(intrinsic), prime) - base_n

    agree = (total_closed == total_odd == total_even
             and blind_odd_closed == blind_odd_computed
             and blind_even_closed == blind_even_computed
             and ts_odd_closed == total_odd - blind_odd_computed
             and ts_even_closed == total_even - blind_even_computed)
    require(agree, GreenRingIntegrityError,
            "(3.18)-(3.22): the bilinear closed forms and the fully computed mapping module agree "
            "on the total rank, both blind image ranks and both supported ranks",
            "the additive classifier's closed and computed routes disagree",
            prime=prime, left_display=a_vec, right_display=b_vec,
            closed_total=total_closed, computed_total=(total_odd, total_even),
            closed_blind=(blind_odd_closed, blind_even_closed),
            computed_blind=(blind_odd_computed, blind_even_computed))
    return AdditiveClassifierReport(
        prime=prime, left_display=a_mod.display, right_display=b_mod.display,
        total_closed=total_closed, total_computed=total_even,
        blind_odd_closed=blind_odd_closed, blind_odd_computed=blind_odd_computed,
        blind_even_closed=blind_even_closed, blind_even_computed=blind_even_computed,
        ts_odd_closed=ts_odd_closed, ts_odd_computed=total_odd - blind_odd_computed,
        ts_even_closed=ts_even_closed, ts_even_computed=total_even - blind_even_computed,
        blind_routes_agree=blind_routes_agree, agree=agree)


def effective_action_verdict(p: int, left: Any, right: Any) -> Tuple[str, int]:
    """SS1.3's effective-action convention as a semantic verdict plus the order of the joint endpoint
    action's image.

    "For C_p, any nonidentity representation of the generator is faithful because p is prime. Thus
    the prime-cyclic block packet is effective as soon as at least one endpoint contains a block J_r
    with r >= 2." So the image order is 1 or p and never between -- the drawer publishes it, so that
    a consumer reading ACTION_TRIVIAL knows the positive classes it would otherwise report are
    "stabilizer-supported ghosts"."""
    prime = _require_prime(p, role="effective action modulus")
    a_vec = multiplicity_vector(prime, left)
    b_vec = multiplicity_vector(prime, right)
    nontrivial = any(a_vec[r - 1] or b_vec[r - 1] for r in range(2, prime + 1))
    return (ACTION_EFFECTIVE, prime) if nontrivial else (ACTION_TRIVIAL, 1)


# ---- Section 5.2 / 5.3: the operation-preservation ladder ----------------------------------------

def _require_r_linear(module: FpCpModule, m: Matrix, role: str) -> Matrix:
    mat = _mat(m, module.p, role=role)
    rows, cols = _shape(mat)
    if (rows, cols) != (module.dim, module.dim):
        raise EndomorphismRefusal("an endpoint operation must be a square matrix of the module's "
                                  "dimension", role=role, expected=module.dim, supplied=(rows, cols))
    if _mul(module.t, mat, module.p) != _mul(mat, module.t, module.p):
        raise EndomorphismRefusal(
            "the supplied endpoint operation is not R-linear: it does not commute with t, so it is "
            "not an element of End_kG (SS5.2's hypothesis) and (5.6)-(5.13) do not speak about it",
            role=role, module_name=module.name)
    return mat


@dataclass(frozen=True)
class OperationVerdict:
    """(5.15)'s hierarchy for one triple (mu, P, Q), as a value in this drawer's own codomain.

    `status` is the FIRST rung that holds, reading down (5.6) -> (5.7) -> (5.13). The three booleans
    are published beside it because the note's point is that they are DIFFERENT conditions:
    "Preserving only the image kappa-bar in TS^2_G(A,B) is a genuinely weaker condition when the
    blind image is nonzero" (0.18/SS5.3). `blind_image_rank` is published for the same reason -- at
    rank 0 the last two rungs COLLAPSE, which is precisely why "the C_3/J_2 plant did not reveal the
    last step"."""
    status: str
    strict_holds: bool
    class_holds: bool
    ts_holds: bool
    blind_image_rank: int
    defect_is_zero: bool


def operation_verdict(a: FpCpModule, b: FpCpModule, mu: Any, p_op: Any, q_op: Any
                      ) -> OperationVerdict:
    """Where a pair of endpoint operations sits on (5.15)'s ladder.

    mu represents a class in H^even = ker(t_M)/im(N_M) = stable Hom (3.8)/(5.2); P and Q are
    R-linear endpoint operations. The defect is Q mu - mu P. Strict preservation (5.6) is defect = 0
    on the nose; class preservation (5.7) is defect in im(N_M); supported preservation (5.13) is
    defect in im(N_M) + Blind. The ladder is a CHAIN by construction and the drawer asserts that
    about its own output -- a strict pass that failed the class test would be the instrument reading
    wrong."""
    _require_same_prime(a, b)
    prime = a.p
    mu_mat = _mat(mu, prime, role="curvature representative")
    if _shape(mu_mat) != (b.dim, a.dim):
        raise EndomorphismRefusal("the representative is not a B-by-A matrix",
                                  expected=(b.dim, a.dim), supplied=_shape(mu_mat))
    if _mul(b.t, mu_mat, prime) != _mul(mu_mat, a.t, prime):
        raise EndomorphismRefusal(
            "the supplied representative is not a map of R-modules: (5.2) identifies a positive "
            "even class with a STABLE MAP, and a merely k-linear table represents no such class",
            role="curvature representative")
    p_mat = _require_r_linear(a, p_op, "source operation P")
    q_mat = _require_r_linear(b, q_op, "target operation Q")

    hom = mapping_module(a, b)
    defect = _sub(_mul(q_mat, mu_mat, prime), _mul(mu_mat, p_mat, prime), prime)
    defect_vec = _vec(defect, a.dim)
    image_n = list(_columns_as_vectors(hom.norm))
    blind = list(blind_subspace_intrinsic(a, b))
    base_n = span_dimension(image_n, prime)
    blind_rank = span_dimension(image_n + blind, prime) - base_n

    strict = _is_zero(defect)
    class_holds = _in_span(image_n, defect_vec, prime)
    ts_holds = _in_span(image_n + blind, defect_vec, prime)
    require(not strict or class_holds, GreenRingIntegrityError,
            "(5.15): the operation ladder is a CHAIN -- strict representative preservation implies "
            "cohomology-class preservation",
            "a strict pass failed the class test", left_module=a.name, right_module=b.name)
    require(not class_holds or ts_holds, GreenRingIntegrityError,
            "(5.15): the operation ladder is a CHAIN -- class preservation implies supported-class "
            "preservation",
            "a class pass failed the supported test", left_module=a.name, right_module=b.name)
    if strict:
        status = OPERATION_STRICT
    elif class_holds:
        status = OPERATION_CLASS
    elif ts_holds:
        status = OPERATION_TS_ONLY
    else:
        status = OPERATION_NONE
    return OperationVerdict(status=status, strict_holds=strict, class_holds=class_holds,
                            ts_holds=ts_holds, blind_image_rank=blind_rank,
                            defect_is_zero=strict)


def modification_torsor_ranks(a: FpCpModule, b: FpCpModule) -> Tuple[int, int]:
    """SS5.2's torsor dimensions for a compatible pair, in the C_p reduct: (dim H^1, dim H^0) of
    C_p with coefficients in Hom_k(A,B).

    "modification classes form an H^1(G;C)-torsor, and self-modifications are H^0(G;C)." H^0 is
    ker(t_M) = Hom_R(A,B) and H^1 is the odd group. The COMPOSITION law (5.11) and the raw
    Z^1-torsor are NOT computed here -- they are inhomogeneous-cochain statements about a general
    finite group and sit in `x2_ledger()` under their own row."""
    _require_same_prime(a, b)
    hom = mapping_module(a, b)
    odd, _even = cohomology_ranks(hom)
    return (odd, hom.dim - _rank(hom.t, hom.p))


# ---- Section 4: the universal unconfounded prime-cyclic source ------------------------------------

def fermat_gauge(p: int) -> Callable[[int, int], int]:
    """(0.13): q_p(i,j) = phi_p(j) - phi_p(i) with phi_p(x) = x^{p-1} on F_p -- the Fermat gauge.

    Returned as a CALLABLE (§7.82) so a gate can feed a POISONED gauge to the same checkers and
    watch them redden, rather than trusting a table the drawer built for itself."""
    prime = _require_prime(p, role="gauge modulus")
    return lambda i, j: (pow(j % prime, prime - 1, prime) - pow(i % prime, prime - 1, prime)) % prime


def zero_gauge(p: int) -> Callable[[int, int], int]:
    """SS9's `RED_ZERO_NORM` adversary: q = 0. A strict action with NO selected nonzero norm
    receipt -- composition is preserved trivially and the whole receipt (4.14)-(4.18) is empty."""
    _require_prime(p, role="gauge modulus")
    return lambda i, j: 0


def sum_gauge(p: int) -> Callable[[int, int], int]:
    """SS9's `RED_BINARY_EXTRAPOLATION` adversary: q(i,j) = i + j, which is the correct gauge at
    p = 2 and "fails strict composition because the defect is 2j" at every odd prime. The sharpest
    small adversary the note supplies against itself."""
    prime = _require_prime(p, role="gauge modulus")
    return lambda i, j: (i + j) % prime


def _gauge_table(p: int, gauge: Any) -> Tuple[Tuple[int, ...], ...]:
    if not callable(gauge):
        raise GaugeRefusal("a gauge must be a callable (i, j) -> label in F_p",
                           supplied=repr(type(gauge).__name__))
    rows: List[Tuple[int, ...]] = []
    for i in range(p):
        row: List[int] = []
        for j in range(p):
            value = gauge(i, j)
            if not isinstance(value, int) or isinstance(value, bool):
                raise GaugeRefusal("a gauge value is not an integer", index=(i, j),
                                   supplied=repr(value))
            row.append(value % p)
        rows.append(tuple(row))
    return tuple(rows)


def gauge_composition_defects(p: int, gauge: Any = None
                              ) -> Tuple[Tuple[int, int, int, int], ...]:
    """(4.10): every triple (i,j,k) where q(i,j) + q(j,k) != q(i,k), with its defect.

    "Because q_p is a coboundary, ... R preserves composition strictly." EMPTY is the strict case;
    for `sum_gauge` at an odd prime the defect at (i,j,k) is exactly 2j, which the census exhibits
    triple by triple rather than reporting a bare failure."""
    prime = _require_prime(p, role="source modulus")
    table = _gauge_table(prime, fermat_gauge(prime) if gauge is None else gauge)
    return tuple((i, j, k, (table[i][j] + table[j][k] - table[i][k]) % prime)
                 for i in range(prime) for j in range(prime) for k in range(prime)
                 if (table[i][j] + table[j][k] - table[i][k]) % prime)


def gauge_translation_sums(p: int, gauge: Any = None) -> Tuple[Tuple[int, int, int], ...]:
    """(4.11): sum_{h} q(i+h, j+h) for every (i,j). "because translation permutes F_p" every one of
    them is zero, which is exactly what makes R^p = 1 (4.12)."""
    prime = _require_prime(p, role="source modulus")
    table = _gauge_table(prime, fermat_gauge(prime) if gauge is None else gauge)
    return tuple((i, j, sum(table[(i + h) % prime][(j + h) % prime] for h in range(prime)) % prime)
                 for i in range(prime) for j in range(prime))


@dataclass(frozen=True)
class FermatSourceCensus:
    """(4.22)/(4.23) and (4.16): the source's printed cardinalities and its norm label.

    p incidence components, p^2 incidence 1-cells, p^4 incidence 2-cells, p^5 incidence 3-cells,
    and p^2 + 2p one-morphisms once the 2p endpoint endomorphisms are counted. At p = 2 that is
    2/4/16/32; at p = 3 it is 3/9/81/243 -- "Thus the source recovers both reviewed finite plants."
    """
    prime: int
    components: int
    one_cells: int
    two_cells: int
    three_cells: int
    total_one_morphisms: int
    fermat_sum: int                  # sum_x x^{p-1} in F_p (4.16)
    norm_label: int                  # -1 in F_p, i.e. p-1


def fermat_source_census(p: int) -> FermatSourceCensus:
    """The counts and the norm label, by arithmetic. No enumeration and therefore no source-prime
    budget: these are the note's printed values at any admissible modulus."""
    prime = _require_prime(p, role="source modulus")
    fermat_sum = sum(pow(x, prime - 1, prime) for x in range(prime)) % prime
    require(fermat_sum == (prime - 1) % prime, GreenRingIntegrityError,
            "(4.16): Fermat's identity sum_{x in F_p} x^{p-1} = p - 1 = -1",
            "the computed Fermat sum is not -1", prime=prime, computed=fermat_sum)
    return FermatSourceCensus(
        prime=prime, components=prime, one_cells=prime ** 2, two_cells=prime ** 4,
        three_cells=prime ** 5, total_one_morphisms=prime ** 2 + 2 * prime,
        fermat_sum=fermat_sum, norm_label=(prime - 1) % prime)


@dataclass(frozen=True)
class NormReceipt:
    """(4.14)-(4.18): the cyclic norm receipt of the relative diagonal, based at index 0.

    `translates` lists the p consecutive arrows of the cycle 0 -> 1 -> ... -> p-1 -> 0 as
    (source index, target index, label). `label_by_translates` sums those labels through the
    composition law (4.6); `label_by_fermat` is sum_x x^{p-1} (4.16). They are the SAME number by
    a telescoping identity -- the h-th label is phi(h-1) - 1 -- and that identity is what the note's
    "the cyclic composite has label sum_x x^{p-1}" asserts. `nonzero_norm` is SS9's discriminator:
    (4.18)'s filler cell beta is always present (the b-cells are codiscrete over all label pairs, so
    a filler exists for any label whatsoever), and what separates a real receipt from the
    `RED_ZERO_NORM` control is that the label it fills is NONZERO."""
    prime: int
    translates: Tuple[Tuple[int, int, int], ...]
    nonzero_labels: Tuple[Tuple[int, int, int], ...]
    composite: Tuple[int, int, int]        # (source, target, label) = (0, 0, -1) at (4.17)
    label_by_translates: int
    label_by_fermat: int
    nonzero_norm: bool
    routes_agree: bool


def norm_receipt(p: int, gauge: Any = None) -> NormReceipt:
    """Build the receipt by walking the relative diagonal (4.13) around one component.

    delta = L^{-1}R sends a 2-cell a^e_{c;ij} to a^{e+q(i,j)}_{c;i+1,j+1} -- it preserves the
    component c and shifts the local indices, which is the whole content of "Separate endpoint
    transport moves through the component torsor; local diagonal mechanics remains inside each
    component". Starting from alpha = a^0_{0;p-1,0} (4.14), the first translate is a^{-1}_{0;0,1}
    (4.15) "while the remaining consecutive translates have label zero" -- which the census below
    exhibits rather than assumes."""
    prime = _require_prime(p, role="source modulus")
    table = _gauge_table(prime, fermat_gauge(prime) if gauge is None else gauge)
    i, j, label = prime - 1, 0, 0                    # alpha = a^0_{0; p-1, 0} (4.14)
    translates: List[Tuple[int, int, int]] = []
    for _ in range(prime):
        label = (label + table[i][j]) % prime
        i, j = (i + 1) % prime, (j + 1) % prime
        translates.append((i, j, label))
    by_translates = sum(lbl for _i, _j, lbl in translates) % prime
    by_fermat = sum(pow(x, prime - 1, prime) for x in range(prime)) % prime
    return NormReceipt(
        prime=prime, translates=tuple(translates),
        nonzero_labels=tuple(t for t in translates if t[2]),
        composite=(0, 0, by_translates), label_by_translates=by_translates,
        label_by_fermat=by_fermat, nonzero_norm=bool(by_translates),
        routes_agree=(by_translates == by_fermat))


def relative_diagonal_census(p: int, gauge: Any = None) -> Dict[str, bool]:
    """(4.12)/(4.13) by EXHAUSTIVE enumeration of the p^4 incidence 2-cells (4.23).

    L^p = 1, R^p = 1, LR = RL, and delta = L^{-1}R preserves the component while sending i to i+1.
    Budget-capped at MAX_SOURCE_PRIME: p^4 cells is 2,401 at p = 7 and 923,521 at p = 31, and
    §7.83 says refuse rather than start."""
    prime = _require_prime(p, role="source modulus")
    if prime > MAX_SOURCE_PRIME:
        raise GaugeRefusal(
            "an enumerated source census is capped at MAX_SOURCE_PRIME because it walks all p^4 "
            "incidence 2-cells (4.23); the arithmetic census fermat_source_census is uncapped",
            supplied=prime, budget=MAX_SOURCE_PRIME)
    table = _gauge_table(prime, fermat_gauge(prime) if gauge is None else gauge)

    def left(cell):
        c, i, j, e = cell
        return ((c + 1) % prime, i, j, e)

    def right(cell):
        c, i, j, e = cell
        return ((c + 1) % prime, (i + 1) % prime, (j + 1) % prime, (e + table[i][j]) % prime)

    def iterate(fn, cell, times):
        for _ in range(times):
            cell = fn(cell)
        return cell

    cells = [(c, i, j, e) for c in range(prime) for i in range(prime)
             for j in range(prime) for e in range(prime)]
    l_order = all(iterate(left, cell, prime) == cell for cell in cells)
    r_order = all(iterate(right, cell, prime) == cell for cell in cells)
    commute = all(left(right(cell)) == right(left(cell)) for cell in cells)
    diagonal_ok = True
    for cell in cells:
        c, i, j, e = cell
        moved = right(cell)
        delta = ((moved[0] - 1) % prime, moved[1], moved[2], moved[3])   # L^{-1} R
        if delta[0] != c or delta[1] != (i + 1) % prime or delta[2] != (j + 1) % prime:
            diagonal_ok = False
            break
    return {"left_order_p": l_order, "right_order_p": r_order, "actions_commute": commute,
            "diagonal_preserves_component": diagonal_ok}


def source_separation_verdict(p: int, components: int) -> str:
    """(4.25)/SS9's `CONFOUNDED_SOURCE`: under the four separation conditions of SS4.5 every
    nontrivial C_p-orbit on the component set has size p, so |S| >= p, and the regular torsor (4.2)
    attains the bound. A single component is a "valid internal action, but endpoint transport is not
    separated from local mechanics". "This is conditional minimality under the stated doctrine, not
    absolute presentation minimality." """
    prime = _require_prime(p, role="source modulus")
    if not isinstance(components, int) or isinstance(components, bool) or components < 1:
        raise GaugeRefusal("a component count must be a positive integer", supplied=repr(components))
    return SOURCE_SEPARATED if components >= prime else SOURCE_CONFOUNDED


# ---- Section 11.6: inverse design as a boundary-distance problem ----------------------------------

@dataclass(frozen=True)
class InverseDesignBound:
    """(11.2)/(11.3): the forced declaration bound for a requested supported even rank d.

    `lower_bound` is 2d+1; `least_prime` is the least prime at or above it -- equal to it exactly
    when 2d+1 is itself prime. `witness` is (d+1, d+1), which realizes rank d at that prime, and
    `failing_primes` lists every smaller prime, each verified by exhaustive search to admit no
    lattice point of depth d. "This turns a declared unresolved curvature rank into a forced
    declaration bound. It is a concrete inverse-crystallization theorem, not merely a forward
    classification." """
    rank: int
    lower_bound: int
    least_prime: int
    bound_is_prime: bool
    witness: Tuple[int, int]
    achieved: int
    failing_primes: Tuple[int, ...]
    routes_agree: bool


def least_admissible_prime(d: int) -> InverseDesignBound:
    """The least prime admitting d independent supported even channels, by TWO routes.

    Closed: the least prime p >= 2d+1 (11.3), realized at r = s = d+1. Searched: walk the primes
    upward and, at each, scan the whole lattice square for a point of depth >= d. The two must
    return the same prime, and every smaller prime must fail the scan -- which is the theorem's real
    content, since the bound is only sharp if the smaller primes genuinely cannot."""
    if not isinstance(d, int) or isinstance(d, bool) or d < 1:
        raise DesignRankRefusal(
            "an inverse-design rank must be a positive integer: SS11.6 asks for AT LEAST d "
            "independent supported channels, and d = 0 is the request that asks nothing",
            supplied=repr(d))
    if d > MAX_DESIGN_RANK:
        raise DesignRankRefusal("the requested rank exceeds the budget", supplied=d,
                                budget=MAX_DESIGN_RANK)
    lower = 2 * d + 1
    closed = lower
    while not is_prime(closed):
        closed += 1
    if closed > MAX_PRIME:
        raise DimensionBudgetRefusal("the least admissible prime exceeds the modulus budget",
                                     rank=d, least_prime=closed, budget=MAX_PRIME)
    failing: List[int] = []
    searched = None
    for candidate in range(2, closed + 1):
        if not is_prime(candidate):
            continue
        if depth_superlevel_set(candidate, d):
            searched = candidate
            break
        failing.append(candidate)
    achieved = block_square_depth(closed, d + 1, d + 1)
    agree = (searched == closed and achieved == d)
    require(agree, GreenRingIntegrityError,
            "(11.2)/(11.3): the closed bound (the least prime at or above 2d+1, attained at "
            "r = s = d+1) and an exhaustive search over primes and lattice points return the same "
            "prime",
            "the closed and searched inverse-design bounds disagree",
            rank=d, closed_route=closed, searched_route=searched, achieved_rank=achieved)
    return InverseDesignBound(
        rank=d, lower_bound=lower, least_prime=closed, bound_is_prime=is_prime(lower),
        witness=(d + 1, d + 1), achieved=achieved, failing_primes=tuple(failing),
        routes_agree=agree)


# ---- Section 9's controls and the X2 ledger: status BESIDE discharge, never merged ----------------

@dataclass(frozen=True)
class GreenControlRow:
    """One row of SS9's control table, with this drawer's provenance beside the note's lesson.

      label      the note's own row name, validated against CONTROL_LABELS (§7.86)
      condition  the row's hypothesis, in this drawer's vocabulary
      lesson     the note's exact lesson, transcribed
      discharge  how THIS drawer knows it (DISCHARGES) -- a separate axis from the lesson
      citation   the equation or section the row rests on
      residue    what a non-COMPUTED discharge does not cover

    The lesson and the discharge must never merge. A row can be a theorem in the note and
    X2_GATED here; that is not a contradiction, it is the honest report."""
    label: str
    condition: str
    lesson: str
    discharge: str
    citation: str
    residue: Optional[str] = None


@dataclass(frozen=True)
class X2LedgerRow:
    """One coordinate of the note that this drawer does NOT compute, with the engine it needs.

    Named `X2LedgerRow` and not `LedgerRow` because `atlas/full_site_control.py` already ships a
    `LedgerRow` for the X1-gated site control; the s66 wave proposed class names as a governed
    homonym grain and this is that rule applied."""
    coordinate: str
    claim: str
    discharge: str
    citation: str
    residue: str


def _require_declared(value: Any, roster: Tuple[Any, ...], role: str) -> None:
    """§7.86's rule as one callable: a by-name lookup validates membership in its declared roster at
    entry, with a typed refusal, so the failure lives in a guard and not in a bare KeyError three
    frames down inside a consumer."""
    if value not in roster:
        raise ControlLabelRefusal(f"the requested {role} is not in its declared roster",
                                  requested=repr(value), declared=tuple(roster))


def control_table() -> Tuple[GreenControlRow, ...]:
    """SS9's fourteen controls, in the note's own table order, each with its exact lesson.

    Twelve are COMPUTED here from mod-p data; two -- the canonical two-sided section screening and
    the one-leg detection control -- are X2_GATED, because they are statements about homotopy fixed
    points and a derived fiber, not about a finite matrix."""
    rows = (
        GreenControlRow(
            CONTROL_GREEN_MINIMAL, "p = 3, r = s = 2",
            "nu = 1 and both odd and even supported ranks are 1",
            DISCHARGE_COMPUTED, "(0.3), (0.10), (0.11)"),
        GreenControlRow(
            CONTROL_GREEN_ODD_PRIME_J2, "p >= 5, r = s = 2",
            "total rank 2, odd supported rank 2, even supported rank 1",
            DISCHARGE_COMPUTED, "(0.5), (0.10), (0.11)"),
        GreenControlRow(
            CONTROL_RED_BINARY, "p = 2",
            "every block pair has zero transport-supported positive cohomology",
            DISCHARGE_COMPUTED, "(0.10), (0.11) at p = 2"),
        GreenControlRow(
            CONTROL_RED_PROJECTIVE, "r = p or s = p",
            "nu = 0, so all positive cohomology vanishes",
            DISCHARGE_COMPUTED, "(0.3), (0.5)"),
        GreenControlRow(
            CONTROL_RED_TRIVIAL_PAIR, "r = s = 1",
            "total cohomology is one-dimensional but entirely blind",
            DISCHARGE_COMPUTED, "(0.5), (0.7)"),
        GreenControlRow(
            CONTROL_PARITY, "r = 1 and 1 < s < p, or symmetrically",
            "odd supported rank 1, even supported rank 0",
            DISCHARGE_COMPUTED, "(0.10), (0.11); SS11.3"),
        GreenControlRow(
            CONTROL_PROJECTIVE_WALL, "r + s = p + 1",
            "the first J_p appears exactly when the even blind class becomes stably zero",
            DISCHARGE_COMPUTED, "(2.9), (3.13), (3.28)"),
        GreenControlRow(
            CONTROL_RED_INVARIANT_IS_BLIND,
            "the diagonal-trivial line k*I inside End(J_2) for odd p",
            "a trivial diagonal summand need not factor through the blind channel",
            DISCHARGE_COMPUTED, "SS1.1, SS3.3"),
        GreenControlRow(
            CONTROL_CONFOUNDED_SOURCE, "one incidence component",
            "valid internal action, but endpoint transport is not separated from local mechanics",
            DISCHARGE_COMPUTED, "(4.24), (4.25)"),
        GreenControlRow(
            CONTROL_RED_ZERO_NORM, "q = 0",
            "strict action with no selected nonzero norm receipt",
            DISCHARGE_COMPUTED, "(4.16), (4.17)"),
        GreenControlRow(
            CONTROL_RED_BINARY_EXTRAPOLATION, "q(i,j) = i + j for odd p",
            "fails strict composition because the defect is 2j",
            DISCHARGE_COMPUTED, "(4.10)"),
        GreenControlRow(
            CONTROL_GREEN_SCREENING,
            "the canonical two-sided section with the incidence stabilizer leg an isomorphism",
            "section carrier is independent of curvature",
            DISCHARGE_X2_GATED, "(7.1)-(7.4)",
            residue="(7.1) is a HOMOTOPY pullback of homotopy fixed-point objects and (7.3) an "
                    "equivalence of them; neither is a finite mod-p matrix computation"),
        GreenControlRow(
            CONTROL_GREEN_DETECTION, "the one-leg fiber of D_kappa",
            "kernels and cokernels of the Yoneda maps may retain curvature",
            DISCHARGE_X2_GATED, "(7.5)-(7.8)",
            residue="(7.6) is a map of derived global-section objects and (7.7) its homotopy fiber; "
                    "(7.8)'s long exact sequence needs that fiber to exist first"),
        GreenControlRow(
            CONTROL_RED_QUOTIENT_COLLAPSE, "reading the stable quotient as the blind quotient",
            "projective factorization and endpoint-blind factorization are distinct operations",
            DISCHARGE_COMPUTED, "SS5.4, (3.13)"),
    )
    for row in rows:
        _require_declared(row.label, CONTROL_LABELS, "control label")
        _require_declared(row.discharge, DISCHARGES, "discharge provenance")
        if row.discharge in NON_COMPUTED_DISCHARGES and not row.residue:
            raise ControlLabelRefusal(
                "a non-computed row must name the residue the missing engine would supply; an "
                "unexplained gate is indistinguishable from an omission", requested=row.label,
                declared=DISCHARGES)
    require(len(rows) == len(CONTROL_LABELS), GreenRingIntegrityError,
            "SS9's control table has exactly one row per declared label",
            "the control table and its roster have different lengths",
            table_rows=len(rows), roster_size=len(CONTROL_LABELS))
    return rows


def control_row(label: str) -> GreenControlRow:
    """One control by name, validated against the roster at entry (§7.86)."""
    _require_declared(label, CONTROL_LABELS, "control label")
    return next(row for row in control_table() if row.label == label)


def x2_ledger() -> Tuple[X2LedgerRow, ...]:
    """Every coordinate of the note this drawer does NOT compute, with the engine each one needs.

    The intake page's X2 is "a finite F_p cochain / group-cohomology engine (crossed modules, H^1-H^3
    over F_2/F_3)". Row 70 was triaged REALIZABLE-NOW *for the depth formula* precisely because
    Sections 0-5 and 11 need only F_p[C_p] matrix algebra; these rows are the remainder, typed
    rather than silently absent."""
    rows = (
        X2LedgerRow(
            "witness_composition", "SS5.2 (5.8)-(5.11): witnessed operations form a Z^1-torsor and "
            "compose by (P2P1, Q2Q1, Q2 psi1 + psi2 P1)", DISCHARGE_X2_GATED, "(5.8)-(5.11)",
            "inhomogeneous cochains C^n(G;C) of a general finite group. The TORSOR RANKS in the C_p "
            "reduct are computed -- see modification_torsor_ranks -- but the cochain-level "
            "composition law is not"),
        X2LedgerRow(
            "supported_witness", "SS5.3 (5.14): a supported witness is a blind 2-cocycle together "
            "with a 1-cochain trivializing the remaining defect", DISCHARGE_X2_GATED, "(5.14)",
            "the same cochain complex; the drawer decides the SUBSPACE membership (5.13) that the "
            "witness would trivialize, not the witness itself"),
        X2LedgerRow(
            "orbit_evaluation", "SS6.2 (6.6)/(6.7): E_{A,B} carries a curvature class to H^3 of the "
            "semidirect product A_add x| G by cup-evaluation against the universal crossed "
            "1-cocycle", DISCHARGE_X2_GATED, "(6.4)-(6.7)",
            "H^3 of a semidirect product that is NOT C_p, plus the cup product and the evaluation "
            "pairing -- three objects outside F_p[C_p] matrix algebra"),
        X2LedgerRow(
            "orbit_descent", "(6.11): orbit evaluation descends through the support quotient only "
            "if it annihilates the blind image", DISCHARGE_DOWNSTREAM, "(6.11)",
            "downstream of orbit_evaluation, which is not formed here; the note itself proves no "
            "such vanishing (nonclaim 7)"),
        X2LedgerRow(
            "diagnostic_grid", "SS6.3: support visibility and orbit visibility form a 2x2 grid whose "
            "axes determine each other in neither direction", DISCHARGE_DOWNSTREAM, "SS6.3",
            "one axis is orbit_evaluation. The note's nonclaim 8 is explicit that it does NOT "
            "assert all four cells are realized in the prime-cyclic family"),
        X2LedgerRow(
            "c3_j2_grid_cell", "SS6.3: the reviewed C_3/J_2 identity class occupies the "
            "supported-and-orbit-visible cell by an independent restriction detector",
            DISCHARGE_IMPORTED, "SS6.3",
            "recorded from the note; the SUPPORTED half is computed here (p = 3, r = s = 2 has "
            "supported ranks 1 and 1), the ORBIT half is not"),
        X2LedgerRow(
            "section_screening", "SS7.1 (7.4): an isomorphic incidence stabilizer leg forces the "
            "two-sided section carrier to be independent of the curvature class",
            DISCHARGE_X2_GATED, "(7.1)-(7.4)",
            "homotopy fixed points and a homotopy pullback"),
        X2LedgerRow(
            "one_leg_fiber", "SS7.2 (7.7)/(7.8): the strict-fixed fiber sits in a short exact "
            "sequence between a cokernel and a kernel of the Yoneda maps", DISCHARGE_X2_GATED,
            "(7.5)-(7.8)",
            "the derived map (7.6) and its homotopy fiber; the note adds that no splitting of (7.8) "
            "is canonical (nonclaim 9)"),
        X2LedgerRow(
            "realized_state_image", "SS8 (8.1)/(8.2): the realized state-level operation crystal is "
            "the image of the chosen operation roster in the endomorphisms of a selected section "
            "object", DISCHARGE_DOWNSTREAM, "(8.1)-(8.3)",
            "downstream of the section carrier, which is X2-gated. The note is explicit that the "
            "image must still be computed for the declared section doctrine (nonclaim 11)"),
        X2LedgerRow(
            "degree_four_curvature", "SS4.4 and nonclaim 3: the source's degree-4 equality records "
            "the two-periodicity of the primitive H^2 obstruction (4.21) and is NOT an independent "
            "degree-4 curvature", DISCHARGE_IMPORTED, "(4.21), SS12 nonclaim 3",
            "a permanent RED rather than a missing computation: this drawer never publishes an H^4 "
            "invariant, and a consumer that reads one off the two-periodic recurrence has read the "
            "note's own nonclaim backwards"),
    )
    for row in rows:
        _require_declared(row.discharge, DISCHARGES, "discharge provenance")
        if not row.residue or not row.citation:
            raise ControlLabelRefusal(
                "an X2 ledger row carries no citation or no residue; the whole value of this ledger "
                "is that every row names what is missing and where the claim comes from",
                requested=row.coordinate, declared=DISCHARGES)
    return rows


X2_COORDINATES: Tuple[str, ...] = (
    "witness_composition", "supported_witness", "orbit_evaluation", "orbit_descent",
    "diagnostic_grid", "c3_j2_grid_cell", "section_screening", "one_leg_fiber",
    "realized_state_image", "degree_four_curvature")


def computed_lesson(row: Any) -> str:
    """The lesson of a row THIS DRAWER computed. Refuses on any non-computed discharge.

    The phantom-green guard at the consumer's entry point: a caller that wants a verdict gets one
    only where the drawer earned it, and a typed refusal naming the missing engine otherwise. An
    IMPORTED row refuses too -- this drawer records the note's citation and does not recompute it."""
    if isinstance(row, GreenControlRow):
        _require_declared(row.label, CONTROL_LABELS, "control label")
        name, text = row.label, row.lesson
    elif isinstance(row, X2LedgerRow):
        _require_declared(row.coordinate, X2_COORDINATES, "X2 coordinate")
        name, text = row.coordinate, row.claim
    else:
        raise ControlLabelRefusal("expected a control row or an X2 ledger row",
                                  requested=repr(type(row).__name__),
                                  declared=("GreenControlRow", "X2LedgerRow"))
    if row.discharge in NON_COMPUTED_DISCHARGES:
        raise X2RequiredRefusal(
            "this coordinate's lesson is not computed by this drawer; its discharge names the "
            "engine that would be needed. Read the row's claim and its discharge together, or "
            "supply the engine",
            coordinate=name, discharge=row.discharge, residue=row.residue)
    if row.discharge == DISCHARGE_IMPORTED:
        raise X2RequiredRefusal(
            "this coordinate is discharged by an IMPORTED claim; this drawer records the citation "
            "and does not recompute it",
            coordinate=name, discharge=row.discharge, citation=row.citation, residue=row.residue)
    return text
