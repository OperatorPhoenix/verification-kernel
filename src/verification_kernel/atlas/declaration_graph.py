"""atlas/declaration_graph.py — typed declaration graph packets and the support-birth seam

(the s66 tier-1 translation of the MECHANICS development
`developments/TYPED_DECLARATION_GRAPH_PACKETS_AND_SUPPORT_BIRTH_SEAM.md`, digest
4399fa8267d423b3, dated 2026-07-22, reviewed PASS at WORKING_DRAFT scope
(`reviews/TYPED_DECLARATION_GRAPH_PACKET_REVIEW_2026-07-22.md`); charter
DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §3 item 8, row 89 of §8. The note is WORKING_DRAFT
authority, NOT an adopted MCH- theorem — its own header and the review's §1 both say so — and the
`developments/` layer has no classification instrument at all (intake §2 M-A), so NOTHING here
carries adoption authority.)

WHY THIS DRAWER IS THE SHOWCASE INSTANCE OF §7.72. The intake row calls note 89 "the formal
statement of our §7.72 convention", and it is: the note's §1.1 fixes an outcome signature
Δ = (Ω, {D_ω}) BEFORE any composition is formed, and then says, verbatim —

    "Structural exclusion and numerical VOID are not silently inserted into that roster."   (§0)

    "structural exclusion ∂_a denotes that no attempted graph witness was supplied for operation
     a; `UNAVAILABLE` and `REFUSAL` are inhabited semantic outcomes only when their payloads were
     declared; `STOP` and other terminal tags do not become self-loops; and numerical VOID is a
     value inside a separately declared value type, not an outcome tag."                   (§1.1)

That is napkin 20c's typed-VOID discipline as mathematics, and it is why this module carries FOUR
levels that never merge, one per §7.72 rung:

  SEMANTIC   — the LIVE/DISP outcome tags, the descent verdicts, the four representability levels,
               and §6.3's request statuses. VALUES from declared constant tuples, in frozen
               dataclasses, in this drawer's own codomain. NEVER exceptions.
  EPISTEMIC  — §6.3's `UNDEFINED` vs `RULED_OUT_NONREPRESENTABLE` split, "according to whether
               nonexistence has merely not been supplied or has been proved" — the note's own
               sentence, and the sharpest formal statement anywhere in the corpus of the §4 ruling
               3 two-refusal-columns rule. Also a value.
  META-LEVEL — malformed presentations decline through the exception channel as typed
               `AtlasRefusal` leaves with registered `DECLARATION_GRAPH_*` codes.
  INTEGRITY  — five theorem identities about THIS drawer's OWN output raise
               `DeclarationGraphIntegrityError`, a RuntimeError deliberately outside the
               ValueError tree.

∂_a is NOT a member of any of them: it is its own type, `StructuralExclusion`, which is exactly
what (2.8) demands ("adjoin a FRESH structural tag ∂_a ∉ D_Δ ... It is not a claim that exclusion
is an operational outcome") and what §11's nonclaim protects ("Calling ∂_a a refusal would change
the declaration"). Declaring it inside Ω is refused BY TYPE — the silently-inserted-VOID adversary,
caught at the roster.

THE DECLARED REDUCT (§7.69's instantiation-clause discipline; the note quantifies over an arbitrary
set of control colors C, a "finite or small" Ω, arbitrary payload sets, an abstract strict typed
absorbing prefix algebra L_Δ, and the whole vertical category V_red of packet reducts):

  "Theorem 10.1 survives restriction of C to a finite color roster, of each X_c to a finite
   carrier, of Δ to a finite tag roster with finite, inhabited, pairwise-disjoint payload sets
   D_ω, and of L_Δ to the free typed absorbing prefix algebra on the declared step labels; on that
   reduct the (0.3) composite, the (0.4) flattened associator, the (5.3a)/(5.4)/(5.7) descent
   criteria, the four representability levels of Prop 6.1 / Thm 6.2, and the (0.7)/(0.8) support
   sequences are finite exact computations, and every (8.15)–(8.19) coordinate is an integer
   independent of the declared nonzero field k."

NO statement in the note licenses that restriction, so the clause is DECLARED here and OWED
upstream. The reduct's vertical half is the sharpest omission: `V_red` (4.1) and Theorem 4.1's
square/interchange laws are NOT implemented — see the NONCLAIMS block.

THE LAWS IMPLEMENTED (each cites the note's own equation numbers):

  (1.1)/(1.2)/(1.4)  T_Δ(X) = X ⊔ ∐_ω D_ω with unit η_X(x) = LIVE(x) and multiplication μ. The
                     third line of (1.4) is the ABSORBING LAW — "once a typed nonlive outcome has
                     occurred, a later operation is not run on it" — and it is the one line the
                     whole short-circuit calculus rests on.
  §1.2               L_Δ, the strict typed absorbing prefix algebra: a composite k∘h is defined
                     ONLY when end_L(h) = src_L(k) ∈ C, so a nonlive endpoint is absorbing
                     "including its coproduct tag and retained payload".
  (2.2)/(2.3)/(2.4)  the packet G_a = (Γ_a, s_a, t_a, ℓ_a) and its Γ_a^L ⊔ Γ_a^NL split.
  (2.4h)             the FIBERWISE BOUNDARY LAW, and the review's own final load-bearing repair
                     (review §3: "a graph history was not required to start and end at the graph's
                     declared typed boundaries"): a nonlive history must end at the EXACT tagged
                     disposition payload, "not merely equality of a generic nonlive label".
                     "A tuple failing (2.4h) is not a typed graph packet" — so it refuses.
  (2.5)/(2.6)        A_a (attempted) and L_a (LIVE) domains. "These sets are different."
  (2.7)              Θ_a on the attempted domain, well-defined exactly by semantic determinism.
  (2.8)              Θ_a^∂, the structural completion — descent bookkeeping only.
  (0.3)/(3.1)–(3.3)  short-circuit horizontal composition: the LIVE pullback plus the CARRIED
                     nonlive summand, with (3.3)'s history concatenation as the whole provenance
                     law ("All selected provenance is already inside ℓ").
  Lemma 3.1 (3.4)    closure of semantic determinism; the totalized outcome is the KLEISLI
                     composite μ ∘ T_Δ(Θ_b) ∘ Θ_a — this drawer's central two-route identity.
  (3.5)              the witness-multiplicity law: "semantic determinism composes while provenance
                     multiplicity may multiply."
  (3.6)/(3.7)/(3.8)  the full LIVE diagonal unit, the unitors, and the associator via (0.4)'s
                     three-summand flattened normal form.
  Thm 5.1 (5.3a)     DOMAIN-EXACT partial descent: the cartesian domain equation
                     A_a = q_c^{-1}(q_c(A_a)), whose omission is the note's §5.1 counterexample.
  (5.4)/(5.7)        representative-independence and the total kernel criterion.
  §5.2               the branchwise expansion: enabledness/branch saturation, LIVE successor
                     congruence, and retained-payload congruence — the third "prevents two
                     different refusal reasons or terminal payloads from being hidden by one state
                     class".
  Prop 5.2 (5.9)     descent commutes with short-circuit composition (the second two-route tie).
  Prop 6.1/Thm 6.2   the four representability levels, "pairwise noninterchangeable" (Thm 10.1(3)).
  §6.3               the status algebra, as a typed `RequestStatus` with the note's own render.
  §8                 the support-birth seam: (8.5)'s two endpoints, (8.7)'s exact common square,
                     (8.9)/(8.10)'s two UNDEFINED verdicts VERBATIM, (8.12)'s comparison apex,
                     (8.13)'s two SEPARATE loci, (8.14)'s six-axis status vector, and
                     (8.15)–(8.19)'s exact one-hot / rank-one / indicator-difference arithmetic.

NONCLAIMS (the note's §11, restated as executable scope; the review's §6 adds nothing this drawer
could have claimed anyway). This module does NOT implement and does NOT claim:

  * the VERTICAL category V_red (4.1), the graph-packet SQUARES (4.3)/(4.4), their paste (4.5),
    the unit square 1_v, or Theorem 4.1's pseudo-double-category / interchange statement. The
    horizontal skeleton and the descent shadow are here; the double category is not. A caller must
    not read `short_circuit_compose` as evidence for Theorem 4.1.
  * any QUOTIENT-LEVEL pseudo double category. §4.3 is explicit that the descended maps are not
    asserted to form one "because quotient pullbacks can contain middle splices with no realized
    raw witness", and `descend_outcome_map` is a shadow of an already-formed raw composite.
  * a rank, embedding, or transport for a SELECTED POINTED CYCLIC FUTURE MODULE. (9.4) is "not a
    conclusion of (8.18)"; accordingly `four_cell_vector` returns the note's own unconditional
    (9.5) — `(non-equivalence witnessed, ?, ?, UNDEFINED)` — and there is no code path that
    completes it. The two `?` are a DECLARED constant, never computed.
  * a mapping cone, Tor class, transgression, curvature, or carrier-cube filler (§9.4).
  * that structural exclusion, inhabited refusal, unavailability, terminality, exception,
    divergence, maximal trace, and numerical VOID are one outcome (§11's first line) — they are
    kept apart BY TYPE here, which is the whole point of the module.
  * that a support birth is intrinsically a defect (§11), that an endpoint tag-change locus
    supplies a witnessed seam (§11), or that a LIVE-support birth is an ambient carrier birth
    (review §6).
  * CHIDI, Topological Programming, L0–L3 availability, `Load`, authorization, credit, causal
    no-bypass, or an availability topology (§11). The labels `c`/`n` in §8 "mean only common and
    new" and carry no such semantics.

CONSERVATIVE NARROWINGS (declared, per the row-4 clause-scope (iii) precedent — each REFUSES an
input on which the note's statements are true, never accepts one on which they are false):
  (i)   an outcome signature with Ω = ∅, or with an uninhabited D_ω, is refused. T_Δ would be the
        identity functor and every claim about the nonlive summand — (1.4)'s absorbing line,
        Γ_a^NL, §5.2(3)'s payload congruence, §8's tag-change locus — would report positively over
        an empty roster (§7.80). An uninhabited D_ω is worse: it is a PHANTOM that still counts
        toward |Ω| at every roster-cardinality site (§7.83).
  (ii)  an empty carrier and an empty witness set are refused: on Γ_a = ∅ the determinism and
        representability verdicts are all universally quantified over witnesses and come back
        positive on nothing.
  (iii) the (8.14) status vector is refused when the common LIVE support or the born set is empty
        — §8.5's minimality made a guard, because "common tag-preserving square = EXACT" over an
        empty common support is the vacuous positive §7.80 names.

Exact arithmetic only: ints, tuples, frozensets. No floats anywhere. Every guard is an EXPLICIT
raise and a PARAMETERIZED FUNCTION of its inputs (§7.82 — a gate can only certify a check it can
feed); nothing rides `assert`, so the taxonomy is identical under `python -O` (§4 ruling 5).
Exception messages are ASCII; the Unicode mathematics lives in docstrings.

INDEPENDENT EVIDENCE. MECHANICS carries `scripts/typed_declaration_graph_packet_certificate.py`
for this note. It was READ as design evidence and NEVER EXECUTED; no value in this module or its
gate is taken on its authority. Every finite quantity here is recomputed from the note's own
displayed equations. (Read disposition: that script's own checks ride bare `assert` throughout, so
it is a no-op under `python -O` — precisely the §4 ruling 5 hazard TOOLS discharged at T3.)

HOMONYMS SWEPT (§7.71's instrument, run before any name was chosen). `FieldRefusal` is LIVE in
`span_coherence.py:101`; this module's field guard is therefore `DeclaredFieldRefusal`. `descend`
is LIVE in `axis_congruence.py:613` (a DIFFERENT descent — typed partitions along an axis roster);
this module's is `descend_outcome_map`. `compose` is live in `chains.py`; this module's is
`short_circuit_compose`. `support` is an INTRA-repo homonym (intake §4): here it always means the
LIVE-support set of a declaration endpoint (§8), never a formed matrix cell or a resolver support.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Dict, FrozenSet, List, Mapping, Optional, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- the SEMANTIC rung: values in this drawer's codomain, never exceptions ----------------------

# The LIVE summand's tag (1.1). A declared nonlive tag may never take this name.
LIVE = "LIVE"

# ∂_a's tag (2.8). Reserved, and refused inside Ω: the note's "not silently inserted into that
# roster" is enforced at the roster, not apologised for in prose.
STRUCTURAL_EXCLUSION = "STRUCTURAL_EXCLUSION"

# The names a declared outcome tag may NOT take.
RESERVED_TAGS: FrozenSet[str] = frozenset({LIVE, STRUCTURAL_EXCLUSION})

# §6.3's status algebra. These are the FIXED kinds. The last two rows of the note's §6.3 table —
# `REFUSAL(payload)` and `STOP(payload)` — are deliberately ABSENT: those are the caller's OWN
# declared Ω tags, not statuses of a request, and putting them here would merge the two levels the
# whole module exists to separate.
STATUS_DEFINED = "DEFINED"                                    # graph packet supplied and typed
STATUS_EXACT = "EXACT"                                        # every requested field law holds
STATUS_DEFECT = "DEFECT"                                      # supplied, but a named law fails
STATUS_UNDEFINED = "UNDEFINED"                                # the required object is ABSENT
STATUS_DEFINED_NONREPRESENTABLE = "DEFINED_NONREPRESENTABLE"  # defined horizontal, not a companion
STATUS_DEFINED_EMPTY_ENTRY = "DEFINED_EMPTY_ENTRY"            # one proarrow entry is the empty set
STATUS_STRUCTURALLY_EXCLUDED = "STRUCTURALLY_EXCLUDED"        # source outside the attempted graph
STATUS_RULED_OUT_NONREPRESENTABLE = "RULED_OUT_NONREPRESENTABLE"   # nonexistence PROVED
STATUS_DEFINED_BIRTH = "DEFINED_BIRTH"                        # the witnessed support-birth seam
STATUS_KINDS: Tuple[str, ...] = (
    STATUS_DEFINED, STATUS_EXACT, STATUS_DEFECT, STATUS_UNDEFINED,
    STATUS_DEFINED_NONREPRESENTABLE, STATUS_DEFINED_EMPTY_ENTRY, STATUS_STRUCTURALLY_EXCLUDED,
    STATUS_RULED_OUT_NONREPRESENTABLE, STATUS_DEFINED_BIRTH,
)

# Thm 5.1 / §5.2's descent verdicts. Semantic values: a failed descent is a mathematical fact about
# the presented data, never a malformed input and never an instrument fault.
DESCENT_EXACT = "DESCENDS_EXACTLY"
DESCENT_DOMAIN_UNSATURATED = "DOMAIN_UNSATURATED"        # (5.3a)'s cartesian equation fails
DESCENT_ENABLEDNESS = "ENABLEDNESS_UNSATURATED"          # §5.2(1)
DESCENT_SUCCESSOR = "SUCCESSOR_INCONGRUENT"              # §5.2(2)
DESCENT_PAYLOAD = "PAYLOAD_INCONGRUENT"                  # §5.2(3)
DESCENT_VERDICTS: Tuple[str, ...] = (
    DESCENT_EXACT, DESCENT_DOMAIN_UNSATURATED, DESCENT_ENABLEDNESS, DESCENT_SUCCESSOR,
    DESCENT_PAYLOAD,
)

# Prop 6.1 + Thm 6.2's four levels, in the note's own order. Thm 10.1(3): "pairwise
# noninterchangeable" — so they are four named fields, never one boolean.
REPRESENTABILITY_LEVELS: Tuple[str, ...] = (
    "raw_total_companion",          # Prop 6.1(1): s_a bijective
    "raw_partial_graph",            # Prop 6.1(2): s_a injective
    "quotient_thin_companion",      # Thm 6.2(1)
    "quotient_witness_companion",   # Thm 6.2(2)
)

# (9.5)'s two undetermined components. A DECLARED constant, never a computed value: §9.2 forbids
# inferring the selected-future-module rank from (8.18), so no code path may fill these in.
FOUR_CELL_UNDETERMINED = "?"

# The history endpoint discriminators (§1.2's end_L : L_Δ -> C ⊔ D_Δ).
COLOR_END = "COLOR"
OUTCOME_END = "OUTCOME"


# ---- the META-LEVEL rung: malformed presentations, declined -------------------------------------

class EmptyDeclarationRefusal(EmptyPresentationRefusal):
    """Nothing was declared: an empty color carrier, an empty witness set, an empty request-key
    carrier, an empty outcome-tag roster Ω, or a declared tag whose payload set D_ω is empty.

    The last two are the sharp ones. Ω = ∅ makes T_Δ the identity functor, at which point the
    absorbing line of (1.4), the carried summand Γ_a^NL, §5.2(3)'s payload congruence and §8's
    whole tag-change calculus are quantified over nothing and report positively (§7.80). An
    uninhabited D_ω is §7.83's phantom one grain in: the note says plainly that "`UNAVAILABLE` and
    `REFUSAL` are inhabited semantic outcomes ONLY when their payloads were declared" (§1.1), yet
    an uninhabited tag still counts at every roster-cardinality site."""
    code = "DECLARATION_GRAPH_EMPTY_PRESENTATION"


class SignatureRefusal(AtlasRefusal):
    """The outcome signature Δ = (Ω, {D_ω}) (0.2) does not hold together: a duplicated tag, a
    non-string tag, a tag with no declared payload set, an unhashable payload, or — the
    load-bearing one — payload sets that are NOT PAIRWISE DISJOINT (§1.1). Overlapping payloads
    make DISP_ω(d) and DISP_ω'(d) confusable, so the coproduct in (1.1) is not a coproduct and
    §5.2(3)'s "two different refusal reasons hidden by one class" is reintroduced at the roster."""
    code = "DECLARATION_GRAPH_SIGNATURE"


class ReservedTagRefusal(AtlasRefusal):
    """A declared nonlive tag took a RESERVED name: `LIVE`, or the structural-exclusion tag ∂.

    This is the note's own §0 sentence made executable — "Structural exclusion and numerical VOID
    are not silently inserted into that roster" — and (2.8)'s "adjoin a FRESH structural tag
    ∂_a ∉ D_Δ". A roster carrying ∂ would make exclusion an operational outcome, which §2.2 denies
    in as many words and §11 lists as a nonclaim ("Calling ∂_a a refusal would change the
    declaration"). Caught at the roster, before any packet exists: napkin 20c's typed-VOID
    discipline at the earliest catch this host can carry (§7.79)."""
    code = "DECLARATION_GRAPH_RESERVED_TAG"


class PacketShapeRefusal(AtlasRefusal):
    """A typed realized graph packet is malformed against its own declared carriers and signature:
    a witness source outside X_c, a LIVE target outside X_d, a disposition payload outside its
    declared D_ω, an outcome carrying a tag Ω never declared, a repeated witness name (Γ_a is a
    SET), or a malformed carrier. A forged tag is the tag-forging adversary: it would enter the
    composite, descend, and be counted, on a declaration that never admitted it."""
    code = "DECLARATION_GRAPH_PACKET_SHAPE"


class HistoryTypingRefusal(AtlasRefusal):
    """(2.4h) is violated: a history whose source color is not c, a LIVE witness whose history does
    not end at the target color d, or — the case the review's final repair pass exists for — a
    NONLIVE witness whose history does not end at the EXACT tagged disposition payload.

    The note: "In the nonlive case the second line requires equality of the actual tagged
    disposition payload, not merely equality of a generic nonlive label. A tuple failing (2.4h) is
    not a typed graph packet." The review (§3) records this as the one remaining load-bearing
    omission found in the final categorical pass, closed by adding the fiberwise law. It is
    therefore the guard with the highest proven value in this module."""
    code = "DECLARATION_GRAPH_HISTORY_TYPING"


class AbsorbingPrefixRefusal(AtlasRefusal):
    """A history concatenation k∘h was requested that L_Δ does not define (§1.2): either h ends at
    a disposition — a nonlive history is ABSORBING, "later operation labels are not appended after
    it" — or the colors do not meet, end_L(h) != src_L(k).

    This is the absorbing law at the PROVENANCE grain, and it is why `short_circuit_compose` can
    never silently extend a refusal's history: the operation that would do it does not exist."""
    code = "DECLARATION_GRAPH_ABSORBING_PREFIX"


class ComposabilityRefusal(AtlasRefusal):
    """Two packets are not horizontally composable: the middle color or the middle carrier does not
    match, or — the one that matters — the two packets carry DIFFERENT outcome signatures.

    (0.2) is explicit that Δ "is fixed before any horizontal composition is formed". Composing
    across two rosters would let a tag declared on one side arrive at a consumer that never
    declared it, and (3.5)'s multiplicity sum would range over an ill-defined outcome set."""
    code = "DECLARATION_GRAPH_COMPOSABILITY"


class NondeterminismRefusal(AtlasRefusal):
    """Θ_a (2.7) was requested on a packet that is not semantically deterministic: two witnesses
    over one source carry different tagged outcomes. "Well-definedness is exactly the
    semantic-determinism condition." §2.1 is emphatic that a graph which becomes deterministic only
    after a TARGET QUOTIENT "does not define the raw map (2.7) ... and is not silently included in
    Theorem 5.1" — so this refuses rather than quotienting first."""
    code = "DECLARATION_GRAPH_NONDETERMINISM"


class QuotientRefusal(AtlasRefusal):
    """A declared realized quotient (5.1) is malformed: not total on its declared carrier, a class
    map over a carrier that repeats a state, or a carrier that is not the packet's own. q_c is
    required to be a SURJECTION onto its declared image, and every kernel test below reads
    ker q_c — an undefined class at a single state silently changes E_c."""
    code = "DECLARATION_GRAPH_QUOTIENT"


class OccupancyRefusal(AtlasRefusal):
    """Theorem 6.2's standing hypothesis is unmet: "Assume every quotient source row under request
    is occupied." A row with no witness at all has ZERO occupied targets, so both parts of Thm 6.2
    are being asked about a case the theorem does not cover — and either boolean would be a claim
    outside it (§7.80: a universally-quantified verdict owes an inhabitation check). The note gives
    the honest status for the entry-level version of this, `DEFINED_EMPTY_ENTRY` (§6.3), which is
    what `quotient_proarrow` reports; the COMPANION verdicts refuse."""
    code = "DECLARATION_GRAPH_OCCUPANCY"


class SeamRefusal(AtlasRefusal):
    """The support-birth presentation (§8) does not hold together: the two endpoints declare
    different request carriers or different signatures, an endpoint is not source-total on K (8.4),
    the old LIVE support is NOT CONTAINED in the new one (ι in (0.6) is an INCLUSION — a support
    death is a different object and this doctrine does not cover it), an apex row names a key
    outside K or projects an outcome its endpoint does not declare (a forged witness), or §8.5's
    minimality fails — an empty common LIVE support or an empty born set, on which (8.14)'s
    "common tag-preserving square = EXACT" is a positive verdict read off nothing."""
    code = "DECLARATION_GRAPH_SEAM"


class DeclaredFieldRefusal(AtlasRefusal):
    """The declared coefficient field is not one §8.4 admits: k must be a NONZERO field, so its
    characteristic is 0 or a prime. (Named `DeclaredFieldRefusal` and not `FieldRefusal` because
    `span_coherence.FieldRefusal` is live — §7.71's register principle at the class grain; the
    `KernelMismatchRefusal` homonym is exactly the disease that naming avoids.)

    Every quantity this module computes over k — the (8.15) restriction matrix, the (8.16) kernel
    and idempotent, the (8.18) cokernel dimension, the (8.19) indicator difference — is an integer
    one-hot coordinate or a dimension, hence INDEPENDENT of the characteristic. The declaration is
    carried as a typed field (§7.74) so a consumer can see that it was made, not because a value
    depends on it."""
    code = "DECLARATION_GRAPH_FIELD"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime ---------------

class DeclarationGraphIntegrityError(AtlasIntegrityError):
    """A theorem identity about THIS drawer's own output failed on well-formed input (§7.75): the
    Γ^L ⊔ Γ^NL split (2.4) is not a partition; the composite's totalized outcome disagrees with
    Lemma 3.1's Kleisli composite (3.4); the composite's witness counts disagree with the (3.5)
    multiplicity law; the two bracketings of a triple disagree with (0.4)'s flattened normal form;
    or the (0.7)/(0.8) support sequences computed on this drawer's own matrices are not split
    exact. The residual is the verification, so a breach is the instrument reading wrong — not a
    disposition of the input and not a mathematical no-go."""
    code = "DECLARATION_GRAPH_INTEGRITY"


# ---- §1.1: the fixed absorbing outcome signature and the monad T_Δ ------------------------------

@dataclass(frozen=True)
class OutcomeSignature:
    """Δ = (Ω, {D_ω}_{ω∈Ω}) — (0.2)/(1.1), fixed BEFORE any horizontal composition is formed.

      tags      Ω, the declared nonlive disposition tags, in declaration order
      payloads  D_ω for each ω: a finite INHABITED set, pairwise disjoint across tags

    "Its summands may include declared `UNAVAILABLE`, `REFUSAL`, `STOP`, `EXCEPTION`,
    ordinary-divergence, or maximal-trace payloads. Structural exclusion and numerical VOID are not
    silently inserted into that roster." (§0) The roster is the caller's declaration and this
    module never adds to it — `validate_signature` only checks that it is one."""
    tags: Tuple[str, ...]
    payloads: Mapping[str, FrozenSet[Any]]

    def declares(self, tag: str) -> bool:
        return tag in self.tags

    def d_delta(self) -> FrozenSet[Tuple[str, Any]]:
        """D_Δ = ∐_ω D_ω (1.1), as the TAGGED disjoint union — the coproduct injections carried
        explicitly, so disjointness is structural rather than a hope about the payload values."""
        return frozenset((tag, value) for tag in self.tags for value in self.payloads[tag])


@dataclass(frozen=True)
class Outcome:
    """An element of T_Δ(X) (1.1), carrying its coproduct injection.

    `tag == LIVE` is the first summand and `value` is a state of the target carrier — the note's
    LIVE(x). Otherwise `tag ∈ Ω` and `value ∈ D_ω` — the note's DISP_ω(d). The injection is a field
    rather than an inference from the value, which is what makes X ⊔ D_Δ a genuine coproduct even
    when a payload happens to equal a state."""
    tag: str
    value: Any

    @property
    def is_live(self) -> bool:
        return self.tag == LIVE

    def render(self) -> str:
        return f"{self.tag}({self.value})"


@dataclass(frozen=True)
class StructuralExclusion:
    """∂_a (2.8) — a FRESH tag, ∉ D_Δ, adjoined FOR DESCENT BOOKKEEPING ONLY.

    Its own type, deliberately not an `Outcome`: "This completion detects saturation of the
    attempted domain. It is not a claim that exclusion is an operational outcome, and it is not
    inserted into later path semantics unless separately promoted to a declared tag." (§2.2) And
    §5.2's closing line: "Calling ∂_a a refusal would change the declaration." A source outside
    A_a "is structurally excluded from this graph; it has NOT thereby returned `REFUSAL` or any
    other semantic tag" (§2.1)."""
    operation: Any


def live_outcome(state: Any) -> Outcome:
    """η_X(x) = LIVE(x) — the unit (1.2)."""
    return Outcome(LIVE, state)


def disposition(tag: str, payload: Any) -> Outcome:
    """DISP_ω(d) for d ∈ D_ω (§1.1's notation)."""
    return Outcome(tag, payload)


def absorbing_multiply(outer: Outcome) -> Outcome:
    """μ_X : T_Δ T_Δ(X) -> T_Δ(X) — (1.3), by (1.4)'s three displayed cases:

        LIVE(LIVE(x))     |-> LIVE(x)
        LIVE(DISP_ω(d))   |-> DISP_ω(d)
        DISP_ω(d)         |-> DISP_ω(d)          <- THE ABSORBING LAW

    "The final line is the absorbing law: once a typed nonlive outcome has occurred, a later
    operation is not run on it." The three cases collapse to two lines of code because the first
    two both unwrap the inner element and the third returns untouched — which is exactly the note's
    "The two unit laws and associativity of μ follow by the three displayed cases"."""
    if not outer.is_live:
        return outer
    if not isinstance(outer.value, Outcome):
        raise PacketShapeRefusal(
            "mu was applied to something that is not an element of T_Delta T_Delta(X): the LIVE "
            "summand of the doubled functor holds an OUTCOME, and this one holds a bare value",
            inner_type=type(outer.value).__name__)
    return outer.value


def map_outcome(carrier_map: Callable[[Any], Any], outcome: Outcome) -> Outcome:
    """T_Δ(f) — (1.2a)'s shape, and (5.2)'s q̂_d = q_d ⊔ id_{D_Δ}: f acts on the LIVE summand and
    the IDENTITY acts on every fixed disposition payload.

    §4.2 is explicit that this identity transport is all Theorem 4.1 permits: "Nonidentity payload
    maps require their own identity, composition, and history-compatibility laws and are outside
    this first doctrine." §5.1 adds that "A separately declared payload quotient may replace the
    identity, but it must then appear in every kernel test below" — it does not, here, so the
    identity is not an approximation but the declared law."""
    if not outcome.is_live:
        return outcome
    return Outcome(LIVE, carrier_map(outcome.value))


# ---- §1.2: L_Δ, the strict typed absorbing prefix algebra ---------------------------------------

@dataclass(frozen=True)
class HistoryStep:
    """One executed operation inside a literal history: its mechanism label and the selected
    provenance fields that bear witness identity (§2.1: "every mechanism label, declaration
    identity, prefix, event order, source owner, and provenance field selected to bear witness
    identity is a component of THIS ONE strict absorbing history object; there is no second,
    unconstrained provenance-composition law")."""
    label: Any
    provenance: Tuple[Any, ...] = ()


@dataclass(frozen=True)
class History:
    """ℓ ∈ L_Δ (§1.2): a complete selected literal executed history.

      steps          the ordered executed operation labels with their provenance
      source_color   src_L(ℓ) ∈ C
      end            end_L(ℓ) ∈ C ⊔ D_Δ, discriminated: ("COLOR", c) or ("OUTCOME", tag, payload)

    "Equality in L_Δ is the selected mechanism-identity law; endpoint equality is not substituted
    for it" — so this object compares by ALL of its fields, and §1.2's closing sentence ("It does
    not identify independent histories that happen to have the same endpoint") is a structural
    property of the dataclass, not a convention."""
    steps: Tuple[HistoryStep, ...]
    source_color: Any
    end: Tuple[Any, ...]

    @property
    def labels(self) -> Tuple[Any, ...]:
        return tuple(step.label for step in self.steps)

    @property
    def ends_live(self) -> bool:
        return bool(self.end) and self.end[0] == COLOR_END


def color_end(color: Any) -> Tuple[Any, ...]:
    """end_L in C."""
    return (COLOR_END, color)


def outcome_end(outcome: Outcome) -> Tuple[Any, ...]:
    """end_L in D_Δ, carrying the tag AND the retained payload — §1.2: "an endpoint in D_Δ is
    absorbing, including its coproduct tag and retained payload"."""
    return (OUTCOME_END, outcome.tag, outcome.value)


def unit_history(color: Any) -> History:
    """1_c, the empty LIVE history at color c (§1.2), and the history leg of the identity packet
    (3.6). "A partial diagonal would omit sources and fail the unit law. Adding a terminal
    self-loop would create new LIVE continuations and also fail it." (§3.3)"""
    return History(steps=(), source_color=color, end=color_end(color))


def concatenate(first: History, second: History) -> History:
    """k ∘ h in L_Δ, written here in EXECUTION ORDER: `first` ran, then `second`.

    "A composite k∘h is defined only when end_L(h) = src_L(k) ∈ C. Its source is that of h, and its
    endpoint is that of k." (§1.2) A nonlive `first` is ABSORBING and this operation refuses — the
    one place in the module where the absorbing law is enforced rather than merely respected, and
    the reason a carried refusal in (3.2) can never acquire a later label.

    (The note writes the composite ℓ_b ∘ ℓ_a in function order (3.3); the plant's row reads "ba"
    there and `labels == ("a", "b")` here. Same object, opposite reading direction.)"""
    if not first.ends_live:
        raise AbsorbingPrefixRefusal(
            "a nonlive history is absorbing: later operation labels are not appended after it "
            "(section 1.2). The requested concatenation would extend a retained disposition with "
            "an operation that was never run on it",
            end_tag=first.end[1] if len(first.end) > 1 else None,
            requested_labels=second.labels)
    if first.end[1] != second.source_color:
        raise AbsorbingPrefixRefusal(
            "the histories do not meet: a composite is defined only when end_L(h) = src_L(k) in C "
            "(section 1.2)",
            first_end_color=first.end[1], second_source_color=second.source_color)
    return History(steps=first.steps + second.steps,
                   source_color=first.source_color,
                   end=second.end)


# ---- §6.3: the status algebra -------------------------------------------------------------------

@dataclass(frozen=True)
class RequestStatus:
    """§6.3's exact status of a REQUEST, as a typed value with the note's own rendering.

    "Keep existence, representability, and exactness on separate axes." The two rows that matter
    most for the executable side:

      `UNDEFINED(reason)`   — "required graph, payload transport, operation, or square is absent".
                              §4.2: "no failed residual is computed." Nothing was computed and
                              nothing is claimed — the META-LEVEL disposition, stated formally.
      `DEFECT(witness)`     — "supplied typed square fails a named law". Something WAS computed.

    and the epistemic split at the bottom of §6.3: an ordinary-arrow request from a nonrepresentable
    horizontal is "`UNDEFINED` or `RULED_OUT_NONREPRESENTABLE`, according to whether nonexistence
    has merely not been supplied or has been PROVED". `DEFINED_EMPTY_ENTRY`, structural exclusion,
    inhabited refusal, terminality, and numerical VOID "are not aliases for one another"."""
    kind: str
    reason: Optional[str] = None
    witness: Optional[Any] = None

    def render(self) -> str:
        """The note's own printed form: `EXACT`, `EXACT(n)`, `DEFINED_BIRTH(n)`,
        `UNDEFINED(TAG_CHANGE:UNAVAILABLE_TO_LIVE)`, `DEFECT(NON_SURJECTIVE:n)`."""
        return self.kind if self.reason is None else f"{self.kind}({self.reason})"


# ---- §2: typed realized graph packets -----------------------------------------------------------

@dataclass(frozen=True)
class Witness:
    """One γ ∈ Γ_a, carrying the values of all three legs (2.2)/(2.3): s_a(γ) ∈ X_c,
    t_a(γ) ∈ T_Δ(X_d), ℓ_a(γ) ∈ L_Δ. `name` is γ itself — Γ_a is a set, so names are unique."""
    name: Any
    source: Any
    target: Outcome
    history: History


@dataclass(frozen=True)
class GraphPacket:
    """G_a = (Γ_a, s_a, t_a, ℓ_a) : c ⇒ d — the typed realized graph packet (2.1)/(2.2).

    The four §2.1 shape properties are METHODS, not stored flags, because each is a fact about the
    presented witnesses and the note is explicit that they are different: "Thus semantic determinism
    permits nonthin mechanism witnesses ... Raw determinism is the stronger companion condition."
    """
    source_color: Any
    target_color: Any
    source_carrier: Tuple[Any, ...]
    target_carrier: Tuple[Any, ...]
    witnesses: Tuple[Witness, ...]
    signature: OutcomeSignature

    def live_witnesses(self) -> Tuple[Witness, ...]:
        """Γ_a^L = t_a^{-1}(X_d) (2.4)."""
        return tuple(w for w in self.witnesses if w.target.is_live)

    def nonlive_witnesses(self) -> Tuple[Witness, ...]:
        """Γ_a^NL = t_a^{-1}(D_Δ) (2.4)."""
        return tuple(w for w in self.witnesses if not w.target.is_live)

    def attempted_domain(self) -> FrozenSet[Any]:
        """A_a = s_a(Γ_a) ⊆ X_c (2.5)."""
        return frozenset(w.source for w in self.witnesses)

    def live_domain(self) -> FrozenSet[Any]:
        """L_a = s_a(Γ_a^L) ⊆ A_a (2.6). "These sets are different. A source can be attempted and
        return an inhabited nonlive disposition." """
        return frozenset(w.source for w in self.live_witnesses())

    def attempted_source_total(self) -> bool:
        """s_a surjective (§2.1)."""
        return self.attempted_domain() == frozenset(self.source_carrier)

    def witness_thin(self) -> bool:
        """s_a injective (§2.1)."""
        return len({w.source for w in self.witnesses}) == len(self.witnesses)

    def raw_deterministic(self) -> bool:
        """s_a bijective (§2.1) — the strong companion condition of Prop 6.1(1)."""
        return self.attempted_source_total() and self.witness_thin()

    def semantically_deterministic(self) -> bool:
        """"all witnesses over one source have the same value under t_a, even if their histories
        or provenance remain distinct" (§2.1). Strictly weaker than thinness."""
        seen: Dict[Any, Outcome] = {}
        for w in self.witnesses:
            if w.source in seen and seen[w.source] != w.target:
                return False
            seen[w.source] = w.target
        return True

    def unwrapped_live_target(self, witness: Witness) -> Any:
        """t̃_a (§2.1): the unique unwrapped LIVE target leg, t_a|_{Γ^L} = η_{X_d} ∘ t̃_a."""
        if not witness.target.is_live:
            raise PacketShapeRefusal(
                "the unwrapped LIVE target leg is defined on the LIVE summand only (section 2.1)",
                witness_name=witness.name, outcome_tag=witness.target.tag)
        return witness.target.value


# ---- the guards (parameterized functions, poisonable by a gate; §7.82) --------------------------

def _require_finite_carrier(carrier: Tuple[Any, ...], role: str) -> None:
    """A declared carrier is a finite SET presented in an order. The empty case is refused: every
    determinism, saturation, and representability verdict below quantifies over its states."""
    if not carrier:
        raise EmptyDeclarationRefusal(
            f"the declared {role} carrier is empty; every verdict this drawer reports about it is "
            "universally quantified over its states and would come back positive on nothing",
            role=role, size=0)
    try:
        distinct = set(carrier)
    except TypeError as exc:
        raise PacketShapeRefusal(
            f"the declared {role} carrier holds an unhashable state; a carrier is a finite set "
            "presented in an order, and its states index the graph legs", role=role) from exc
    if len(distinct) != len(carrier):
        raise PacketShapeRefusal(f"the declared {role} carrier repeats a state",
                                 role=role, size=len(carrier))


def validate_signature(signature: OutcomeSignature) -> None:
    """Every §1.1 hypothesis on Δ, checked explicitly on the caller's object.

    Ordered so that the RESERVED-TAG check runs before anything else can consume the roster: the
    "not silently inserted" clause is the earliest catch this module can carry (§7.79)."""
    if not signature.tags:
        raise EmptyDeclarationRefusal(
            "the declared nonlive tag roster Omega is empty. T_Delta would be the identity functor "
            "and every claim about the nonlive summand -- the absorbing line of (1.4), the carried "
            "summand Gamma^NL, the branchwise payload congruence of section 5.2, the whole "
            "tag-change locus of section 8 -- would be quantified over nothing",
            part="tags", size=0)
    seen: Dict[str, int] = {}
    for position, tag in enumerate(signature.tags):
        if not isinstance(tag, str) or not tag:
            raise SignatureRefusal("a declared outcome tag is not a nonempty string",
                                   position=position, tag=tag)
        if tag in RESERVED_TAGS:
            raise ReservedTagRefusal(
                "a reserved tag was declared inside Omega. Structural exclusion and numerical VOID "
                "are not silently inserted into that roster (section 0); the structural tag is "
                "adjoined FRESH and outside D_Delta by (2.8), and LIVE names the first summand of "
                "(1.1), not a disposition",
                tag=tag, reserved=tuple(sorted(RESERVED_TAGS)))
        if tag in seen:
            raise SignatureRefusal("a declared outcome tag is repeated in Omega",
                                   tag=tag, positions=(seen[tag], position))
        seen[tag] = position

    for tag in signature.tags:
        if tag not in signature.payloads:
            raise SignatureRefusal("a declared tag has no declared payload set D_omega", tag=tag)
        payload_set = signature.payloads[tag]
        try:
            members = frozenset(payload_set)
        except TypeError as exc:
            raise SignatureRefusal("a declared payload set holds an unhashable payload",
                                   tag=tag) from exc
        if not members:
            raise EmptyDeclarationRefusal(
                "a declared tag has an EMPTY payload set. Section 1.1: UNAVAILABLE and REFUSAL are "
                "inhabited semantic outcomes ONLY when their payloads were declared -- an "
                "uninhabited tag can never be witnessed, yet it still counts at every roster "
                "cardinality site (section 7.83's phantom component)",
                tag=tag, size=0)

    extra = tuple(sorted(str(t) for t in signature.payloads if t not in signature.tags))
    if extra:
        raise SignatureRefusal(
            "a payload set was declared for a tag that is not in Omega; the roster is the "
            "authority and an undeclared payload family would never be reachable",
            undeclared_tags=extra)

    for i, left in enumerate(signature.tags):
        for right in signature.tags[i + 1:]:
            shared = frozenset(signature.payloads[left]) & frozenset(signature.payloads[right])
            if shared:
                raise SignatureRefusal(
                    "two declared payload sets are not disjoint (section 1.1 requires pairwise "
                    "disjoint D_omega). Overlapping payloads make two dispositions confusable, so "
                    "(1.1) is not a coproduct and two different refusal reasons can be hidden by "
                    "one value",
                    tags=(left, right), n_shared=len(shared))


def _require_typed_outcome(outcome: Any, signature: OutcomeSignature,
                           target_carrier: Tuple[Any, ...], where: str) -> None:
    """An element of T_Δ(X_d) is either LIVE(x) with x ∈ X_d or DISP_ω(d) with ω ∈ Ω and d ∈ D_ω.
    Anything else is a forged tag or a forged payload."""
    if not isinstance(outcome, Outcome):
        raise PacketShapeRefusal("a target leg value is not a typed Outcome",
                                 where=where, value_type=type(outcome).__name__)
    if outcome.is_live:
        if outcome.value not in target_carrier:
            raise PacketShapeRefusal(
                "a LIVE outcome names a state outside the declared target carrier X_d",
                where=where, state=outcome.value)
        return
    if not signature.declares(outcome.tag):
        raise PacketShapeRefusal(
            "an outcome carries a tag the declared signature never admitted. The roster is fixed "
            "before composition ((0.2)); a forged tag would compose, descend, and be counted on a "
            "declaration that does not contain it",
            where=where, tag=outcome.tag, declared=signature.tags)
    if outcome.value not in frozenset(signature.payloads[outcome.tag]):
        raise PacketShapeRefusal(
            "a disposition carries a payload outside its declared D_omega",
            where=where, tag=outcome.tag, payload=outcome.value)


def _require_history_typing(witness: Witness, source_color: Any, target_color: Any) -> None:
    """(2.4h), the fiberwise boundary law — the review's final load-bearing repair.

    "The graph and history typings are required to agree fiberwise ... In the nonlive case the
    second line requires equality of the actual tagged disposition payload, not merely equality of
    a generic nonlive label. A tuple failing (2.4h) is not a typed graph packet." """
    history = witness.history
    if history.source_color != source_color:
        raise HistoryTypingRefusal(
            "a witness history does not start at the graph's declared source color (2.4h)",
            witness_name=witness.name, declared_color=source_color,
            history_color=history.source_color)
    expected = color_end(target_color) if witness.target.is_live else outcome_end(witness.target)
    if history.end != expected:
        raise HistoryTypingRefusal(
            "a witness history does not end at the endpoint (2.4h) requires. A LIVE witness must "
            "end at the declared target color; a nonlive witness must end at the EXACT tagged "
            "disposition payload, not at a generic nonlive label",
            witness_name=witness.name, expected_end=expected, actual_end=history.end)


def validate_packet(packet: GraphPacket) -> None:
    """Every §2 hypothesis on G_a, checked explicitly. Ordered so each check runs on data the
    earlier ones have made well formed — the signature before any outcome is typed against it, and
    the carriers before any leg is read into them."""
    validate_signature(packet.signature)
    _require_finite_carrier(packet.source_carrier, "source")
    _require_finite_carrier(packet.target_carrier, "target")
    if not packet.witnesses:
        raise EmptyDeclarationRefusal(
            "the declared witness set Gamma_a is empty. A typed REALIZED graph with no witness has "
            "empty attempted domain, and the shape verdicts below -- witness thinness, semantic "
            "determinism, the partial-graph representability of Prop 6.1(2) -- are quantified over "
            "witnesses and all return positively on nothing (section 7.80)",
            part="witnesses", size=0)

    names: Dict[Any, int] = {}
    for position, witness in enumerate(packet.witnesses):
        if not isinstance(witness, Witness):
            raise PacketShapeRefusal("a declared witness is not a typed Witness",
                                     position=position, value_type=type(witness).__name__)
        if witness.name in names:
            raise PacketShapeRefusal(
                "a witness name is repeated; Gamma_a is a SET, and a repeat would double-count "
                "every multiplicity read (3.5) while leaving the thin support unchanged",
                witness_name=witness.name, positions=(names[witness.name], position))
        names[witness.name] = position
        if witness.source not in packet.source_carrier:
            raise PacketShapeRefusal(
                "a witness source lies outside the declared source carrier X_c",
                witness_name=witness.name, source=witness.source)
        _require_typed_outcome(witness.target, packet.signature, packet.target_carrier,
                               where=f"witness {witness.name!r}")
        if not isinstance(witness.history, History):
            raise PacketShapeRefusal("a witness history leg is not a typed History",
                                     witness_name=witness.name)
        _require_history_typing(witness, packet.source_color, packet.target_color)

    _require_live_split(packet.witnesses, packet.live_witnesses(), packet.nonlive_witnesses())


def _require_live_split(witnesses: Tuple[Witness, ...], live: Tuple[Witness, ...],
                        nonlive: Tuple[Witness, ...]) -> None:
    """(2.4): Γ_a = Γ_a^L ⊔ Γ_a^NL is a PARTITION. An integrity identity, not input validation —
    both halves are computed by this drawer from one witness tuple, so a disagreement is the
    instrument reading wrong. Takes the three pieces rather than the packet so a gate can feed it
    a poisoned split directly (§7.82)."""
    require(len(live) + len(nonlive) == len(witnesses) and not (set(live) & set(nonlive))
            and set(live) | set(nonlive) == set(witnesses),
            DeclarationGraphIntegrityError,
            "Gamma_a = Gamma_a^L (disjoint union) Gamma_a^NL is a partition of the witness set "
            "((2.4): Gamma^L = t^-1(X_d), Gamma^NL = t^-1(D_Delta))",
            "the LIVE and nonlive summands do not partition the declared witnesses",
            n_total=len(witnesses), n_live=len(live), n_nonlive=len(nonlive))


# ---- §2.2: the semantic outcome map and its structural completion -------------------------------

def outcome_map(packet: GraphPacket) -> Dict[Any, Outcome]:
    """Θ_a : A_a -> T_Δ(X_d) (2.7), defined on the ATTEMPTED domain.

    "If A_a = X_c, this is a totalized semantic map. If A_a ⊊ X_c, it is an honest partial map with
    semantic nonlive values still retained on A_a \\ L_a." """
    validate_packet(packet)
    if not packet.semantically_deterministic():
        offending = _first_semantic_conflict(packet)
        raise NondeterminismRefusal(
            "the graph is not semantically deterministic, so Theta_a (2.7) is not well defined. "
            "Two witnesses over one source carry different tagged outcomes. A graph that becomes "
            "deterministic only after a target quotient does not define the raw map and is not "
            "silently included in Theorem 5.1 (section 2.1)",
            source=offending[0], outcomes=(offending[1].render(), offending[2].render()))
    return {w.source: w.target for w in packet.witnesses}


def _first_semantic_conflict(packet: GraphPacket) -> Tuple[Any, Outcome, Outcome]:
    seen: Dict[Any, Outcome] = {}
    for w in packet.witnesses:
        if w.source in seen and seen[w.source] != w.target:
            return (w.source, seen[w.source], w.target)
        seen[w.source] = w.target
    raise PacketShapeRefusal("no semantic conflict exists on this packet")


def structural_completion(packet: GraphPacket,
                          operation: Any) -> Dict[Any, Any]:
    """Θ_a^∂ : X_c -> T_Δ(X_d) ⊔ {∂_a} (2.8).

    Returns a total map whose values outside A_a are `StructuralExclusion(operation)` — a DIFFERENT
    TYPE from every Outcome, because "it is not a claim that exclusion is an operational outcome".
    Used only as a descent DETECTOR (§5.2: "For a proper attempted domain, structural completion is
    merely a descent detector")."""
    theta = outcome_map(packet)
    excluded = StructuralExclusion(operation)
    return {x: theta.get(x, excluded) for x in packet.source_carrier}


def source_status(packet: GraphPacket, source: Any) -> RequestStatus:
    """§6.3's status of one source row: `STRUCTURALLY_EXCLUDED` outside A_a, otherwise the
    disposition it actually returned. The two are "not aliases for one another"."""
    validate_packet(packet)
    if source not in packet.source_carrier:
        raise PacketShapeRefusal("the requested source is outside the declared carrier X_c",
                                 source=source)
    if source not in packet.attempted_domain():
        return RequestStatus(STATUS_STRUCTURALLY_EXCLUDED, reason=str(source))
    outcomes = {w.target for w in packet.witnesses if w.source == source}
    if len(outcomes) != 1:
        return RequestStatus(STATUS_DEFECT, reason="SEMANTIC_NONDETERMINISM",
                             witness=tuple(sorted(o.render() for o in outcomes)))
    only = next(iter(outcomes))
    return RequestStatus(STATUS_DEFINED, reason=only.render(), witness=only)


# ---- §3: short-circuit horizontal composition ---------------------------------------------------

def identity_packet(color: Any, carrier: Tuple[Any, ...],
                    signature: OutcomeSignature) -> GraphPacket:
    """1_c = (X_c, id_{X_c}, η_{X_c}, 1_c) (3.6) — the FULL LIVE diagonal, with no nonlive
    component and the EMPTY history at every witness.

    "A partial diagonal would omit sources and fail the unit law. Adding a terminal self-loop would
    create new LIVE continuations and also fail it." (§3.3)"""
    validate_signature(signature)
    _require_finite_carrier(carrier, "identity")
    witnesses = tuple(
        Witness(name=("id", color, state), source=state, target=live_outcome(state),
                history=unit_history(color))
        for state in carrier)
    packet = GraphPacket(source_color=color, target_color=color, source_carrier=carrier,
                         target_carrier=carrier, witnesses=witnesses, signature=signature)
    validate_packet(packet)
    return packet


def _require_composable(first: GraphPacket, second: GraphPacket) -> None:
    """(3.1)'s exact middle match, plus (0.2)'s fixed-signature requirement.

    "Equation (3.3) is defined only for an exact middle-carrier match. Quotient relational
    composition before raw descent would permit unrealized middle matches and is not substituted
    for (3.1)." """
    if first.target_color != second.source_color:
        raise ComposabilityRefusal(
            "the middle COLOR does not match: a : c => d composes with b : d => e only",
            first_target_color=first.target_color, second_source_color=second.source_color)
    if tuple(first.target_carrier) != tuple(second.source_carrier):
        raise ComposabilityRefusal(
            "the middle CARRIER does not match. (3.1) is a fiber product over the actual X_d, and "
            "composing over two different declared middles would admit unrealized middle matches",
            first_target_carrier=first.target_carrier,
            second_source_carrier=second.source_carrier)
    if first.signature != second.signature:
        raise ComposabilityRefusal(
            "the two packets carry different outcome signatures. The global signature Delta is "
            "fixed BEFORE any horizontal composition is formed ((0.2)); composing across two "
            "rosters would deliver a tag to a consumer that never declared it",
            first_tags=first.signature.tags, second_tags=second.signature.tags)


def short_circuit_compose(first: GraphPacket, second: GraphPacket) -> GraphPacket:
    """Γ_{b⋆a} = (Γ_a^L ×_{X_d} Γ_b) ⊔ Γ_a^NL — the boxed composite (0.3), by (3.1)/(3.2)/(3.3).

    `first` is a : c ⇒ d and `second` is b : d ⇒ e; the result is b ⋆ a : c ⇒ e.

    "Thus a LIVE a-witness may continue through b, while an earlier nonlive result short-circuits
    and retains its ORIGINAL payload, prefix, and provenance." (§0) The carried summand keeps the
    witness OBJECT — same source, same target, same history — which is the strongest available
    statement of (3.2): there is no code path on which a later label reaches it, because the
    witness is not rebuilt at all.

    "If β is nonlive, its payload remains the final outcome, but its history correctly includes the
    preceding LIVE a-witness. If γ is nonlive, no b-data is appended." (§3.1)"""
    validate_packet(first)
    validate_packet(second)
    _require_composable(first, second)

    by_source: Dict[Any, List[Witness]] = {}
    for beta in second.witnesses:
        by_source.setdefault(beta.source, []).append(beta)

    composed: List[Witness] = []
    for gamma in first.witnesses:
        if not gamma.target.is_live:
            composed.append(gamma)                       # (3.2): carried unchanged, ell included
            continue
        middle = first.unwrapped_live_target(gamma)      # t̃_a(γ) = s_b(β) is the (3.1) pullback
        for beta in by_source.get(middle, ()):
            composed.append(Witness(
                name=(gamma.name, beta.name),
                source=gamma.source,                     # (3.3) s_{b⋆a}(γ,β) = s_a(γ)
                target=beta.target,                      # (3.3) t_{b⋆a}(γ,β) = t_b(β)
                history=concatenate(gamma.history, beta.history)))   # (3.3) ℓ_b ∘ ℓ_a

    packet = GraphPacket(source_color=first.source_color, target_color=second.target_color,
                         source_carrier=first.source_carrier,
                         target_carrier=second.target_carrier,
                         witnesses=tuple(composed), signature=first.signature)
    validate_packet(packet)
    return packet


def request_composite(first: Optional[GraphPacket],
                      second: Optional[GraphPacket]) -> RequestStatus:
    """§6.3's status of a REQUESTED composite, without forming it.

    §7.4's seventh control, verbatim: "omit G_b or its payload | requested composite is `UNDEFINED`,
    not `DEFECT`". A missing object is an absence, and §4.2 spells out the consequence — "no failed
    residual is computed". This is the meta-level disposition stated on the FORMAL side, and it is
    why the executable's typed refusal and this status are the same act at two rungs."""
    absent = tuple(name for name, value in (("first", first), ("second", second))
                   if value is None)
    if absent:
        return RequestStatus(STATUS_UNDEFINED, reason="ABSENT_GRAPH:" + ",".join(absent),
                             witness=absent)
    try:
        _require_composable(first, second)               # type: ignore[arg-type]
    except ComposabilityRefusal as exc:
        return RequestStatus(STATUS_UNDEFINED, reason="NOT_COMPOSABLE", witness=exc.code)
    return RequestStatus(STATUS_DEFINED)


def kleisli_outcome_map(first: GraphPacket, second: GraphPacket) -> Dict[Any, Outcome]:
    """Θ_{b⋆a} = μ_{X_e} ∘ T_Δ(Θ_b) ∘ Θ_a — Lemma 3.1 (3.4), computed the OTHER way.

    This is the second route of the drawer's central identity: `outcome_map(short_circuit_compose
    (a, b))` builds the composite witness set first and reads the outcome off it; this function
    never forms a composite at all and composes the two semantic maps in the Kleisli category of
    T_Δ. Lemma 3.1 proves they agree, and `_require_kleisli_agreement` enforces it at the integrity
    rung.

    Requires both packets attempted-source total, as Lemma 3.1 does."""
    theta_a = outcome_map(first)
    theta_b = outcome_map(second)
    _require_composable(first, second)
    if not (first.attempted_source_total() and second.attempted_source_total()):
        raise PacketShapeRefusal(
            "Lemma 3.1 assumes both graphs are attempted-source total; the Kleisli composite is "
            "the TOTALIZED semantic outcome and is not claimed on a proper attempted domain",
            first_total=first.attempted_source_total(),
            second_total=second.attempted_source_total())
    out: Dict[Any, Outcome] = {}
    for x, outcome in theta_a.items():
        lifted = map_outcome(lambda y: theta_b[y], outcome)   # T_Δ(Θ_b) applied to Θ_a(x)
        out[x] = absorbing_multiply(lifted)                   # μ
    return out


def _require_kleisli_agreement(route_formed: Mapping[Any, Outcome],
                               route_kleisli: Mapping[Any, Outcome]) -> None:
    """Lemma 3.1 (3.4) as an INTEGRITY identity on this drawer's own output: the outcome map read
    off the formed composite equals the Kleisli composite of the two semantic maps.

    The two routes share the plant and share no algorithm — one builds a witness set by fiber
    product and reads it; the other never forms a witness. This is the `QuotientResult.agree`
    pattern (§7.75) at this drawer's grain, and it is what catches a broken absorbing law: appending
    b to a carried nonlive witness changes route A and cannot change route B.

    Takes the two computed maps, not the packets, so a gate can feed it a poisoned pair (§7.82)."""
    disagreement = tuple(sorted(
        (str(x), route_formed[x].render(), route_kleisli[x].render())
        for x in set(route_formed) | set(route_kleisli)
        if route_formed.get(x) != route_kleisli.get(x)))
    require(not disagreement, DeclarationGraphIntegrityError,
            "the formed composite's totalized outcome equals the Kleisli composite "
            "mu . T_Delta(Theta_b) . Theta_a (Lemma 3.1 (3.4))",
            "the two independent routes to the composite semantic outcome disagree",
            n_disagreements=len(disagreement), first_disagreement=disagreement[:1])


def multiplicity(packet: GraphPacket) -> Dict[Tuple[Any, Outcome], int]:
    """m_a(x, z): the number of witnesses from source x to outcome z — the counting function
    (3.5) is stated in."""
    counts: Dict[Tuple[Any, Outcome], int] = {}
    for w in packet.witnesses:
        key = (w.source, w.target)
        counts[key] = counts.get(key, 0) + 1
    return counts


def predicted_multiplicity(first: GraphPacket,
                           second: GraphPacket) -> Dict[Tuple[Any, Outcome], int]:
    """(3.5) verbatim, computed WITHOUT forming the composite:

        m_{b⋆a}(x,z) = m_a^nl(x,z) + Σ_{y ∈ X_d} m_a(x,y) · m_b(y,z)

    "Thus semantic determinism composes while provenance multiplicity may multiply." Exact integer
    arithmetic; the sum ranges over the declared middle carrier only."""
    _require_composable(first, second)
    m_a = multiplicity(first)
    m_b = multiplicity(second)
    out: Dict[Tuple[Any, Outcome], int] = {}
    for (x, z), count in m_a.items():
        if not z.is_live:
            out[(x, z)] = out.get((x, z), 0) + count       # m_a^nl(x,z)
    for (x, live_z), left in m_a.items():
        if not live_z.is_live:
            continue
        y = live_z.value
        for (source_y, z), right in m_b.items():
            if source_y != y:
                continue
            out[(x, z)] = out.get((x, z), 0) + left * right
    return out


def _require_multiplicity_law(formed: Mapping[Tuple[Any, Outcome], int],
                              predicted: Mapping[Tuple[Any, Outcome], int]) -> None:
    """(3.5) as an integrity identity: the formed composite's witness counts equal the predicted
    ones. Catches provenance loss (a dropped carried witness) that the SEMANTIC tie cannot see,
    because erasing one of two witnesses over a source leaves the outcome map identical — §7.4's
    fourth control, "thin behavior unchanged; provenance packet changed".

    Takes the two count maps, not the packets, so a gate can feed it poison (§7.82)."""
    mismatched = tuple(sorted(
        (str(x), z.render(), formed.get((x, z), 0), predicted.get((x, z), 0))
        for x, z in set(formed) | set(predicted)
        if formed.get((x, z), 0) != predicted.get((x, z), 0)))
    require(not mismatched, DeclarationGraphIntegrityError,
            "the formed composite's witness multiplicities equal the (3.5) law "
            "m_{b*a}(x,z) = m_a^nl(x,z) + sum_y m_a(x,y) m_b(y,z)",
            "the composite lost or invented provenance witnesses",
            n_mismatched=len(mismatched), first_mismatch=mismatched[:1])


def semantic_rows(packet: GraphPacket) -> FrozenSet[Tuple[Any, Outcome, History]]:
    """The (source, typed target, COMPLETE history) rows of a packet — the object the unitors (3.7)
    and the associator (3.8) are canonical bijections OF. History is compared in full, so a unit
    law that held only up to endpoint equality would fail here (§1.2)."""
    return frozenset((w.source, w.target, w.history) for w in packet.witnesses)


def flattened_normal_form(first: GraphPacket, second: GraphPacket,
                          third: GraphPacket) -> Dict[str, Tuple[Tuple[Any, Outcome, History], ...]]:
    """(0.4)'s three-summand canonical decomposition of a triple composite, computed DIRECTLY:

        Γ_a^NL ⊔ (Γ_a^L ×_{X_d} Γ_b^NL) ⊔ (Γ_a^L ×_{X_d} Γ_b^L ×_{X_e} Γ_c)

    matching §3.3's three cases: "1. a is nonlive; 2. a is LIVE and b is nonlive; or 3. a, b are
    LIVE and the g-outcome is retained." This is a THIRD route, independent of both bracketings —
    "both bracketings canonically map to the three-summand normal form".

    The summands are returned WITH MULTIPLICITY (tuples, not sets), because (0.4) is a coproduct of
    WITNESS sets: two provenance-distinct witnesses may carry the same flattened row, and collapsing
    to a set here would silently pay for the loss the (3.5) multiplicity law exists to catch."""
    validate_packet(first)
    validate_packet(second)
    validate_packet(third)
    _require_composable(first, second)
    _require_composable(second, third)

    a_nonlive = tuple((w.source, w.target, w.history) for w in first.nonlive_witnesses())
    b_by_source: Dict[Any, List[Witness]] = {}
    for beta in second.witnesses:
        b_by_source.setdefault(beta.source, []).append(beta)
    g_by_source: Dict[Any, List[Witness]] = {}
    for g in third.witnesses:
        g_by_source.setdefault(g.source, []).append(g)

    live_nonlive: List[Tuple[Any, Outcome, History]] = []
    live_live_third: List[Tuple[Any, Outcome, History]] = []
    for gamma in first.live_witnesses():
        for beta in b_by_source.get(first.unwrapped_live_target(gamma), ()):
            joined = concatenate(gamma.history, beta.history)
            if not beta.target.is_live:
                live_nonlive.append((gamma.source, beta.target, joined))
                continue
            for g in g_by_source.get(second.unwrapped_live_target(beta), ()):
                live_live_third.append(
                    (gamma.source, g.target, concatenate(joined, g.history)))
    return {
        "a_nonlive": a_nonlive,
        "a_live_b_nonlive": tuple(live_nonlive),
        "a_live_b_live_third": tuple(live_live_third),
    }


def _require_flattened_associativity(
        left_packet: GraphPacket, right_packet: GraphPacket,
        summands: Mapping[str, Tuple[Tuple[Any, Outcome, History], ...]]) -> None:
    """(3.8)'s associator as an integrity identity: both bracketings and the direct (0.4) normal
    form give the SAME flattened rows, case for case and witness for witness.

    "The bijection is the identity on the flattened witness history. Associativity in L_Δ makes its
    labels equal." This compares COMPLETE histories, so it is the strict-provenance check, not
    endpoint equality. Takes the two formed bracketings and the direct summands, so a gate can feed
    it a poisoned normal form (§7.82)."""
    left, right = semantic_rows(left_packet), semantic_rows(right_packet)
    sizes = tuple(len(part) for part in summands.values())
    direct_rows: List[Tuple[Any, Outcome, History]] = []
    for part in summands.values():
        direct_rows.extend(part)
    counted = (sum(sizes) == len(direct_rows) == len(left_packet.witnesses)
               == len(right_packet.witnesses))
    require(left == right == frozenset(direct_rows) and counted,
            DeclarationGraphIntegrityError,
            "both bracketings of a triple composite equal the (0.4) flattened three-summand "
            "normal form, case for case and witness for witness (section 3.3's three cases)",
            "the associator is not the identity on the flattened witness history",
            n_left=len(left), n_right=len(right), n_direct=len(direct_rows),
            summand_sizes=sizes, n_left_witnesses=len(left_packet.witnesses))


def check_composite(first: GraphPacket, second: GraphPacket) -> GraphPacket:
    """Form b ⋆ a and enforce BOTH composition identities on the result — the supported entry when
    a caller wants the composite certified rather than merely computed."""
    composite = short_circuit_compose(first, second)
    _require_multiplicity_law(multiplicity(composite), predicted_multiplicity(first, second))
    if first.attempted_source_total() and second.attempted_source_total():
        _require_kleisli_agreement(outcome_map(composite), kleisli_outcome_map(first, second))
    return composite


def check_triple_composite(first: GraphPacket, second: GraphPacket,
                           third: GraphPacket) -> GraphPacket:
    """Form the triple composite both ways and enforce (3.8)'s associator against (0.4)'s direct
    normal form — three routes to one flattened witness record."""
    left_packet = short_circuit_compose(short_circuit_compose(first, second), third)
    right_packet = short_circuit_compose(first, short_circuit_compose(second, third))
    _require_flattened_associativity(left_packet, right_packet,
                                     flattened_normal_form(first, second, third))
    return left_packet


# ---- §5: exact quotient descent -----------------------------------------------------------------

@dataclass(frozen=True)
class RealizedQuotient:
    """q : X ↠ Y (5.1), presented as a total class map on a declared finite carrier. Surjective
    onto its declared image by construction; `classes` IS q, and E = ker q is read from it."""
    carrier: Tuple[Any, ...]
    classes: Mapping[Any, Any]

    def image(self) -> Tuple[Any, ...]:
        """Y, in first-appearance order."""
        out: List[Any] = []
        for x in self.carrier:
            y = self.classes[x]
            if y not in out:
                out.append(y)
        return tuple(out)

    def fiber(self, y: Any) -> FrozenSet[Any]:
        return frozenset(x for x in self.carrier if self.classes[x] == y)

    def related(self, left: Any, right: Any) -> bool:
        """x E x' — membership in ker q."""
        return self.classes[left] == self.classes[right]


def validate_quotient(quotient: RealizedQuotient, carrier: Tuple[Any, ...], role: str) -> None:
    """A declared quotient is TOTAL on the carrier it is declared over, and that carrier is the
    packet's own. A missing class at a single state silently changes E and every kernel test."""
    _require_finite_carrier(quotient.carrier, f"{role} quotient")
    if tuple(quotient.carrier) != tuple(carrier):
        raise QuotientRefusal(
            "the declared quotient is over a different carrier than the packet's",
            role=role, quotient_carrier=quotient.carrier, packet_carrier=carrier)
    missing = tuple(x for x in quotient.carrier if x not in quotient.classes)
    if missing:
        raise QuotientRefusal(
            "the declared quotient is not total on its carrier; (5.1) asks for a surjection, and "
            "an undefined class silently changes ker q and every kernel test below",
            role=role, n_missing=len(missing), missing=missing[:4])


@dataclass(frozen=True)
class DescentResult:
    """Theorem 5.1's verdict, with §5.2's branchwise expansion as separate typed fields.

      verdict                 a value from DESCENT_VERDICTS
      descends                the domain-exact partial descent (5.3) exists
      domain_saturated        (5.3a)'s cartesian equation A_a = q_c^{-1}(q_c(A_a))
      bare_image_map_exists   a map on q_c(A_a) exists that is representative-independent ON A_a
      enabledness_saturated   §5.2(1): A_a, L_a and every N_{a,ω} are unions of E_c classes
      successor_congruent     §5.2(2): E_c-related LIVE sources have E_d-related successors
      payload_congruent       §5.2(3): E_c-related nonlive sources retain EQUAL payloads
      totalized               A_a = X_c, so (5.6)/(5.7) apply and the structural tag is unnecessary
      descended_domain        q_c(A_a)
      descended_map           the (5.3) map, or None when descent fails
      witness                 the offending pair, when it does

    `bare_image_map_exists` beside `domain_saturated` is the note's §5.1 counterexample made a
    field: "a bare map on the singleton image q_c(A_a) can satisfy (5.3) although A_a is not
    saturated. Such a map is a factorization on an image subset, not an honest descent." """
    verdict: str
    descends: bool
    domain_saturated: bool
    bare_image_map_exists: bool
    enabledness_saturated: bool
    successor_congruent: bool
    payload_congruent: bool
    totalized: bool
    descended_domain: Tuple[Any, ...]
    descended_map: Optional[Mapping[Any, Outcome]]
    witness: Optional[Tuple[Any, ...]]


def descend_outcome_map(packet: GraphPacket, source_quotient: RealizedQuotient,
                        target_quotient: RealizedQuotient) -> DescentResult:
    """Theorem 5.1: the domain-exact partial descent (1) and the totalized criterion (3).

    Named `descend_outcome_map` and not `descend` because `axis_congruence.descend` is live and
    descends a TYPED PARTITION along an axis roster — a different object under the same word
    (§7.71's homonym instrument).

    The order of checks is the note's: (5.3a)'s domain equation first, because "equality of partial
    maps includes equality of their domains", then §5.2's three branchwise conditions in order. The
    FIRST failure is reported with its witness, so a consumer never has to guess which of the three
    congruences broke."""
    theta = outcome_map(packet)
    validate_quotient(source_quotient, packet.source_carrier, "source")
    validate_quotient(target_quotient, packet.target_carrier, "target")

    attempted = packet.attempted_domain()
    descended_domain = tuple(y for y in source_quotient.image()
                             if source_quotient.fiber(y) & attempted)
    saturated_preimage = frozenset(
        x for x in packet.source_carrier if source_quotient.classes[x] in descended_domain)
    domain_saturated = saturated_preimage == attempted

    def descended_outcome(x: Any) -> Outcome:
        return map_outcome(lambda state: target_quotient.classes[state], theta[x])

    # A bare map on q_c(A_a): representative-independence ON THE ATTEMPTED DOMAIN ONLY. It can hold
    # while saturation fails -- section 5.1's essential counterexample.
    bare_ok = True
    bare_seen: Dict[Any, Outcome] = {}
    for x in sorted(attempted, key=repr):
        key = source_quotient.classes[x]
        value = descended_outcome(x)
        if key in bare_seen and bare_seen[key] != value:
            bare_ok = False
        bare_seen.setdefault(key, value)

    # section 5.2(1): A_a, L_a and every N_{a,omega} are unions of E_c classes.
    live_domain = packet.live_domain()
    # Keys are TUPLES, never bare strings: a caller may legitimately declare an outcome tag named
    # "A_a", and a string-keyed branch table would then silently drop one of the two branches.
    branches: Dict[Any, FrozenSet[Any]] = {("domain", "A_a"): attempted,
                                           ("live", "L_a"): live_domain}
    for tag in packet.signature.tags:
        branches[("tag", tag)] = frozenset(x for x, o in theta.items() if o.tag == tag)
    enabledness_witness: Optional[Tuple[Any, ...]] = None
    for label, subset in branches.items():
        for x in subset:
            for other in source_quotient.fiber(source_quotient.classes[x]):
                if other not in subset:
                    enabledness_witness = (label, x, other)
                    break
            if enabledness_witness is not None:
                break
        if enabledness_witness is not None:
            break

    # section 5.2(2)/(3): successor congruence on L_a, payload congruence on each N_{a,omega}.
    successor_witness: Optional[Tuple[Any, ...]] = None
    payload_witness: Optional[Tuple[Any, ...]] = None
    ordered = sorted(attempted, key=repr)
    for i, x in enumerate(ordered):
        for other in ordered[i + 1:]:
            if not source_quotient.related(x, other):
                continue
            left, right = theta[x], theta[other]
            if left.is_live and right.is_live:
                if target_quotient.classes[left.value] != target_quotient.classes[right.value]:
                    successor_witness = successor_witness or (x, other, left.value, right.value)
            elif not left.is_live and not right.is_live and left.tag == right.tag:
                if left.value != right.value:
                    payload_witness = payload_witness or (x, other, left.value, right.value)

    enabledness = enabledness_witness is None
    successor = successor_witness is None
    payload = payload_witness is None
    descends = domain_saturated and enabledness and successor and payload

    if not domain_saturated:
        verdict, witness = DESCENT_DOMAIN_UNSATURATED, tuple(sorted(
            (str(x) for x in saturated_preimage - attempted)))[:4]
    elif not enabledness:
        verdict, witness = DESCENT_ENABLEDNESS, enabledness_witness
    elif not successor:
        verdict, witness = DESCENT_SUCCESSOR, successor_witness
    elif not payload:
        verdict, witness = DESCENT_PAYLOAD, payload_witness
    else:
        verdict, witness = DESCENT_EXACT, None

    descended_map = ({y: descended_outcome(next(iter(source_quotient.fiber(y) & attempted)))
                      for y in descended_domain} if descends else None)
    return DescentResult(
        verdict=verdict, descends=descends, domain_saturated=domain_saturated,
        bare_image_map_exists=bare_ok, enabledness_saturated=enabledness,
        successor_congruent=successor, payload_congruent=payload,
        totalized=attempted == frozenset(packet.source_carrier),
        descended_domain=descended_domain, descended_map=descended_map, witness=witness)


def _require_descent_commutes(descended_composite: DescentResult, descended_first: DescentResult,
                              descended_second: DescentResult) -> None:
    """Proposition 5.2 (5.9) as an integrity identity — the SECOND two-route tie:

        Θ̄_{b⋆a} = μ_{Y_e} ∘ T_Δ(Θ̄_b) ∘ Θ̄_a

    Route A descends the raw composite; route B descends each factor and Kleisli-composes at the
    quotient grain. "This proposition uses the realized raw middle match before quotienting. It does
    not authorize free relational composition on quotient endpoints."

    Takes the three computed descents so a gate can feed it poison (§7.82)."""
    # Theorem 5.1(3) -- the TOTALIZED criterion -- is the hypothesis Proposition 5.2 names, so the
    # totality half is required beside the descent half. It is also what makes the route-B lookup
    # below a declared-roster read rather than an untyped crash site (SS7.86).
    require(all(result.descends and result.totalized for result in
                (descended_composite, descended_first, descended_second)),
            DeclarationGraphIntegrityError,
            "Proposition 5.2 assumes Theorem 5.1(3) -- source-total, exactly descending -- for "
            "both factors and the composite",
            "a descent hypothesis of Proposition 5.2 is unmet on this presentation",
            composite_verdict=descended_composite.verdict,
            first_verdict=descended_first.verdict, second_verdict=descended_second.verdict,
            totalized=(descended_composite.totalized, descended_first.totalized,
                       descended_second.totalized))
    route_a = dict(descended_composite.descended_map or {})
    theta_b = dict(descended_second.descended_map or {})
    route_b = {y: absorbing_multiply(map_outcome(lambda z: theta_b[z], outcome))
               for y, outcome in (descended_first.descended_map or {}).items()}
    require(route_a == route_b, DeclarationGraphIntegrityError,
            "descent commutes with short-circuit composition (Proposition 5.2 (5.9))",
            "the descended composite disagrees with the Kleisli composite of the descended factors",
            n_route_a=len(route_a), n_route_b=len(route_b))


def check_descent_commutes(first: GraphPacket, second: GraphPacket,
                           source_quotient: RealizedQuotient, middle_quotient: RealizedQuotient,
                           target_quotient: RealizedQuotient) -> DescentResult:
    """Proposition 5.2 (5.9), computed both ways and enforced. Returns the descended composite."""
    composite = short_circuit_compose(first, second)
    descended_composite = descend_outcome_map(composite, source_quotient, target_quotient)
    descended_first = descend_outcome_map(first, source_quotient, middle_quotient)
    descended_second = descend_outcome_map(second, middle_quotient, target_quotient)
    _require_descent_commutes(descended_composite, descended_first, descended_second)
    return descended_composite


# ---- §6: the three representability levels ------------------------------------------------------

def raw_proarrow(packet: GraphPacket) -> Dict[Tuple[Any, Outcome], Tuple[Witness, ...]]:
    """P_a(x,z) = {γ : s_a γ = x, t_a γ = z} (6.1), the discrete Set-valued proarrow. Only OCCUPIED
    entries are keyed; an absent key is the empty set, whose status is `DEFINED_EMPTY_ENTRY`."""
    validate_packet(packet)
    out: Dict[Tuple[Any, Outcome], List[Witness]] = {}
    for w in packet.witnesses:
        out.setdefault((w.source, w.target), []).append(w)
    return {key: tuple(value) for key, value in out.items()}


def quotient_proarrow(packet: GraphPacket, source_quotient: RealizedQuotient,
                      target_quotient: RealizedQuotient
                      ) -> Dict[Tuple[Any, Outcome], Tuple[Witness, ...]]:
    """P_a^q(y,z) = {γ : q_c s_a γ = y, q̂_d t_a γ = z} (6.2). q̂_d = T_Δ(q_d) retains disposition
    payloads EXACTLY (5.2), so two different refusal payloads never merge at this grain."""
    validate_packet(packet)
    validate_quotient(source_quotient, packet.source_carrier, "source")
    validate_quotient(target_quotient, packet.target_carrier, "target")
    out: Dict[Tuple[Any, Outcome], List[Witness]] = {}
    for w in packet.witnesses:
        key = (source_quotient.classes[w.source],
               map_outcome(lambda state: target_quotient.classes[state], w.target))
        out.setdefault(key, []).append(w)
    return {key: tuple(value) for key, value in out.items()}


def thin_support(packet: GraphPacket, source_quotient: RealizedQuotient,
                 target_quotient: RealizedQuotient) -> FrozenSet[Tuple[Any, Outcome]]:
    """R_a^q(y,z) = * ⟺ P_a^q(y,z) ≠ ∅ (6.3), the truth-valued support.

    "Erasing that set to its truth value changes the mechanism grain. It is NOT a proof that the
    original witness object was represented." (§6.2)"""
    return frozenset(quotient_proarrow(packet, source_quotient, target_quotient))


@dataclass(frozen=True)
class RepresentabilityReport:
    """Prop 6.1 + Thm 6.2's four levels, kept as four named fields because Thm 10.1(3) says they
    are "pairwise noninterchangeable". `witness_fiber_sizes` is the evidence for the fourth."""
    raw_total_companion: bool
    raw_partial_graph: bool
    quotient_thin_companion: bool
    quotient_witness_companion: bool
    witness_fiber_sizes: Tuple[int, ...]
    occupied_targets_per_source: Mapping[Any, int]
    status: RequestStatus


def raw_representability(packet: GraphPacket) -> Tuple[bool, bool]:
    """Proposition 6.1, both parts: (1) P_a is the companion of a TOTAL function exactly when s_a is
    bijective; (2) G_a is the graph of a PARTIAL function on A_a exactly when s_a is injective.
    Needs no quotient and no occupancy hypothesis."""
    validate_packet(packet)
    return (packet.raw_deterministic(), packet.witness_thin())


def representability(packet: GraphPacket, source_quotient: RealizedQuotient,
                     target_quotient: RealizedQuotient) -> RepresentabilityReport:
    """All four levels. Theorem 6.2's standing hypothesis — "Assume every quotient source row under
    request is occupied" — is CHECKED, and an unoccupied row refuses (§7.80: the theorem does not
    cover that case, and either boolean would be a claim outside it)."""
    entries = quotient_proarrow(packet, source_quotient, target_quotient)
    occupied: Dict[Any, int] = {}
    for (y, _z) in entries:
        occupied[y] = occupied.get(y, 0) + 1
    unoccupied = tuple(sorted((str(y) for y in source_quotient.image() if y not in occupied)))
    if unoccupied:
        raise OccupancyRefusal(
            "Theorem 6.2 assumes every quotient source row under request is occupied; these rows "
            "have no witness at all, so both companion verdicts would be claims outside the "
            "theorem (an inhabitation check is owed by every universally quantified verdict)",
            n_unoccupied=len(unoccupied), unoccupied_rows=unoccupied[:4])

    raw_total, raw_partial = raw_representability(packet)
    thin_companion = all(count == 1 for count in occupied.values())
    fiber_sizes = tuple(sorted(len(v) for v in entries.values()))
    witness_companion = thin_companion and all(len(v) == 1 for v in entries.values())
    status = (RequestStatus(STATUS_DEFINED) if witness_companion
              else RequestStatus(STATUS_DEFINED_NONREPRESENTABLE,
                                 reason="QUOTIENT_WITNESS_FIBER_NOT_SINGLETON",
                                 witness=fiber_sizes))
    return RepresentabilityReport(
        raw_total_companion=raw_total, raw_partial_graph=raw_partial,
        quotient_thin_companion=thin_companion, quotient_witness_companion=witness_companion,
        witness_fiber_sizes=fiber_sizes, occupied_targets_per_source=dict(occupied),
        status=status)


def ordinary_arrow_request(report: RepresentabilityReport, nonexistence_proved: bool
                           ) -> RequestStatus:
    """§6.3's closing sentence, as a typed value: if an ordinary arrow is explicitly requested from
    a nonrepresentable horizontal, the request is "`UNDEFINED` or `RULED_OUT_NONREPRESENTABLE`,
    according to whether nonexistence has merely not been supplied or has been PROVED."

    This is §4 ruling 3's two refusal columns — not-supplied versus proved-impossible — stated by
    the FORMAL side, and the caller must say which it has. The flag is an argument precisely because
    the drawer cannot know: a proof is evidence a consumer holds, not a computation."""
    if report.quotient_witness_companion:
        return RequestStatus(STATUS_DEFINED)
    if nonexistence_proved:
        return RequestStatus(STATUS_RULED_OUT_NONREPRESENTABLE,
                             reason="PROVED", witness=report.witness_fiber_sizes)
    return RequestStatus(STATUS_UNDEFINED, reason="NOT_SUPPLIED",
                         witness=report.witness_fiber_sizes)


def entry_status(entries: Mapping[Tuple[Any, Outcome], Tuple[Witness, ...]],
                 row: Any, column: Outcome) -> RequestStatus:
    """§6.3's `DEFINED_EMPTY_ENTRY` row: "one proarrow entry is the empty set". Distinct by type
    from structural exclusion, from an inhabited refusal, and from numerical VOID."""
    occupants = entries.get((row, column), ())
    if not occupants:
        return RequestStatus(STATUS_DEFINED_EMPTY_ENTRY, reason=f"{row}->{column.render()}")
    return RequestStatus(STATUS_DEFINED, reason=f"{len(occupants)}")


# ---- §8: the support-birth seam -----------------------------------------------------------------

@dataclass(frozen=True)
class DeclarationEndpoint:
    """A declaration endpoint δ with its source-total semantic outcome map E : K -> T_Δ(F) (8.4).

    K is the COMMON request-key carrier and F the LIVE-result carrier. The labels in the note's
    plant "mean only common and new. They carry no CHIDI or Topological Programming semantics"
    (§8.1) — and neither do any keys a caller supplies here."""
    key_carrier: Tuple[Any, ...]
    live_carrier: Tuple[Any, ...]
    outcomes: Mapping[Any, Outcome]
    signature: OutcomeSignature

    def live_support(self) -> FrozenSet[Any]:
        """S^L = {q ∈ K : E(q) is LIVE} — the LIVE support (0.6)."""
        return frozenset(q for q in self.key_carrier if self.outcomes[q].is_live)

    def live_indicator(self) -> Tuple[int, ...]:
        """χ_L E as an exact integer vector over K, in declared key order (8.19)."""
        return tuple(1 if self.outcomes[q].is_live else 0 for q in self.key_carrier)


def validate_endpoint(endpoint: DeclarationEndpoint) -> None:
    """(8.4): E is SOURCE-TOTAL on K, and every value is a typed element of T_Δ(F)."""
    validate_signature(endpoint.signature)
    _require_finite_carrier(endpoint.key_carrier, "request-key")
    _require_finite_carrier(endpoint.live_carrier, "LIVE-result")
    missing = tuple(q for q in endpoint.key_carrier if q not in endpoint.outcomes)
    if missing:
        raise SeamRefusal(
            "the declaration endpoint is not source-total on its request-key carrier ((8.4) "
            "declares E : K -> T_Delta(F) total)",
            n_missing=len(missing), missing_keys=missing[:4])
    for q in endpoint.key_carrier:
        _require_typed_outcome(endpoint.outcomes[q], endpoint.signature, endpoint.live_carrier,
                               where=f"request key {q!r}")


@dataclass(frozen=True)
class ApexRow:
    """One h ∈ B_j with its three projections (8.12): κ(h) the request key, p_-(h) the old outcome,
    p_+(h) the new one."""
    name: Any
    key: Any
    old: Outcome
    new: Outcome


@dataclass(frozen=True)
class ComparisonApex:
    """B_j (8.11) — "an ambient typed correspondence indexed by the common request key, NOT a
    tag-preserving square of Theorem 4.1". A cross-tag row "retains both outcomes and their distinct
    provenance; it is not a function from `UNAVAILABLE` to LIVE and does not assert that the old
    operation was re-executed"."""
    rows: Tuple[ApexRow, ...]

    def keys(self) -> FrozenSet[Any]:
        return frozenset(row.key for row in self.rows)

    def cross_tag_rows(self) -> Tuple[ApexRow, ...]:
        """W_j = {h ∈ B_j : tag p_-(h) ≠ tag p_+(h)} (8.13)."""
        return tuple(row for row in self.rows if row.old.tag != row.new.tag)


def validate_apex(apex: ComparisonApex, old: DeclarationEndpoint,
                  new: DeclarationEndpoint) -> None:
    """The apex is an apex OVER the two declared endpoints: every row's key is in K, and both
    projections agree with the endpoint that declares them. A row projecting an outcome its endpoint
    never declared is a forged witness — it would enter Σ^wit as evidence of a seam that no
    declaration supports."""
    if not apex.rows:
        raise EmptyDeclarationRefusal(
            "the supplied comparison apex has no rows; an empty apex is the ABSENCE of one, and "
            "(8.13)'s witnessed seam is UNDEFINED without it, never empty",
            part="apex", size=0)
    seen: Dict[Any, Any] = {}
    for row in apex.rows:
        if row.name in seen:
            raise SeamRefusal("an apex row name is repeated; B_j is a set", row_name=row.name)
        seen[row.name] = row.key
        if row.key not in old.key_carrier:
            raise SeamRefusal("an apex row names a request key outside K",
                              row_name=row.name, key=row.key)
        if old.outcomes[row.key] != row.old:
            raise SeamRefusal(
                "an apex row's old projection p_- disagrees with the old declaration's own outcome "
                "at that request key; the apex retains the declared outcomes, it does not restate "
                "them",
                row_name=row.name, key=row.key,
                declared=old.outcomes[row.key].render(), projected=row.old.render())
        if new.outcomes[row.key] != row.new:
            raise SeamRefusal(
                "an apex row's new projection p_+ disagrees with the new declaration's own outcome "
                "at that request key",
                row_name=row.name, key=row.key,
                declared=new.outcomes[row.key].render(), projected=row.new.render())


def _require_seam_pair(old: DeclarationEndpoint, new: DeclarationEndpoint) -> None:
    """The two endpoints present ONE seam: the same request carrier, the same signature, and an
    old LIVE support CONTAINED in the new one (ι in (0.6) is an inclusion)."""
    validate_endpoint(old)
    validate_endpoint(new)
    if tuple(old.key_carrier) != tuple(new.key_carrier):
        raise SeamRefusal(
            "the two declaration endpoints declare different request-key carriers; (8.4) compares "
            "two outcome maps on ONE fixed ambient K",
            old_keys=old.key_carrier, new_keys=new.key_carrier)
    if old.signature != new.signature:
        raise SeamRefusal(
            "the two declaration endpoints carry different outcome signatures; the tag-change "
            "locus (8.13) compares tags drawn from one fixed roster",
            old_tags=old.signature.tags, new_tags=new.signature.tags)
    lost = tuple(sorted((str(q) for q in old.live_support() - new.live_support())))
    if lost:
        raise SeamRefusal(
            "the old LIVE support is not contained in the new one, so iota in (0.6) is not an "
            "inclusion. A support DEATH is a different object and this first doctrine does not "
            "cover it",
            n_lost=len(lost), lost_keys=lost[:4])


def endpoint_tag_change_locus(old: DeclarationEndpoint,
                              new: DeclarationEndpoint) -> FrozenSet[Any]:
    """Σ_j^end = {q ∈ K : tag E_-(q) ≠ tag E_+(q)} (8.13).

    "The endpoint tag-change locus Σ^end is COMPUTABLE FROM E_- AND E_+ ALONE." That is why this
    function takes no apex — the two loci have different evidence types and the API must show it."""
    _require_seam_pair(old, new)
    return frozenset(q for q in old.key_carrier
                     if old.outcomes[q].tag != new.outcomes[q].tag)


def witnessed_seam(old: DeclarationEndpoint, new: DeclarationEndpoint,
                   apex: Optional[ComparisonApex]) -> Tuple[FrozenSet[Any], RequestStatus]:
    """Σ_j^wit = κ(W_j) (8.13), with its typed status.

    "The provenance-bearing witnessed seam Σ^wit ADDITIONALLY requires the apex, request matching,
    and both projections ... The two happen to have the same request support in this plant; that
    equality does not identify their evidence types."

    Three cases, kept apart:
      no apex at all            -> UNDEFINED. "If B_j, its request matching, or either provenance
                                   projection is absent, Σ^wit and the witnessed seam diagnostic
                                   are `UNDEFINED`; Σ^end remains an exact endpoint comparison."
      apex missing a Σ^end key  -> UNDEFINED at that key. The REQUEST MATCHING is absent there, so
                                   reporting "no seam" would read an absence as evidence (§7.80's
                                   discipline at the seam grain).
      apex covering Σ^end       -> DEFINED_BIRTH over the witnessed keys.
    """
    locus = endpoint_tag_change_locus(old, new)
    if apex is None:
        return (frozenset(), RequestStatus(STATUS_UNDEFINED, reason="NO_APEX"))
    validate_apex(apex, old, new)
    unmatched = tuple(sorted((str(q) for q in locus - apex.keys())))
    if unmatched:
        return (frozenset(), RequestStatus(STATUS_UNDEFINED,
                                           reason="NO_APEX_ROW:" + ",".join(unmatched),
                                           witness=unmatched))
    seam = frozenset(row.key for row in apex.cross_tag_rows())
    if not seam:
        return (seam, RequestStatus(STATUS_DEFINED, reason="NO_CROSS_TAG_ROW"))
    return (seam, RequestStatus(STATUS_DEFINED_BIRTH,
                                reason=",".join(sorted(str(q) for q in seam)), witness=seam))


def common_square_status(old: DeclarationEndpoint, new: DeclarationEndpoint,
                         live_map: Mapping[Any, Any]) -> RequestStatus:
    """(8.6)/(8.7): on the common restriction K_- = {q : E_-(q) LIVE}, the supplied LIVE comparison
    j must satisfy T_Δ(j) E_-|_{K_-} = E_+|_{K_-}. EXACT when it does, DEFECT with the offending
    key when it does not."""
    _require_seam_pair(old, new)
    common = old.live_support()
    for q in sorted(common, key=repr):
        source_value = old.outcomes[q].value
        if source_value not in live_map:
            return RequestStatus(STATUS_UNDEFINED, reason=f"NO_LIVE_COMPARISON:{q}", witness=q)
        if map_outcome(lambda v: live_map[v], old.outcomes[q]) != new.outcomes[q]:
            return RequestStatus(STATUS_DEFECT, reason=f"COMMON_BRANCH:{q}", witness=q)
    return RequestStatus(STATUS_EXACT)


def full_square_status(old: DeclarationEndpoint, new: DeclarationEndpoint) -> RequestStatus:
    """(8.9): the full ordinary tag-preserving square.

    "any map induced by a LIVE carrier map and identity disposition transport preserves the
    coproduct summands in (1.1)", so a key whose tag changes has no such square. The rendered value
    reproduces the note's own string: `UNDEFINED(TAG_CHANGE:UNAVAILABLE_TO_LIVE)`.

    "Equation (8.9) does not say that the support birth is undefined. It says that the WRONG
    COMPARISON SPECIES -- an ordinary tag-preserving square -- does not exist." """
    locus = endpoint_tag_change_locus(old, new)
    if not locus:
        return RequestStatus(STATUS_EXACT)
    key = sorted(locus, key=repr)[0]
    return RequestStatus(
        STATUS_UNDEFINED,
        reason=f"TAG_CHANGE:{old.outcomes[key].tag}_TO_{new.outcomes[key].tag}",
        witness=tuple(sorted(str(q) for q in locus)))


def live_lift_status(old: DeclarationEndpoint, new: DeclarationEndpoint,
                     key: Any) -> RequestStatus:
    """(8.10): the ordinary LIVE lift at one request key. `UNDEFINED(NO_OLD_LIVE_WITNESS:n)` where
    the old declaration has no LIVE witness to lift — the note's string, verbatim."""
    _require_seam_pair(old, new)
    if key not in old.key_carrier:
        raise SeamRefusal("the requested key is outside the declared request carrier K", key=key)
    if old.outcomes[key].is_live:
        return RequestStatus(STATUS_DEFINED, reason=str(key))
    return RequestStatus(STATUS_UNDEFINED, reason=f"NO_OLD_LIVE_WITNESS:{key}", witness=key)


@dataclass(frozen=True)
class SupportShadow:
    """(0.7)/(0.8) and (8.15)–(8.19): the complete LIVE-support shadow, in exact integers.

    Every field is an integer coordinate or a dimension, so all of it is independent of the declared
    characteristic — which is the executable content of "Let k be a NONZERO field"."""
    old_support: Tuple[Any, ...]
    new_support: Tuple[Any, ...]
    born: Tuple[Any, ...]
    restriction_matrix: Tuple[Tuple[int, ...], ...]
    free_inclusion_matrix: Tuple[Tuple[int, ...], ...]
    kernel_basis: Tuple[Tuple[int, ...], ...]
    kernel_dimension: int
    cokernel_dimension: int
    live_indicator_old: Tuple[int, ...]
    live_indicator_new: Tuple[int, ...]
    live_indicator_difference: Tuple[int, ...]
    born_one_hots_idempotent: bool
    zero_extension_unital: bool
    field_char: int


def _require_nonzero_field(field_char: int) -> None:
    """§8.4's "Let k be a nonzero field": characteristic 0 or prime."""
    if isinstance(field_char, bool) or not isinstance(field_char, int) or field_char < 0:
        raise DeclaredFieldRefusal(
            "the declared field characteristic must be a natural number (0 or a prime)",
            field_char=field_char)
    if field_char == 0:
        return
    # Trial division in EXACT INTEGERS -- no isqrt-by-float anywhere in this module.
    divisor, composite = 2, field_char == 1
    while not composite and divisor * divisor <= field_char:
        composite = field_char % divisor == 0
        divisor += 1
    if composite:
        raise DeclaredFieldRefusal(
            "the declared field characteristic is neither 0 nor prime, so k is not a field "
            "(section 8.4 asks for a NONZERO field)", field_char=field_char)


def support_shadow(old: DeclarationEndpoint, new: DeclarationEndpoint,
                   *, field_char: int = 0) -> SupportShadow:
    """The exact (8.15)–(8.19) arithmetic on the two LIVE supports.

      ι* : k^{S_+} -> k^{S_-} (8.15), the restriction; ι*(e_c) = e_c, ι*(e_n) = 0
      ker ι* = span of the born one-hots (8.16), each idempotent
      ι_* : k[S_-] -> k[S_+] (0.8), the free covariant linearization
      coker ι_* ≅ k[born] (8.18), of dimension |S_+| − |S_-|
      χ_L E_+ − χ_L E_- = the born indicator (8.19)

    "Zero extension supplies a vector-space splitting, but it is NOT called a unital algebra
    section" (§8.4) — `zero_extension_unital` records that, as False, whenever a support is born."""
    _require_seam_pair(old, new)
    _require_nonzero_field(field_char)
    old_support = tuple(q for q in old.key_carrier if q in old.live_support())
    new_support = tuple(q for q in new.key_carrier if q in new.live_support())
    born = tuple(q for q in new_support if q not in frozenset(old_support))

    # iota^*: rows indexed by S_-, columns by S_+ -- the restriction of a function on S_+ to S_-.
    restriction = tuple(tuple(1 if a == b else 0 for b in new_support) for a in old_support)
    # iota_*: rows indexed by S_+, columns by S_- -- the free covariant inclusion of basis vectors.
    free_inclusion = tuple(tuple(1 if a == b else 0 for b in old_support) for a in new_support)
    kernel_basis = tuple(tuple(1 if q == b else 0 for q in new_support) for b in born)

    indicator_old = old.live_indicator()
    indicator_new = new.live_indicator()
    difference = tuple(r - l for l, r in zip(indicator_old, indicator_new))
    # (8.17): the zero extension of the unit of k^{S_-}, written in S_+ coordinates. It is a
    # vector-space section and is unital exactly when nothing was born.
    retained = frozenset(old_support)
    zero_extension_of_unit = tuple(1 if q in retained else 0 for q in new_support)

    shadow = SupportShadow(
        old_support=old_support, new_support=new_support, born=born,
        restriction_matrix=restriction, free_inclusion_matrix=free_inclusion,
        kernel_basis=kernel_basis, kernel_dimension=len(born),
        cokernel_dimension=len(new_support) - len(old_support),
        live_indicator_old=indicator_old, live_indicator_new=indicator_new,
        live_indicator_difference=difference,
        born_one_hots_idempotent=all(all(v * v == v for v in basis) for basis in kernel_basis),
        zero_extension_unital=zero_extension_of_unit == tuple(1 for _ in new_support),
        field_char=field_char)
    _require_split_exact(shadow)
    return shadow


def _require_split_exact(shadow: SupportShadow) -> None:
    """(0.7)/(0.8) as an integrity identity on this drawer's own matrices: ι* kills exactly the born
    one-hots and is surjective; ι_* is injective; and the two dimensions agree with the singleton
    complement decomposition (8.17). "Equations (0.7)--(0.8) are SPLIT SHORT EXACT birth sequences"
    — so a nonzero product, a dimension mismatch, or a nonidempotent one-hot is the instrument
    reading wrong."""
    kills = all(
        all(sum(row[i] * basis[i] for i in range(len(basis))) == 0
            for row in shadow.restriction_matrix)
        for basis in shadow.kernel_basis)
    surjective = all(any(row[i] == 1 for i in range(len(row)))
                     for row in shadow.restriction_matrix)
    injective = all(sum(column) == 1 for column in zip(*shadow.free_inclusion_matrix)) \
        if shadow.old_support else True
    dimensions = (shadow.kernel_dimension == shadow.cokernel_dimension == len(shadow.born)
                  and len(shadow.old_support) + shadow.kernel_dimension
                  == len(shadow.new_support))
    require(kills and surjective and injective and dimensions
            and shadow.born_one_hots_idempotent,
            DeclarationGraphIntegrityError,
            "the complete LIVE-support sequences (0.7)/(0.8) are split short exact: iota^* kills "
            "exactly the born one-hots and is surjective, iota_* is injective, and "
            "dim ker = dim coker = |born| with |S_-| + |born| = |S_+| ((8.16)-(8.18))",
            "the drawer's own support matrices do not form the split exact birth pair",
            n_old=len(shadow.old_support), n_new=len(shadow.new_support),
            n_born=len(shadow.born), kernel_dimension=shadow.kernel_dimension,
            cokernel_dimension=shadow.cokernel_dimension)


def equivalence_request(shadow: SupportShadow) -> RequestStatus:
    """§8.3's last sentence: "If the typed inclusion ι is supplied and someone explicitly requests it
    to be an EQUIVALENCE, that equivalence request has `DEFECT(NON_SURJECTIVE:n)`. The birth
    inclusion itself remains valid."

    DEFECT and not UNDEFINED: the object WAS supplied and a named law fails on it (§6.3)."""
    if not shadow.born:
        return RequestStatus(STATUS_EXACT)
    return RequestStatus(STATUS_DEFECT,
                         reason="NON_SURJECTIVE:" + ",".join(sorted(str(q) for q in shadow.born)),
                         witness=shadow.born)


def four_cell_vector(shadow: SupportShadow) -> Tuple[str, str, str, str]:
    """(9.5), UNCONDITIONALLY and only: `(non-equivalence witnessed, ?, ?, UNDEFINED)`.

    §9.3: "No status is imputed to the marked-algebra, future-module, or path cells." §9.2: the
    rank-one kernel of (9.4) "is NOT a conclusion of (8.18)" — it "requires an orbit-one
    calculation" over a selected future module this drawer does not have and does not construct.

    There is deliberately NO parameter that fills the middle two entries. The second may be labeled
    non-equivalence-witnessed "only under the ADDITIONAL DECLARATION that the packet marked algebra
    is exactly the complete LIVE-support function algebra and that all selected marks and actions
    respect the restriction map (8.15)" — a declaration nothing in this module can make on the
    caller's behalf, so the honest executable answer is the undetermined constant."""
    _require_split_exact(shadow)
    return (("NON_EQUIVALENCE_WITNESSED" if shadow.born else "EQUIVALENCE_NOT_OBSTRUCTED"),
            FOUR_CELL_UNDETERMINED, FOUR_CELL_UNDETERMINED, STATUS_UNDEFINED)


@dataclass(frozen=True)
class SeamReport:
    """(8.14)'s six-axis status vector, plus the two loci and the support shadow it is read from.

    The two loci are SEPARATE FIELDS because §8.3 insists they are separate objects: "The two happen
    to have the same request support in this plant; that equality does not identify their evidence
    types." """
    comparison_apex: RequestStatus
    common_tag_preserving_square: RequestStatus
    endpoint_tag_change_locus: RequestStatus
    witnessed_support_birth_seam: RequestStatus
    full_ordinary_square: RequestStatus
    ordinary_live_lift: RequestStatus
    endpoint_locus: FrozenSet[Any]
    witnessed_locus: FrozenSet[Any]
    shadow: SupportShadow

    def rendered(self) -> Tuple[Tuple[str, str], ...]:
        """The (8.14) table as the note prints it, axis by axis."""
        return (
            ("comparison apex", self.comparison_apex.render()),
            ("common tag-preserving square", self.common_tag_preserving_square.render()),
            ("endpoint tag-change locus", self.endpoint_tag_change_locus.render()),
            ("witnessed support-birth seam", self.witnessed_support_birth_seam.render()),
            ("full ordinary square", self.full_ordinary_square.render()),
            ("ordinary LIVE lift", self.ordinary_live_lift.render()),
        )


def seam_report(old: DeclarationEndpoint, new: DeclarationEndpoint,
                live_map: Mapping[Any, Any], apex: Optional[ComparisonApex] = None,
                *, field_char: int = 0) -> SeamReport:
    """The complete (8.14) status vector for a declared support birth.

    §8.5's MINIMALITY is enforced here as a guard, not assumed: "A proper support birth needs at
    least one born support atom. To demonstrate simultaneously that some old behavior is
    conservatively retained and some support is born, it also needs at least one common atom. Hence
    two request keys are minimal." Without a common atom, the "common tag-preserving square = EXACT"
    axis is a positive verdict over an empty restriction; without a born atom there is no seam to
    report. Both refuse (§7.80/§7.83; declared as narrowing (iii) in the module docstring)."""
    _require_seam_pair(old, new)
    shadow = support_shadow(old, new, field_char=field_char)
    if not shadow.old_support:
        raise SeamRefusal(
            "the old declaration has an EMPTY LIVE support, so the common tag-preserving square of "
            "(8.7) would be EXACT over an empty restriction -- a positive verdict read off nothing. "
            "Section 8.5: a seam needs at least one common atom to show conservative retention",
            n_common=0, n_born=len(shadow.born))
    if not shadow.born:
        raise SeamRefusal(
            "no support is born: the two declarations have the same LIVE support, so there is no "
            "seam to report. Section 8.5: a proper support birth needs at least one born support "
            "atom",
            n_common=len(shadow.old_support), n_born=0)

    locus = endpoint_tag_change_locus(old, new)
    seam_locus, seam_status = witnessed_seam(old, new, apex)
    born_key = sorted(shadow.born, key=repr)[0]
    return SeamReport(
        comparison_apex=(RequestStatus(STATUS_DEFINED) if apex is not None
                         else RequestStatus(STATUS_UNDEFINED, reason="NO_APEX")),
        common_tag_preserving_square=common_square_status(old, new, live_map),
        endpoint_tag_change_locus=RequestStatus(
            STATUS_EXACT, reason=",".join(sorted(str(q) for q in locus)) or None,
            witness=locus),
        witnessed_support_birth_seam=seam_status,
        full_ordinary_square=full_square_status(old, new),
        ordinary_live_lift=live_lift_status(old, new, born_key),
        endpoint_locus=locus, witnessed_locus=seam_locus, shadow=shadow)
