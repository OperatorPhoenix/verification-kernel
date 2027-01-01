"""atlas/safety_kernel.py — the finite guarded admission domain and its maximal safety kernel

(the s65 tier-1 translation of the MECHANICS development
`developments/FINITE_GUARDED_ADMISSION_DOMAIN_AND_SAFETY_KERNEL.md`, sha256 `eedea987…`,
authority WORKING_DRAFT, review PASS 2026-07-22; charter row [A-32] at
atlas_tools/docs/DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §3 item 2. Every statement below is
cited AT ITS NUMBER in the note; the note is the authority for the mathematics and this module
is the authority for nothing but its own execution.)

WHAT THIS DRAWER IS. TOOLS' first GREATEST-FIXED-POINT reader. Everything shipped before it
computes a least/refinement object (crystallize's coarsest congruence, basis's minimal spanning
family, span_coherence's defect roster); this one descends from a canonical TOP and returns the
LARGEST subset of a finite carrier on which a named family of partial maps is a family of total
endomorphisms. Given a compiled finite skeleton — a carrier X, a named direction set I acting by
supplied partial maps g_i : D_i ⊆ X → X, and a roster of required typed slots each carrying an
explicit seed-admission mask — it computes:

  D_A^□    the one-pass CUBICAL admission domain (Def 3.1 (3.3)): every prefix of every one-pass
           ordering of A is state-defined, and every required opaque slot is seed-admitted. The
           GREATEST subset with those two properties (Thm 3.2).
  D_A^safe the SAFETY KERNEL (Def 4.4 / Thm 4.6 (4.7)): the greatest fixed point of the monotone
           operator Φ_A(S) = D_A^□ ∩ ⋂_{i∈A} g_i^{-1}(S) (Def 4.2 (4.2)), reached by finite
           descent from D_A^□ in at most |D_A^□| ≤ |X| strict deletions. It contains every
           A-safe subset (Thm 4.8), and every g_i restricts to a TOTAL endomorphism of it
           (Cor 4.9 (4.9)).

and, for every seed the descent deletes, the EXACT FAILURE DEPTH with its witness: a seed removed
in shell S_n ∖ S_{n+1} is exactly a seed whose SHORTEST BAD WORD has length n+1 (Cor 4.11 (4.13)),
and the drawer returns that word. This is the crystallize-genre discipline at the admission grain —
a rejection is never a bare verdict, it is a verdict plus the finite object that produced it.

The laws implemented (each cites the note):

  Convention 1.4  a chronological word ω = (i_1,…,i_m) (1.5) EXECUTES LEFT TO RIGHT; its algebraic
    composite is g_ω = g_{i_m} ∘ ⋯ ∘ g_{i_1} (1.6). Appending chronologically PREPENDS
    algebraically. `_chronological` is the single execution authority and `composite_order` prints
    the algebraic order, so the convention is a callable of its input rather than an unwritten
    habit (§7.82: a gate can only certify a check it can feed).
  Def 1.1/1.2/1.3  the compiled typed input interface: AdmissionRequest_A ∈ {UNDEFINED(ρ),
    COMPILED(𝔠_A)} (1.1); the fixed requirement schema Q with Q_A = {q : supp(q) ⊆ A} (1.2) and the
    roster equality keys(R_A) = Q_A (1.3); LITERAL restriction (1.4) — same carrier, base tuple,
    schema, named domains, maps, and the identical slot names/labels/masks/handles.
  Def 2.1  the recursive word domain (2.1)–(2.3), and Lemma 2.2's execution characterization (2.4)
    — computed BY BOTH ROUTES on every word and required to agree (see INTEGRITY below).
  Cor 2.3  prefix nesting (2.5), with every prefix domain RETAINED as typed data: "the proof does
    not allow a receipt to omit the prefix histories".
  Def 3.1 / Thm 3.2 / Cor 3.3 / Prop 3.4  the state-only (3.1)/(3.2) and compiled (3.3) cubical
    domains; maximality; primitive availability D_A^□ ⊆ D_i (3.4); cubical support antitonicity
    D_B^□ ⊆ D_A^□ (3.5) for LITERAL restriction only.
  Def 4.1/4.2, Lemma 4.3/4.5, Thm 4.6/4.8, Cor 4.9  the partial-word inverse image (4.1); the
    monotone safety operator (4.2); the descending chain (4.5); finite stabilization and the
    greatest fixed point (4.6)/(4.7); the maximal invariant admitted subset (4.8); the total
    restricted endomorphisms (4.9).
  Prop 4.10 / Cor 4.11  the finite-horizon shells S_n = ⋂_{|ω|≤n} g_ω^{-1}(D_A^□) (4.10) and the
    arbitrary-word limit (4.11); the exact failure depth (4.13) with a bad-word witness per
    rejected seed.
  Thm 5.1 / Cor 5.2  safe-domain antitonicity D_B^safe ⊆ D_A^safe (5.1) under literal restriction,
    and the COVERAGE-CHANGE flag a proper inclusion must carry.
  Prop 6.1  the exact status boundary: UNDEFINED versus DEFINED_EMPTY.

THE DECLARED REDUCT — TRANSCRIBED CANDIDATE, NOTHING ADOPTED (§7.69's instantiation-clause
discipline; no MECHANICS statement licenses this reduction, so the clause is OWED by the formal
side and stated here as a candidate only):

    "The drawer computes Theorems 3.2/4.6/4.8/5.1 on the declared reduct in which X is a finite
    explicitly enumerated carrier, I is a finite named direction set, each g_i is supplied as a
    total function on an explicitly enumerated D_i ⊆ X, and each required slot r is supplied as an
    explicitly enumerated mask E_r ⊆ X together with a boolean presence handle. Every displayed
    set in §§2–5 is finite and computed by enumeration; no set is represented by a predicate. The
    theorems survive verbatim on this reduct because their proofs are finite-descent and
    enumeration arguments over the same objects."

THE DISPOSITION LADDER (§7.72, enforced BY TYPE — no consumer can witness one rung by another):

  SEMANTIC (values in this drawer's own codomain, NEVER exceptions)
    UNDEFINED / COMPILED            Def 1.1 (1.1) — the compiler's verdict on a requested support
    DEFINED_EMPTY / DEFINED_NONEMPTY  Prop 6.1(2)(4) — an empty D_A^□ or D_A^safe is a DEFINED set,
                                    never a missing-data verdict
    DEFINED / UNDEFINED_DOMAIN      Prop 6.1(3) — one supplied partial word at one seed
  META-LEVEL refusal (malformed input declined; `AtlasRefusal` leaves, registered codes)
    the presentation is not the declared reduct at all: an empty carrier, a duplicated carrier
    element, a mask or primitive domain that is not a subset of X, a map that is not total on its
    enumerated domain, a support that is not a set, a word letter outside the requested alphabet,
    an enumeration outside the declared budget — and the construction called on a request the
    compiler already answered UNDEFINED (Prop 6.1(1): nothing is fabricated).
  INTEGRITY halt (`AtlasIntegrityError` leaf via `refusal.require`; §7.75)
    a theorem this drawer asserts ABOUT ITS OWN OUTPUT failed on well-formed input: Lemma 2.2's
    two routes disagreeing, (3.2)'s prefix redundancy failing, Cor 3.3, the descending chain
    (4.5), the (4.6) stabilization bound, Φ_A-fixedness of the returned kernel, the greatest-so-far
    shell containment, Cor 4.9 totality, a Cor 4.11 witness word that is not bad or whose length is
    not its shell depth, and (5.1)/(3.5) failing where the LITERAL hypothesis holds.

  THE LINE BETWEEN THE FIRST TWO RUNGS, stated once because it is the sharp point of §6: a datum
  that is DECLARED ABSENT is representable data and yields the UNDEFINED VERDICT (an unsupplied
  direction, a missing roster record, `handle_present=False`, a label that disagrees with its
  schema key); a datum that is PRESENT BUT NOT OF THE DECLARED TYPE is not the declared reduct and
  is REFUSED (a mask that is not a subset of X, a duplicated carrier element). Both dispositions
  exist for the same slot, and the note requires the distinction: "a conforming receipt must not
  encode them all by the empty set". The SAME condition therefore produces a VALUE at the compiler
  boundary and a REFUSAL one call later — `admission_request` returns UNDEFINED(missing_handle:r)
  and never raises, while `cubical_domain` on that verdict raises `UndefinedRequestRefusal`,
  because Prop 6.1(1) forbids fabricating D_A^□ from an undefined request.

INHABITATION — the §7.80/§7.83 census (empty carrier AND every cardinality-consuming site):

  |X| = 0        REFUSED (`EmptyCarrierRefusal`). Every displayed set is empty, D_A^safe is
                 vacuously A-safe, and every restricted map is vacuously a total endomorphism —
                 Cor 4.9's own text ("when D_A^safe is empty, totality is vacuous") made a guard.
  |Q_A| = 0      REFUSED at skeleton construction (`EmptySchemaRefusal`). ⋂_{r∈R_A} E_r over an
                 empty roster is X, so (3.3)'s slot conjunct is vacuously true and a state-only
                 green is printed as a compiled green. Def 1.2's last paragraph ("keys with empty
                 support … occur in every Q_A, including Q_∅. Thus empty support is not
                 automatically admitted on all of X") is a descriptive fact there and a CHECKED
                 PRECONDITION here — the drawer's one strengthening of the note, and the state-only
                 route stays available as `CubicalDomain.state_domain`.
  |A| = 0        DATA. Def 4.2 gives Φ_∅(S) = D_∅^□ a definite value. The vacuity is made VISIBLE
                 rather than silent: `SafetyKernel.endomorphism_count` is 0 and `restricted` is
                 empty, so no consumer reads Cor 4.9 off an empty direction family.
  |D_i| = 0      DATA. A supplied partial map with empty domain is legitimate (control §7.3 is one
                 step away from it) and is distinct BY TYPE from an unsupplied direction —
                 Def 1.1: "Structural absence of a named direction is not represented by the empty
                 function or an identity."
  |E_r| = 0      DATA. §6: "A supplied empty mask is data"; it yields a DEFINED EMPTY compiled
                 domain, which is exactly what removing the handle must NOT produce.

THE OPAQUE HANDLE (Def 1.2, enforced by type). Wave A "may intersect the masks and test handle
presence, but it may not inspect or infer the field values behind a handle." `SlotRecord` therefore
carries `handle_present: bool` AND NOTHING ELSE of the handle: there is no field to inspect, so the
opacity is a property of the type rather than a rule a caller could break.

NONCLAIMS (note §10, verbatim in force). This drawer does not claim that compiled primitive packet
data exist for an application; that the selected requirement schema is complete or scientifically
appropriate; that state-domain availability or handle presence proves algebra, module, path,
recovery, identity, residual, or provenance correctness; that D_A^□ is invariant; that a nonempty
cubical domain has a nonempty safety kernel; that pairwise cubical domains give a higher cube; that
Φ_A is contractive on every subset of X; existential or controlled-schedule viability (the kernel
requires EVERY named direction to remain safe); that safe-domain inclusion is semantic state
refinement; that the kernel is a sublattice, reflective subcategory, semialgebraic set, or realized
source carrier; that any restricted direction is idempotent, monotone, a closure/interior, or a
monad; that pairwise state commutation supplies packet cells or Yang–Baxter; semialgebraic finite
stabilization, a Noetherian theorem, or an o-minimal invariant-core theorem; any analytic
quadrature, measure, or volume reading of the finite-horizon shells; support-birth, hybrid,
concurrency, or infinite/profinite mechanics; any ATLAS-TOOLS native-read or residual-zero result;
any ATLAS-EXPERIMENTS evidence; or adoption, an `MCH-` identifier, or authorization to push. Wave A
assigns no EXACT/DEFECT/CURVED packet verdict (§6 close) and supplies none of (8.1) — the flat
normal form needs the Wave-B/C hypotheses of §8, which nothing here establishes.

Exact arithmetic only: ints, tuples, and frozensets. No floats anywhere.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- the SEMANTIC disposition vocabularies (§7.72's first rung: values, never exceptions) -------

UNDEFINED = "UNDEFINED"
COMPILED = "COMPILED"
# Def 1.1 (1.1): the compiler returns exactly one of these for a requested support.
REQUEST_STATUSES: Tuple[str, ...] = (UNDEFINED, COMPILED)

DEFINED_EMPTY = "DEFINED_EMPTY"
DEFINED_NONEMPTY = "DEFINED_NONEMPTY"
# Prop 6.1(2)/(4): a computed set's inhabitation is a DEFINED fact about a defined set.
SET_STATUSES: Tuple[str, ...] = (DEFINED_EMPTY, DEFINED_NONEMPTY)

DEFINED = "DEFINED"
UNDEFINED_DOMAIN = "UNDEFINED_DOMAIN"
# Prop 6.1(3): one supplied partial word at one seed. NOT the same word as (1.1)'s UNDEFINED —
# the pointwise semantics of a partial function, with the map and its domain still defined.
EVALUATION_STATUSES: Tuple[str, ...] = (DEFINED, UNDEFINED_DOMAIN)

# the exact ρ vocabulary of Def 1.1 / Prop 6.1(1) — every UNDEFINED verdict names its absent or
# ill-typed datum with one of these kinds, as `kind:name`.
REASON_KINDS: Tuple[str, ...] = (
    "unknown_direction",        # the support names a direction absent from I
    "missing_primitive",        # a requested i ∈ A whose D_i / g_i was not supplied (Def 1.1)
    "missing_required_slot",    # an expected key q ∈ Q_A with no roster record (1.3)
    "extra_slot_record",        # a roster record with supp ⊆ A naming no expected key (1.3)
    "missing_handle",           # a record whose opaque presence handle is absent (Def 1.2)
    "schema_mismatch",          # a record that does not repeat its key's exact typed labels
)

# Def 1.2(3): the declared slot kinds. Def 1.1(1): the fixed base tuple's five fields.
SLOT_KINDS: Tuple[str, ...] = ("base", "primitive", "comparison", "identity", "recovery")
BASE_FIELDS: Tuple[str, ...] = (
    "declaration", "substrate", "outcome_branch", "grain", "claim_family")

# declared enumeration budgets. |Perm(A)| = |A|! and the subset lattice is 2^|X|: an enumeration
# outside the budget is REFUSED rather than silently attempted (the drawer never quietly starts a
# computation whose size the caller did not declare).
MAX_SUPPORT = 6                    # 6! = 720 one-pass orderings
MAX_SUBSET_CARRIER = 12            # 2^12 = 4096 subsets
MAX_HORIZON_WORDS = 20000          # ⋃_{k≤n} A^k for Prop 4.10
MAX_MINIMALITY_WORDS = 4096        # the bounded no-shorter-bad-word check of Cor 4.11


# ---- the META-LEVEL rung: malformed input, declined (§7.72; atlas/refusal.py owns the base) -----

class SkeletonRefusal(AtlasRefusal):
    """The compiled state skeleton is not a well-formed finite presentation: a base tuple that is
    not the five declared fields of Def 1.1(1), a direction named twice, a direction declared
    structurally absent (`supplied=False`) that nevertheless carries a domain or a map, or a
    component of the wrong shape. This is NOT the UNDEFINED verdict of (1.1) — that verdict is a
    VALUE reporting a DECLARED ABSENCE inside a well-formed skeleton, and this refusal fires when
    there is no well-formed skeleton to declare an absence in."""
    code = "SAFETY_KERNEL_SKELETON"


class CarrierRefusal(AtlasRefusal):
    """A set that the declared reduct requires to be an explicitly enumerated subset of X is not
    one: a carrier with a duplicated or unhashable element, a primitive domain D_i ⊄ X, a slot mask
    E_r ⊄ X, a map g_i that is not TOTAL on its enumerated D_i or that sends a point outside X, or
    a seed handed to an evaluation that is not a carrier element. Present-but-ill-typed data, the
    refused side of §6's line — never the UNDEFINED verdict, which names a DECLARED absence."""
    code = "SAFETY_KERNEL_CARRIER"


class SchemaRefusal(AtlasRefusal):
    """The fixed requirement schema Q or the supplied roster is malformed AS A PRESENTATION: a key
    or record named twice, a declared slot kind outside SLOT_KINDS, or a support naming a direction
    absent from I. A record whose labels DISAGREE with its key is not refused here — Def 1.2 makes
    that an inconsistent datum, and §6(1) makes an inconsistent datum the UNDEFINED verdict
    `schema_mismatch:r`, which a gate must be able to observe as a value."""
    code = "SAFETY_KERNEL_SCHEMA"


class SupportRefusal(AtlasRefusal):
    """The shape of the REQUEST is wrong: a support that is not a finite SET of direction names (a
    name repeated), a word using a letter outside the requested alphabet A (note §2: "no domain is
    fabricated for an ambient direction whose map was not part of the request"), a horizon index
    that is not a nonnegative integer, or an antitonicity comparison asked for a pair that is not
    A ⊆ B, which is the stated hypothesis of Prop 3.4 and Thm 5.1."""
    code = "SAFETY_KERNEL_SUPPORT"


class UndefinedRequestRefusal(AtlasRefusal):
    """A construction of §§2–5 was called on a request the compiler answered UNDEFINED. Prop
    6.1(1) is explicit: neither D_A^□ nor D_A^safe is fabricated, and §6 opens "the constructions
    above run only after the compiler returns COMPILED(𝔠_A)". The UNDEFINED verdict itself is a
    VALUE the caller already holds; this refusal fires only when that value is used as though it
    were a compiled request, so the two rungs stay observable side by side."""
    code = "SAFETY_KERNEL_UNDEFINED_REQUEST"


class EnumerationBudgetRefusal(AtlasRefusal):
    """An enumeration outside the declared budget was requested: |A|! one-pass orderings above
    MAX_SUPPORT, 2^|X| subsets above MAX_SUBSET_CARRIER, or more than MAX_HORIZON_WORDS words for
    a Prop 4.10 shell. The theorems are finite, not cheap; the drawer refuses rather than start a
    computation whose size the caller did not declare."""
    code = "SAFETY_KERNEL_ENUMERATION"


class EmptyCarrierRefusal(EmptyPresentationRefusal):
    """The declared carrier X is empty. Every set this drawer computes would be empty, D_A^safe
    would be vacuously A-safe, and every restricted map would be vacuously a total endomorphism —
    Cor 4.9's own caveat ("when D_A^safe is empty, totality is vacuous and does not pass the later
    nonempty flat-normalizer gate") made a construction-time guard (§7.80). An empty carrier is the
    ABSENCE of a presentation, not a small instance of one."""
    code = "SAFETY_KERNEL_EMPTY_CARRIER"


class EmptySchemaRefusal(EmptyPresentationRefusal):
    """The fixed requirement schema declares no nullary/base key, so some Q_A is empty and
    ⋂_{r∈R_A} E_r degenerates to X — (3.3)'s slot conjunct is then vacuously true and the compiled
    domain silently equals the state-only domain, which is precisely the collapse Def 3.1's closing
    paragraph exists to prevent ("prevents a state-only green from silently shrinking later merely
    because a required packet record was absent all along"). Def 1.2's last paragraph is
    descriptive in the note and a CHECKED PRECONDITION here; `CubicalDomain.state_domain` remains
    the honest route to the state-only object (§7.83: the guard belongs at the count)."""
    code = "SAFETY_KERNEL_EMPTY_SCHEMA"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime (§7.75) -------

class SafetyKernelIntegrityError(AtlasIntegrityError):
    """A theorem this drawer asserts about ITS OWN OUTPUT failed on well-formed input: Lemma 2.2's
    recursive and execution routes disagreeing, (3.2)'s prefix redundancy, Cor 3.3's primitive
    availability, Lemma 4.5's descending chain, Thm 4.6's stabilization bound or fixed-point
    equation, the greatest-so-far shell containment, Cor 4.9's totality, a Cor 4.11 witness word
    that is not bad or whose length is not its shell depth, Thm 3.2/4.8 maximality under exhaustive
    enumeration, or (3.5)/(5.1) failing where the LITERAL hypothesis holds. A RuntimeError outside
    the ValueError tree: a caller's malformed-input handler must not swallow the instrument
    reading wrong."""
    code = "SAFETY_KERNEL_INTEGRITY"


# ---- typed carriers of the compiled input interface (Def 1.1/1.2) ------------------------------

@dataclass(frozen=True)
class Direction:
    """One named direction i ∈ I with its supplied partial map g_i : D_i ⊆ X → X (0.1). Build with
    `direction(...)`. `supplied=False` is STRUCTURAL ABSENCE (Def 1.1: "Structural absence of a
    named direction is not represented by the empty function or an identity") and forces the
    UNDEFINED verdict on any request containing i — a distinct object from a supplied map whose
    enumerated domain happens to be empty."""
    name: str
    domain: Tuple[Any, ...]                       # D_i ⊆ X, explicitly enumerated
    graph: Tuple[Tuple[Any, Any], ...]            # g_i as (x, g_i(x)) pairs, total on D_i
    supplied: bool


@dataclass(frozen=True)
class SchemaKey:
    """One expected key q of the FIXED requirement schema Q (Def 1.2): a stable name, a finite
    direction support supp(q) ⊆ I (possibly empty — a nullary/base obligation, present in every
    Q_A including Q_∅), the exact typed labels, and a declared slot kind."""
    name: str
    support: FrozenSet[str]
    kind: str
    labels: Tuple[Tuple[str, str], ...]           # exact source/target/base/branch labels, sorted


@dataclass(frozen=True)
class SlotRecord:
    """One supplied roster record r_q (Def 1.2): it repeats the key's typed labels and additionally
    carries an explicitly enumerated seed-admission mask E_q ⊆ X and an OPAQUE presence handle.
    The handle is a bare boolean by design — Wave A "may intersect the masks and test handle
    presence, but it may not inspect or infer the field values behind a handle", and a type with no
    field to inspect makes that a property of the object rather than a rule a caller could break."""
    name: str
    support: FrozenSet[str]
    kind: str
    labels: Tuple[Tuple[str, str], ...]
    mask: Tuple[Any, ...]                         # E_q ⊆ X; empty is DATA (§6)
    handle_present: bool                          # the opaque handle h_q; absent is DECLARED DATA


@dataclass(frozen=True)
class Skeleton:
    """A validated compiled state skeleton 𝔠_A (Def 1.1(1)–(5)). Build with `skeleton(...)`; do not
    hand-construct. Validation here is exactly the declared reduct's shape — everything the note
    calls an ABSENT or INCONSISTENT datum stays representable, because §6 makes those the UNDEFINED
    verdict of `admission_request`, not a refusal."""
    base: Tuple[Tuple[str, str], ...]             # the fixed base tuple, sorted by BASE_FIELDS
    carrier: Tuple[Any, ...]                      # X, explicitly enumerated (the canonical order)
    directions: Tuple[Direction, ...]             # I, in declared order
    schema: Tuple[SchemaKey, ...]                 # Q, in declared order
    roster: Tuple[SlotRecord, ...]                # the supplied records, in declared order


@dataclass(frozen=True)
class AdmissionRequest:
    """AdmissionRequest_A ∈ {UNDEFINED(ρ), COMPILED(𝔠_A)} (Def 1.1 (1.1)). A SEMANTIC verdict —
    `admission_request` never raises for a declared absence. `reason` is the first ρ in the fixed
    audit order and `reasons` is the complete census, so a consumer sees every absent datum rather
    than one at a time. On COMPILED, `expected_keys` is Q_A (1.2) in schema order and
    `required_slots` is R_A with keys(R_A) = Q_A verified (1.3)."""
    status: str                                   # UNDEFINED | COMPILED
    support: Tuple[str, ...]                      # A, in the skeleton's declared direction order
    skeleton: Skeleton
    reason: Optional[str]                         # ρ as "kind:name", or None
    reason_kind: Optional[str]                    # the REASON_KINDS entry of `reason`
    reasons: Tuple[str, ...]                      # the complete ρ census, fixed audit order
    expected_keys: Tuple[str, ...]                # Q_A (1.2), schema order; () when UNDEFINED
    required_slots: Tuple[SlotRecord, ...]        # R_A (1.3), schema order; () when UNDEFINED


# ---- typed carriers of the constructions (§§2–5) ------------------------------------------------

@dataclass(frozen=True)
class WordDomain:
    """D_ω and g_ω for one chronological A-word (Def 2.1 (2.2)/(2.3)). `domain` is in carrier
    order; `endpoint` pairs every seed of D_ω with g_ω(x). Computed by the RECURSIVE route and
    cross-checked against Lemma 2.2's execution route before it is returned."""
    word: Tuple[str, ...]                         # the chronological word (1.5)
    composite: Tuple[str, ...]                    # the algebraic composite order (1.6)
    domain: Tuple[Any, ...]                       # D_ω
    endpoint: Tuple[Tuple[Any, Any], ...]         # (x, g_ω(x)) for x ∈ D_ω, carrier order
    status: str                                   # DEFINED_EMPTY | DEFINED_NONEMPTY


@dataclass(frozen=True)
class WordEvaluation:
    """One supplied partial word at one seed (Lemma 2.2 (2.4); Prop 6.1(3)). A failure is
    UNDEFINED_DOMAIN FOR THAT EVALUATION — "the partial word map and its possibly empty domain
    remain defined" — with the exact step and direction that was undefined."""
    word: Tuple[str, ...]
    seed: Any
    status: str                                   # DEFINED | UNDEFINED_DOMAIN
    trace: Tuple[Any, ...]                        # x_0, …, x_r: the chronological execution (2.4)
    endpoint: Optional[Any]                       # x_m when DEFINED
    failed_step: Optional[int]                    # 1-based index of the undefined step
    failed_direction: Optional[str]               # the direction whose domain the state missed


@dataclass(frozen=True)
class CubicalDomain:
    """The one-pass cubical admission domain (Def 3.1). `state_domain` is D_A^{st,□} (3.1) and
    `domain` is D_A^□ = D_A^{st,□} ∩ ⋂_{r∈R_A} E_r (3.3) — kept as SEPARATE public fields because
    (3.3)'s closing paragraph is exactly that the distinction must not collapse. `prefix_domains`
    retains every prefix of every one-pass ordering: (3.1) stays explicit "because the application
    and packet receipts must retain every prefix", and a suppressed prefix receipt is one of the
    note's own §9 detected mutations."""
    support: Tuple[str, ...]
    state_domain: Tuple[Any, ...]                 # D_A^{st,□} (3.1)/(3.2)
    mask_intersection: Tuple[Any, ...]            # ⋂_{r∈R_A} E_r
    domain: Tuple[Any, ...]                       # D_A^□ (3.3)
    permutations: Tuple[Tuple[str, ...], ...]     # Perm(A), lexicographic in declared order
    prefix_domains: Tuple[Tuple[Tuple[str, ...], Tuple[Any, ...]], ...]   # every retained prefix
    required_slots: Tuple[str, ...]               # the R_A key names intersected
    status: str                                   # DEFINED_EMPTY | DEFINED_NONEMPTY


@dataclass(frozen=True)
class FailureWitness:
    """One rejected seed's exact failure depth and its shortest bad word (Cor 4.11 (4.13)). A word
    is BAD at a seed when it is undefined there or its endpoint lies outside D_A^□. `depth` is the
    shell index n+1 at which the seed leaves the descent, and `word` is a chronological word of
    exactly that length witnessing it — re-executed and re-verified before it is returned."""
    seed: Any
    depth: int                                    # n+1 for a seed in S_n ∖ S_{n+1}
    word: Tuple[str, ...]                         # a shortest bad word, chronological (1.5)
    undefined_at_step: Optional[int]              # set when the word is bad by partiality
    endpoint: Optional[Any]                       # set when the word is bad by leaving D_A^□


@dataclass(frozen=True)
class SafetyKernel:
    """The maximal safety kernel and its complete finite descent (Def 4.4, Thm 4.6/4.8, Cor
    4.9/4.11). `shells` is S_0, …, S_N with S_N = S_{N+1} (4.6); `domain` is D_A^safe = S_N (4.7);
    `failures` gives every deleted seed its exact depth and witness word. `restricted` is the Cor
    4.9 total endomorphism family, and `endomorphism_count` is public so an EMPTY support's vacuous
    (4.9) is visible rather than silent (§7.83)."""
    support: Tuple[str, ...]
    cubical: CubicalDomain
    shells: Tuple[Tuple[Any, ...], ...]           # S_0, …, S_N (4.4)
    domain: Tuple[Any, ...]                       # D_A^safe (4.7)
    stabilization_index: int                      # N ≤ |D_A^□| ≤ |X| (4.6)
    strict_deletions: int                         # strictly shrinking steps of the chain (4.5)
    failures: Tuple[FailureWitness, ...]          # Cor 4.11, carrier order
    restricted: Tuple[Tuple[str, Tuple[Tuple[Any, Any], ...]], ...]   # g_i|_{D_A^safe} (4.9)
    endomorphism_count: int                       # |A|: zero means (4.9) is vacuous here
    status: str                                   # DEFINED_EMPTY | DEFINED_NONEMPTY


@dataclass(frozen=True)
class HorizonShell:
    """One finite-horizon shell computed the OTHER way: S_n = ⋂_{ω ∈ A^{≤n}} g_ω^{-1}(D_A^□) (Prop
    4.10 (4.10)), by explicit enumeration of every chronological word of length at most n. An
    independent second route to the descent's S_n, and the executable form of (4.11)'s
    arbitrary-word characterization."""
    n: int
    word_count: int                               # |A^{≤n}|
    subset: Tuple[Any, ...]
    status: str


@dataclass(frozen=True)
class MaximalityCertificate:
    """Thm 3.2 and Thm 4.8 by EXHAUSTIVE enumeration of the 2^|X| subsets (the note's §9 item 5).
    `admitting` are the subsets with Thm 3.2's two properties; `safe_subsets` are the A-safe
    subsets of Def 4.7 (4.8); `fixed_points` are the Φ_A-fixed subsets. The three greatness flags
    are always True on a clean return — a False one is an INTEGRITY halt, not a report."""
    subset_count: int                             # 2^|X|
    admitting_count: int
    safe_subset_count: int
    fixed_point_count: int
    maximal_admitting: Tuple[Any, ...]            # the greatest Thm 3.2 subset found
    maximal_safe: Tuple[Any, ...]                 # the greatest A-safe subset found (4.8)
    maximal_fixed_point: Tuple[Any, ...]          # the greatest Φ_A-fixed subset found (4.6)
    cubical_greatest: bool                        # D_A^□ is the greatest admitting subset
    safe_greatest: bool                           # D_A^safe contains every A-safe subset
    gfp_greatest: bool                            # D_A^safe contains every Φ_A fixed point
    post_fixed_not_fixed: Tuple[Tuple[Any, ...], ...]   # A-safe subsets that are NOT Φ_A-fixed


@dataclass(frozen=True)
class LiteralRestriction:
    """Def 1.3: is the A-family a LITERAL restriction of the B-family? Same carrier, base tuple,
    schema Q, named domains D_i and maps g_i for i ∈ A, and R_A = {r ∈ R_B : supp(r) ⊆ A} with the
    identical slot names, typed labels, masks, and opaque handles. `mismatches` names every
    disagreement exactly — "It is not a recompilation under a changed branch, carrier, grain, claim
    family, or support-sensitive slot schema", and (3.5)/(5.1) are asserted for nothing else."""
    support_A: Tuple[str, ...]
    support_B: Tuple[str, ...]
    literal: bool
    mismatches: Tuple[str, ...]


@dataclass(frozen=True)
class AntitonicityResult:
    """Prop 3.4 (3.5) and Thm 5.1 (5.1) for A ⊆ B, with Cor 5.2's coverage-change flag.
    `theorem_applies` IS the literal-restriction hypothesis and is a load-bearing public field:
    `cubical_holds`/`safe_holds` are RAW SET FACTS about the two computed domains, and on a
    NONLITERAL pair they confirm nothing — "Recompiling the smaller support on another branch may
    enlarge, shrink, or change the type of its domains and is not covered by (3.5)". Where the
    hypothesis DOES hold, a failed inclusion is an INTEGRITY halt, never a returned False."""
    support_A: Tuple[str, ...]
    support_B: Tuple[str, ...]
    restriction: LiteralRestriction
    theorem_applies: bool                         # == restriction.literal
    cubical_A: Tuple[Any, ...]
    cubical_B: Tuple[Any, ...]
    safe_A: Tuple[Any, ...]
    safe_B: Tuple[Any, ...]
    cubical_holds: bool                           # D_B^□ ⊆ D_A^□ (3.5)
    safe_holds: bool                              # D_B^safe ⊆ D_A^safe (5.1)
    proper: bool                                  # D_B^safe ⊊ D_A^safe
    coverage_change: bool                         # Cor 5.2: a proper inclusion must be retained
    dropped: Tuple[Any, ...]                      # D_A^safe ∖ D_B^safe


# ---- ordering plumbing (the enumerated carrier order is the canonical order) --------------------

def _pos_map(carrier: Tuple[Any, ...]) -> Dict[Any, int]:
    return {x: i for i, x in enumerate(carrier)}


def _ordered(pos: Dict[Any, int], elems) -> Tuple[Any, ...]:
    """Elements in the DECLARED carrier order. The reduct enumerates X, so its order is canonical
    and no repr-sort is needed (which would also be wrong for heterogeneous carriers)."""
    return tuple(sorted(elems, key=lambda x: pos[x]))


def _set_status(subset) -> str:
    return DEFINED_NONEMPTY if subset else DEFINED_EMPTY


def _as_tuple(value, what: str) -> Tuple[Any, ...]:
    if isinstance(value, (str, bytes)):
        raise SkeletonRefusal(f"{what} must be an enumerated sequence, not a string", supplied=value)
    try:
        return tuple(value)
    except TypeError:
        raise SkeletonRefusal(f"{what} is not an enumerated sequence", supplied=repr(value))


def _enumerated_subset(carrier_set, values, what: str, **detail) -> Tuple[Any, ...]:
    """Validate an explicitly enumerated subset of X: no duplicates, every element in X. The
    declared reduct's core requirement — "no set is represented by a predicate"."""
    items = _as_tuple(values, what)
    try:
        seen = set(items)
    except TypeError:
        raise CarrierRefusal(f"{what} contains an unhashable element", **detail)
    if len(seen) != len(items):
        raise CarrierRefusal(f"{what} lists an element twice", **detail)
    outside = [x for x in items if x not in carrier_set]
    if outside:
        raise CarrierRefusal(
            f"{what} is not a subset of the declared carrier X", outside=tuple(outside), **detail)
    return items


# ---- input builders (Def 1.1/1.2) ---------------------------------------------------------------

def direction(name: str, domain=(), graph=None, *, supplied: bool = True) -> Direction:
    """One named direction with its supplied partial map g_i : D_i ⊆ X → X (0.1). `graph` is a
    Mapping or an iterable of (x, g_i(x)) pairs and must be TOTAL on the enumerated `domain`.
    `supplied=False` declares STRUCTURAL ABSENCE (Def 1.1) and must carry no domain or map: the
    absence of a direction is not the empty function."""
    if not isinstance(name, str) or not name:
        raise SkeletonRefusal("a direction name must be a nonempty string", supplied=repr(name))
    dom = _as_tuple(domain, f"direction {name!r} domain")
    if graph is None:
        pairs: Tuple[Tuple[Any, Any], ...] = ()
    elif isinstance(graph, Mapping):
        pairs = tuple(graph.items())
    else:
        pairs = tuple(tuple(p) for p in graph)
    if not supplied and (dom or pairs):
        raise SkeletonRefusal(
            f"direction {name!r} is declared structurally absent but carries a domain or a map - "
            "Def 1.1: structural absence is not represented by the empty function or an identity",
            direction=name, domain_size=len(dom), graph_size=len(pairs))
    return Direction(name=name, domain=dom, graph=pairs, supplied=bool(supplied))


def schema_key(name: str, support=(), *, kind: str = "primitive", labels=()) -> SchemaKey:
    """One expected key of the fixed requirement schema Q (Def 1.2). An EMPTY support is the
    nullary/base obligation that occurs in every Q_A, including Q_∅."""
    if not isinstance(name, str) or not name:
        raise SchemaRefusal("a schema key name must be a nonempty string", supplied=repr(name))
    if kind not in SLOT_KINDS:
        raise SchemaRefusal(
            f"schema key {name!r} declares slot kind {kind!r}, outside the declared kinds",
            key=name, kind=kind, declared_kinds=SLOT_KINDS)
    return SchemaKey(name=name, support=frozenset(support), kind=kind,
                     labels=tuple(sorted((str(k), str(v)) for k, v in dict(labels).items())))


def slot_record(name: str, support=(), *, kind: str = "primitive", labels=(), mask=(),
                handle_present: bool = True) -> SlotRecord:
    """One supplied roster record r_q (Def 1.2): the key's repeated typed labels, an explicitly
    enumerated seed-admission mask E_q ⊆ X, and the opaque presence handle. An EMPTY mask is DATA
    (§6); `handle_present=False` is a DECLARED ABSENCE and yields the UNDEFINED verdict — the two
    must never be encoded by the same empty set."""
    if not isinstance(name, str) or not name:
        raise SchemaRefusal("a slot record name must be a nonempty string", supplied=repr(name))
    if kind not in SLOT_KINDS:
        raise SchemaRefusal(
            f"slot record {name!r} declares slot kind {kind!r}, outside the declared kinds",
            record=name, kind=kind, declared_kinds=SLOT_KINDS)
    return SlotRecord(name=name, support=frozenset(support), kind=kind,
                      labels=tuple(sorted((str(k), str(v)) for k, v in dict(labels).items())),
                      mask=_as_tuple(mask, f"slot record {name!r} mask"),
                      handle_present=bool(handle_present))


def skeleton(base, carrier, directions, schema, roster) -> Skeleton:
    """Build and VALIDATE a compiled state skeleton 𝔠_A (Def 1.1(1)–(5)).

    `base` is the fixed base tuple as a Mapping over BASE_FIELDS; `carrier` enumerates X;
    `directions`, `schema`, and `roster` are the outputs of the three builders above.

    What is REFUSED here is exactly the declared reduct's shape (§6's present-but-ill-typed side):
    an empty or duplicated carrier, a domain/mask/map value outside X, a partial map that is not
    total on its enumerated domain, a name declared twice, a support naming an undeclared
    direction, and — the drawer's one strengthening — a schema with no nullary/base key (Def 1.2's
    last paragraph; see EmptySchemaRefusal). What is NOT refused is every DECLARED ABSENCE or
    INCONSISTENCY the note routes to the UNDEFINED verdict: an unsupplied direction, a missing
    record, an absent handle, a label that disagrees with its key, a record naming no key."""
    if not isinstance(base, Mapping):
        raise SkeletonRefusal("the fixed base tuple must be a mapping over BASE_FIELDS",
                              declared_fields=BASE_FIELDS)
    missing = tuple(f for f in BASE_FIELDS if not base.get(f))
    extra = tuple(sorted(k for k in base if k not in BASE_FIELDS))
    if missing or extra:
        raise SkeletonRefusal(
            "the fixed base tuple must be exactly the five declared fields of Def 1.1(1)",
            missing_fields=missing, extra_fields=extra, declared_fields=BASE_FIELDS)
    base_pairs = tuple((f, str(base[f])) for f in BASE_FIELDS)

    carrier_t = _as_tuple(carrier, "the carrier X")
    if not carrier_t:
        raise EmptyCarrierRefusal(
            "the declared carrier X is empty: every displayed set would be empty, D_A^safe would "
            "be vacuously A-safe, and every restricted map vacuously a total endomorphism (Cor "
            "4.9's own caveat) - the skeleton is refused, never certified",
            carrier_size=0)
    try:
        carrier_set = set(carrier_t)
    except TypeError:
        raise CarrierRefusal("the carrier X contains an unhashable element")
    if len(carrier_set) != len(carrier_t):
        raise CarrierRefusal("the carrier X lists an element twice - X is a finite SET",
                             carrier_size=len(carrier_t), distinct=len(carrier_set))

    dirs = tuple(directions)
    names: List[str] = []
    for d in dirs:
        if not isinstance(d, Direction):
            raise SkeletonRefusal("directions must be built with direction(...)", supplied=repr(d))
        if d.name in names:
            raise SkeletonRefusal(
                f"direction {d.name!r} is declared twice - the direction names remain part of the "
                "data even when two functions happen to agree (Def 1.1)", direction=d.name)
        names.append(d.name)
        if not d.supplied:
            continue
        dom = _enumerated_subset(carrier_set, d.domain, f"direction {d.name!r} domain D_i",
                                 direction=d.name)
        graph = dict(d.graph)
        if len(graph) != len(d.graph):
            raise CarrierRefusal(f"direction {d.name!r} lists a source point twice",
                                 direction=d.name)
        if set(graph) != set(dom):
            raise CarrierRefusal(
                f"direction {d.name!r} is not TOTAL on its enumerated domain D_i (0.1)",
                direction=d.name, domain_size=len(dom), graph_size=len(graph),
                unmapped=tuple(x for x in dom if x not in graph),
                unlisted=tuple(sorted((k for k in graph if k not in set(dom)), key=repr)))
        bad = tuple(x for x in dom if graph[x] not in carrier_set)
        if bad:
            raise CarrierRefusal(f"direction {d.name!r} sends a point outside the carrier X",
                                 direction=d.name, sources=bad)
    name_set = frozenset(names)

    keys = tuple(schema)
    seen_keys: List[str] = []
    for q in keys:
        if not isinstance(q, SchemaKey):
            raise SchemaRefusal("schema keys must be built with schema_key(...)", supplied=repr(q))
        if q.name in seen_keys:
            raise SchemaRefusal(f"schema key {q.name!r} is declared twice", key=q.name)
        seen_keys.append(q.name)
        outside = tuple(sorted(q.support - name_set))
        if outside:
            raise SchemaRefusal(
                f"schema key {q.name!r} has support outside the declared direction set I",
                key=q.name, outside=outside)
    if not any(not q.support for q in keys):
        raise EmptySchemaRefusal(
            "the fixed requirement schema declares no nullary/base key, so some Q_A is empty and "
            "the (3.3) slot intersection degenerates to X - the compiled domain would silently "
            "equal the state-only domain and print a state-only green as a compiled green (Def "
            "1.2's last paragraph; Def 3.1's closing paragraph). Read state_domain for the "
            "state-only object",
            schema_size=len(keys))

    records = tuple(roster)
    seen_records: List[str] = []
    for r in records:
        if not isinstance(r, SlotRecord):
            raise SchemaRefusal("roster records must be built with slot_record(...)",
                                supplied=repr(r))
        if r.name in seen_records:
            raise SchemaRefusal(
                f"roster record {r.name!r} is supplied twice - (1.3) allows exactly one record per "
                "expected key", record=r.name)
        seen_records.append(r.name)
        outside = tuple(sorted(r.support - name_set))
        if outside:
            raise SchemaRefusal(
                f"roster record {r.name!r} has support outside the declared direction set I",
                record=r.name, outside=outside)
        _enumerated_subset(carrier_set, r.mask, f"roster record {r.name!r} mask E_r", record=r.name)

    return Skeleton(base=base_pairs, carrier=carrier_t, directions=dirs, schema=keys,
                    roster=records)


# ---- the compiler boundary (Def 1.1; Prop 6.1) --------------------------------------------------

def _direction_index(sk: Skeleton) -> Dict[str, Direction]:
    return {d.name: d for d in sk.directions}


def _normalize_support(sk: Skeleton, support) -> Tuple[str, ...]:
    """A support is a finite SET of names. A repeated name is a malformed request (refused); a name
    absent from I is a DECLARED absence and stays for the UNDEFINED verdict to report."""
    items = tuple(support)
    if len(set(items)) != len(items):
        raise SupportRefusal("the requested support repeats a direction name - A is a finite SET",
                             requested=items)
    order = {d.name: i for i, d in enumerate(sk.directions)}
    return tuple(sorted(items, key=lambda n: (order.get(n, len(order)), str(n))))


def admission_request(sk: Skeleton, support) -> AdmissionRequest:
    """The compiler (Def 1.1 (1.1)): UNDEFINED(ρ) or COMPILED(𝔠_A) for the requested support A.

    A SEMANTIC verdict — this function does not raise for any absent or inconsistent datum, because
    Prop 6.1(1) makes those the UNDEFINED verdict and §7.72 keeps a verdict out of the exception
    channel. The ρ census is computed in the fixed audit order of REASON_KINDS so the report is
    deterministic, and `reasons` carries all of it: "an absent schema, expected key, handle, mask,
    or exact typed label is missing data", and a receipt "must not encode them all by the empty
    set"."""
    A = _normalize_support(sk, support)
    by_name = _direction_index(sk)
    reasons: List[str] = []

    for i in A:
        if i not in by_name:
            reasons.append(f"unknown_direction:{i}")
    for i in A:
        d = by_name.get(i)
        if d is not None and not d.supplied:
            reasons.append(f"missing_primitive:{i}")

    support_set = frozenset(A)
    expected = tuple(q for q in sk.schema if q.support <= support_set)          # Q_A (1.2)
    expected_names = tuple(q.name for q in expected)
    supplied_records = {r.name: r for r in sk.roster if r.support <= support_set}

    for q in expected:                                                          # keys(R_A) = Q_A
        if q.name not in supplied_records:
            reasons.append(f"missing_required_slot:{q.name}")
    for r in sk.roster:
        if r.support <= support_set and r.name not in expected_names:
            reasons.append(f"extra_slot_record:{r.name}")
    for q in expected:
        r = supplied_records.get(q.name)
        if r is not None and not r.handle_present:
            reasons.append(f"missing_handle:{q.name}")
    for q in expected:
        r = supplied_records.get(q.name)
        if r is not None and (r.labels != q.labels or r.kind != q.kind
                              or r.support != q.support):
            reasons.append(f"schema_mismatch:{q.name}")

    if reasons:
        return AdmissionRequest(
            status=UNDEFINED, support=A, skeleton=sk, reason=reasons[0],
            reason_kind=reasons[0].split(":", 1)[0], reasons=tuple(reasons),
            expected_keys=(), required_slots=())
    return AdmissionRequest(
        status=COMPILED, support=A, skeleton=sk, reason=None, reason_kind=None, reasons=(),
        expected_keys=expected_names,
        required_slots=tuple(supplied_records[n] for n in expected_names))


def _require_compiled(req: AdmissionRequest) -> None:
    """§6: "The constructions above run only after the compiler returns COMPILED(𝔠_A)." Prop
    6.1(1): on UNDEFINED neither D_A^□ nor D_A^safe is fabricated."""
    if not isinstance(req, AdmissionRequest):
        raise UndefinedRequestRefusal("expected an AdmissionRequest from admission_request(...)",
                                      supplied=repr(type(req).__name__))
    if req.status != COMPILED:
        raise UndefinedRequestRefusal(
            "the compiler returned UNDEFINED for this support, so no construction of SS2-5 runs - "
            "neither D_A^square nor D_A^safe is fabricated (Prop 6.1(1))",
            request_status=req.status, request_reason=req.reason,
            request_reasons=req.reasons, support=req.support)


def _maps(req: AdmissionRequest) -> Dict[str, Tuple[FrozenSet[Any], Dict[Any, Any]]]:
    by_name = _direction_index(req.skeleton)
    return {i: (frozenset(by_name[i].domain), dict(by_name[i].graph)) for i in req.support}


# ---- Convention 1.4: the ONE execution-order authority ------------------------------------------

def _chronological(word: Tuple[str, ...]) -> Tuple[str, ...]:
    """Convention 1.4: a chronological word ω = (i_1,…,i_m) (1.5) is EXECUTED LEFT TO RIGHT.

    This is a function of its input, not an inline habit, precisely so a gate can feed it a
    reversed order and watch Lemma 2.2's two routes disagree (§7.82: a gate can only certify a
    check it can feed). The convention "is fixed throughout the proof and certificate"."""
    return tuple(word)


def composite_order(word) -> Tuple[str, ...]:
    """The ALGEBRAIC composite order of a chronological word: g_ω = g_{i_m} ∘ ⋯ ∘ g_{i_1} (1.6).
    Appending i chronologically PLACES g_i ON THE LEFT of the algebraic composite — the printed
    form of the one convention a reversed-composition bug silently violates."""
    return tuple(reversed(tuple(word)))


def _execute(word: Tuple[str, ...], seed: Any, maps) -> Tuple[bool, Tuple[Any, ...],
                                                              Optional[Any], Optional[int],
                                                              Optional[str]]:
    """Lemma 2.2 (2.4): x_0 = x, x_r = g_{i_r}(x_{r-1}). Returns (defined, trace, endpoint,
    failed_step, failed_direction)."""
    trace: List[Any] = [seed]
    current = seed
    for step, name in enumerate(_chronological(word), start=1):
        dom, graph = maps[name]
        if current not in dom:
            return False, tuple(trace), None, step, name
        current = graph[current]
        trace.append(current)
    return True, tuple(trace), current, None, None


def _recursive_domain(memo, word: Tuple[str, ...], maps, carrier: Tuple[Any, ...]):
    """Def 2.1 (2.1)–(2.3), memoized on the chronological word: D_ε = X, g_ε = id_X; D_{ωi} =
    {x ∈ D_ω : g_ω(x) ∈ D_i} and g_{ωi}(x) = g_i(g_ω(x))."""
    hit = memo.get(word)
    if hit is not None:
        return hit
    if not word:
        result = (frozenset(carrier), {x: x for x in carrier})
    else:
        dom_p, end_p = _recursive_domain(memo, word[:-1], maps, carrier)
        d_last, g_last = maps[word[-1]]
        dom = frozenset(x for x in dom_p if end_p[x] in d_last)
        result = (dom, {x: g_last[end_p[x]] for x in dom})
    memo[word] = result
    return result


def _verify_lemma_22(word, dom, end, maps, carrier) -> None:
    """Lemma 2.2 as a RUNTIME INTEGRITY CHECK: the recursive domain of Def 2.1 and the chronological
    execution characterization (2.4) are the SAME set, with the same endpoints. Two independent
    routes to one object, so a breach is the instrument reading wrong (§7.75) — and the check a
    reversed-composition mutation cannot survive."""
    for x in carrier:
        defined, _trace, endpoint, _step, _name = _execute(word, x, maps)
        require((x in dom) == defined, SafetyKernelIntegrityError,
                "Lemma 2.2: x in D_omega iff the chronological execution (2.4) is defined at every step",
                f"word {word!r} disagrees at seed {x!r}: recursive={x in dom}, execution={defined}",
                word=word, seed=x, recursive_route=(x in dom), execution_route=defined)
        if defined:
            require(end[x] == endpoint, SafetyKernelIntegrityError,
                    "Lemma 2.2: g_omega(x) = x_m, the endpoint of the chronological execution (2.4)",
                    f"word {word!r} endpoint disagrees at seed {x!r}",
                    word=word, seed=x, recursive_endpoint=end[x], execution_endpoint=endpoint)


def _require_letters(req: AdmissionRequest, word: Tuple[str, ...]) -> Tuple[str, ...]:
    """§2: "Every word in Sections 2–6 uses the supplied alphabet A; no domain is fabricated for an
    ambient direction whose map was not part of the request." """
    w = tuple(word)
    outside = tuple(sorted({i for i in w if i not in set(req.support)}))
    if outside:
        raise SupportRefusal(
            "a word uses a letter outside the requested alphabet A - no domain is fabricated for "
            "an ambient direction whose map was not part of the request (S2)",
            word=w, outside=outside, alphabet=req.support)
    return w


def word_domain(req: AdmissionRequest, word) -> WordDomain:
    """D_ω and g_ω for one chronological A-word (Def 2.1 (2.2)/(2.3)), computed by the RECURSIVE
    route and cross-checked against Lemma 2.2's execution route before return."""
    _require_compiled(req)
    w = _require_letters(req, word)
    maps = _maps(req)
    carrier = req.skeleton.carrier
    pos = _pos_map(carrier)
    memo: Dict[Tuple[str, ...], Any] = {}
    dom, end = _recursive_domain(memo, w, maps, carrier)
    _verify_lemma_22(w, dom, end, maps, carrier)
    ordered = _ordered(pos, dom)
    return WordDomain(word=w, composite=composite_order(w), domain=ordered,
                      endpoint=tuple((x, end[x]) for x in ordered), status=_set_status(dom))


def evaluate_word(req: AdmissionRequest, word, seed) -> WordEvaluation:
    """One supplied partial word at one seed (Lemma 2.2 (2.4)). Prop 6.1(3): a failure is
    UNDEFINED_DOMAIN FOR THAT EVALUATION — the partial word map and its possibly empty domain
    remain defined, and no refusal token is produced ("An undefined step removes the seed from the
    word domain; it does not produce a refusal token unless a separate totalized law supplied
    one", Def 2.1)."""
    _require_compiled(req)
    w = _require_letters(req, word)
    if seed not in set(req.skeleton.carrier):
        raise CarrierRefusal("the evaluated seed is not a carrier element", seed=repr(seed))
    defined, trace, endpoint, step, name = _execute(w, seed, _maps(req))
    return WordEvaluation(
        word=w, seed=seed, status=DEFINED if defined else UNDEFINED_DOMAIN, trace=trace,
        endpoint=endpoint if defined else None, failed_step=step, failed_direction=name)


# ---- §3: the all-orders cubical domain ----------------------------------------------------------

def _prefixes(word: Tuple[str, ...]) -> Tuple[Tuple[str, ...], ...]:
    """Pref(ω): the empty and full prefixes of ω included (§3)."""
    return tuple(word[:k] for k in range(len(word) + 1))


def cubical_domain(req: AdmissionRequest, *, max_support: int = MAX_SUPPORT) -> CubicalDomain:
    """D_A^□, the compiled one-pass cubical admission domain (Def 3.1 (3.3)).

    The state-only domain is computed from (3.1) — the intersection over EVERY prefix of EVERY
    permutation, with each prefix domain RETAINED — and (3.2)'s redundancy (the bare intersection
    over full permutations alone) is verified as an integrity invariant rather than assumed, since
    Cor 2.3 is what makes them equal. The slot intersection ⋂_{r∈R_A} E_r is kept as its own public
    field so (3.3)'s distinction from (3.1) cannot collapse. Cor 3.3's D_A^□ ⊆ D_i is re-verified
    at return."""
    _require_compiled(req)
    A = req.support
    if len(A) > max_support:
        raise EnumerationBudgetRefusal(
            f"|A|={len(A)} needs {len(A)}! one-pass orderings, above the declared budget",
            support_size=len(A), max_support=max_support)
    maps = _maps(req)
    carrier = req.skeleton.carrier
    pos = _pos_map(carrier)
    memo: Dict[Tuple[str, ...], Any] = {}

    perms = tuple(permutations(A))                                        # Perm(A)
    prefix_set: Dict[Tuple[str, ...], None] = {}
    for omega in perms:
        for p in _prefixes(omega):
            prefix_set.setdefault(p, None)
    prefix_words = tuple(sorted(prefix_set, key=lambda w: (len(w), w)))

    state = frozenset(carrier)
    retained: List[Tuple[Tuple[str, ...], Tuple[Any, ...]]] = []
    for p in prefix_words:
        dom, end = _recursive_domain(memo, p, maps, carrier)
        _verify_lemma_22(p, dom, end, maps, carrier)                      # Lemma 2.2, every prefix
        retained.append((p, _ordered(pos, dom)))
        state &= dom                                                      # (3.1)
    bare = frozenset(carrier)
    for omega in perms:
        bare &= _recursive_domain(memo, omega, maps, carrier)[0]          # (3.2)
    require(state == bare, SafetyKernelIntegrityError,
            "Cor 2.3 prefix nesting makes (3.1) and (3.2) the same subset",
            "the all-prefix intersection differs from the full-permutation intersection",
            all_prefix_size=len(state), full_permutation_size=len(bare),
            support=A)

    mask = frozenset(carrier)
    for r in req.required_slots:
        mask &= frozenset(r.mask)                                         # ⋂_{r∈R_A} E_r
    domain = state & mask                                                 # (3.3)

    for i in A:
        require(domain <= maps[i][0], SafetyKernelIntegrityError,
                "Cor 3.3 primitive availability: D_A^square subset D_i for every i in A (3.4)",
                f"the cubical domain leaves the supplied domain of direction {i!r}",
                direction=i, outside=_ordered(pos, domain - maps[i][0]))

    return CubicalDomain(
        support=A, state_domain=_ordered(pos, state), mask_intersection=_ordered(pos, mask),
        domain=_ordered(pos, domain), permutations=perms, prefix_domains=tuple(retained),
        required_slots=tuple(r.name for r in req.required_slots), status=_set_status(domain))


def cubical_admits(req: AdmissionRequest, subset, *, max_support: int = MAX_SUPPORT) -> bool:
    """Thm 3.2's two properties for an arbitrary subset U ⊆ X: every state prefix of every
    permutation of A is defined at every x ∈ U, and U ⊆ E_r for every required slot r ∈ R_A.
    Maximality is then "every such U lies in D_A^□", which `exhaustive_maximality` checks by
    enumeration."""
    _require_compiled(req)
    carrier_set = set(req.skeleton.carrier)
    U = frozenset(_enumerated_subset(carrier_set, subset, "the tested subset U"))
    cub = cubical_domain(req, max_support=max_support)
    maps = _maps(req)
    memo: Dict[Tuple[str, ...], Any] = {}
    for omega in cub.permutations:
        for p in _prefixes(omega):
            if not U <= _recursive_domain(memo, p, maps, req.skeleton.carrier)[0]:
                return False
    for r in req.required_slots:
        if not U <= frozenset(r.mask):
            return False
    return True


# ---- §4: the maximal safety kernel --------------------------------------------------------------

def _inverse_image(dom: FrozenSet[Any], graph: Dict[Any, Any], target: FrozenSet[Any]
                   ) -> FrozenSet[Any]:
    """Def 4.1 (4.1): g_ω^{-1}(S) = {x ∈ D_ω : g_ω(x) ∈ S}. The PRE-image — "This notation does not
    assert that any g_ω has an inverse map", and it is not the image {g_ω(x) : x ∈ S ∩ D_ω}, which
    is the note's §9 planted mutation."""
    return frozenset(x for x in dom if graph[x] in target)


def _phi(cubical: FrozenSet[Any], maps, support: Tuple[str, ...], subset: FrozenSet[Any]
         ) -> FrozenSet[Any]:
    """Def 4.2 (4.2): Φ_A(S) = D_A^□ ∩ ⋂_{i∈A} g_i^{-1}(S). For A = ∅ the empty intersection of
    primitive preimages is X, so Φ_∅(S) = D_∅^□."""
    out = cubical
    for i in support:
        dom, graph = maps[i]
        out &= _inverse_image(dom, graph, subset)
    return out


def safety_operator(req: AdmissionRequest, subset, *, max_support: int = MAX_SUPPORT
                    ) -> Tuple[Any, ...]:
    """Φ_A(S) = D_A^□ ∩ ⋂_{i∈A} g_i^{-1}(S) (Def 4.2 (4.2)), returned in carrier order. Public so
    a caller can test Lemma 4.3's monotonicity directly and so a gate can plant the
    image-for-inverse-image mutation against it. The operator "need not be contractive on every
    subset of X" — only the top-down iteration below is descending."""
    _require_compiled(req)
    carrier_set = set(req.skeleton.carrier)
    S = frozenset(_enumerated_subset(carrier_set, subset, "the operand subset S"))
    cub = cubical_domain(req, max_support=max_support)
    out = _phi(frozenset(cub.domain), _maps(req), req.support, S)
    return _ordered(_pos_map(req.skeleton.carrier), out)


def _witness_word(seed: Any, depth: int, shells: List[FrozenSet[Any]], maps,
                  support: Tuple[str, ...]) -> Tuple[str, ...]:
    """A shortest bad word for a seed deleted at depth n+1 (Cor 4.11).

    Backward construction along the descent, which IS the corollary's proof read forward: x ∈
    S_n ∖ S_{n+1} means some i ∈ A has x ∉ D_i (then (i) is bad and n = 0) or g_i(x) ∈ S_{n-1} ∖
    S_n, whose own shortest bad word has length n; PREPENDING i chronologically gives length n+1
    (Convention 1.4: appending chronologically is prepending algebraically, so the letter executed
    first is the letter written first)."""
    word: List[str] = []
    current = seed
    level = depth
    while level > 0:
        n = level - 1
        chosen: Optional[str] = None
        for i in support:
            dom, graph = maps[i]
            if current not in dom:
                chosen = i
                break
            if graph[current] not in shells[n]:
                chosen = i
                break
        if chosen is None:                                  # no bad step: the descent disagrees
            return tuple(word)
        word.append(chosen)
        dom, graph = maps[chosen]
        if current not in dom:
            break
        current = graph[current]
        level -= 1
    return tuple(word)


def safe_domain(req: AdmissionRequest, *, max_support: int = MAX_SUPPORT,
                minimality_words: int = MAX_MINIMALITY_WORDS) -> SafetyKernel:
    """D_A^safe, the greatest fixed point of Φ_A (Def 4.4, Thm 4.6 (4.7)), with the complete finite
    descent, the Cor 4.11 failure depths and witness words, and the Cor 4.9 restricted endomorphism
    family.

    Everything the theorems assert about this output is re-verified before return (§7.75): the
    chain descends (4.5), the number of strict deletions respects N ≤ |D_A^□| ≤ |X| (4.6), the
    returned set is Φ_A-fixed (4.6) and is contained in every shell (greatest-so-far), it is A-safe
    per (4.8) with every g_i restricting to a TOTAL endomorphism of it (4.9), and every witness word
    is re-executed and confirmed BAD at exactly its shell depth — with EVERY SHORTER WORD enumerated
    and confirmed GOOD whenever ⋃_{j<depth} A^j fits `minimality_words`, which is what makes
    "shortest" in Cor 4.11 a checked claim rather than a label."""
    _require_compiled(req)
    cub = cubical_domain(req, max_support=max_support)
    maps = _maps(req)
    carrier = req.skeleton.carrier
    pos = _pos_map(carrier)
    cub_set = frozenset(cub.domain)

    shells: List[FrozenSet[Any]] = [cub_set]                              # S_0 = D_A^□ (4.4)
    strict = 0
    while True:
        nxt = _phi(cub_set, maps, req.support, shells[-1])
        require(nxt <= shells[-1], SafetyKernelIntegrityError,
                "Lemma 4.5: the safety descent is a descending chain S_{n+1} subset S_n (4.5)",
                f"shell {len(shells)} is not contained in shell {len(shells) - 1}",
                step=len(shells), grew=_ordered(pos, nxt - shells[-1]))
        if nxt == shells[-1]:
            break
        shells.append(nxt)
        strict += 1
        require(strict <= len(cub_set), SafetyKernelIntegrityError,
                "Thm 4.6: the descent stabilizes after at most |D_A^square| <= |X| strict deletions",
                f"{strict} strict deletions on a cubical domain of size {len(cub_set)}",
                strict_deletions=strict, cubical_size=len(cub_set), carrier_size=len(carrier))

    stable = shells[-1]
    N = len(shells) - 1
    require(_phi(cub_set, maps, req.support, stable) == stable, SafetyKernelIntegrityError,
            "Thm 4.6: the stable set is a fixed point of Phi_A (4.6)",
            "Phi_A(S_N) != S_N at the reported stabilization index",
            stabilization_index=N, size=len(stable))
    require(all(stable <= s for s in shells), SafetyKernelIntegrityError,
            "Thm 4.6/4.8: the greatest fixed point lies inside every shell of the descent",
            "the returned kernel escapes an earlier shell", stabilization_index=N)
    require(stable <= cub_set, SafetyKernelIntegrityError,
            "Def 4.7 (4.8): D_A^safe subset D_A^square",
            "the returned kernel leaves the compiled cubical domain",
            outside=_ordered(pos, stable - cub_set))
    require(N == strict, SafetyKernelIntegrityError,
            "Thm 4.6: the stabilization index counts exactly the strict deletions",
            f"index {N} against {strict} strict deletions", stabilization_index=N,
            strict_deletions=strict)

    restricted: List[Tuple[str, Tuple[Tuple[Any, Any], ...]]] = []
    for i in req.support:
        dom, graph = maps[i]
        require(stable <= dom, SafetyKernelIntegrityError,
                "Cor 4.9: g_i is defined on all of D_A^safe (4.9)",
                f"direction {i!r} is undefined somewhere on the kernel",
                direction=i, outside=_ordered(pos, stable - dom))
        image = frozenset(graph[x] for x in stable)
        require(image <= stable, SafetyKernelIntegrityError,
                "Thm 4.8 / Cor 4.9: g_i(D_A^safe) subset D_A^safe - a TOTAL endomorphism (4.9)",
                f"direction {i!r} sends a kernel point out of the kernel",
                direction=i, escaping=_ordered(pos, image - stable))
        restricted.append((i, tuple((x, graph[x]) for x in _ordered(pos, stable))))

    failures: List[FailureWitness] = []
    for n in range(N):
        deleted = shells[n] - shells[n + 1]                               # S_n ∖ S_{n+1} (4.13)
        for x in _ordered(pos, deleted):
            depth = n + 1
            word = _witness_word(x, depth, shells, maps, req.support)
            require(len(word) == depth, SafetyKernelIntegrityError,
                    "Cor 4.11: a seed deleted in S_n minus S_{n+1} has a shortest bad word of "
                    "length exactly n+1 (4.13)",
                    f"seed {x!r} has depth {depth} but the constructed witness has length "
                    f"{len(word)}",
                    seed=x, depth=depth, constructed=word)
            defined, _trace, endpoint, step, _name = _execute(word, x, maps)
            bad = (not defined) or (endpoint not in cub_set)
            require(bad, SafetyKernelIntegrityError,
                    "Cor 4.11: the returned witness word is BAD at its seed - undefined there, or "
                    "its endpoint lies outside D_A^square",
                    f"the witness {word!r} is good at seed {x!r}",
                    seed=x, depth=depth, constructed=word, reached=endpoint)
            # "SHORTEST" made a checked claim: enumerate every strictly shorter chronological word
            # and require it GOOD at the seed. Bounded by `minimality_words`; the guard is what
            # stands permanently against an off-by-one in the shells (Cor 4.11 / Prop 4.10).
            shorter_total = sum(len(req.support) ** j for j in range(1, depth))
            if shorter_total <= minimality_words:
                frontier: List[Tuple[str, ...]] = [()]
                for _length in range(1, depth):
                    frontier = [w + (i,) for w in frontier for i in req.support]
                    for w in frontier:
                        ok, _t, end_w, _s, _n = _execute(w, x, maps)
                        require(ok and end_w in cub_set, SafetyKernelIntegrityError,
                                "Cor 4.11: the bad word is SHORTEST - no word of length < n+1 is "
                                "bad at a seed deleted in S_n minus S_{n+1} (4.13, via Prop 4.10)",
                                f"seed {x!r} at depth {depth} already has the bad word {w!r} of "
                                f"length {len(w)}",
                                seed=x, depth=depth, shorter_bad_word=w, reached=end_w)
            failures.append(FailureWitness(
                seed=x, depth=depth, word=word,
                undefined_at_step=step if not defined else None,
                endpoint=endpoint if defined else None))

    return SafetyKernel(
        support=req.support, cubical=cub, shells=tuple(_ordered(pos, s) for s in shells),
        domain=_ordered(pos, stable), stabilization_index=N, strict_deletions=strict,
        failures=tuple(failures), restricted=tuple(restricted),
        endomorphism_count=len(req.support), status=_set_status(stable))


def horizon_shell(req: AdmissionRequest, n: int, *, max_support: int = MAX_SUPPORT,
                  max_words: int = MAX_HORIZON_WORDS) -> HorizonShell:
    """Prop 4.10 (4.10): S_n = ⋂_{ω ∈ A^{≤n}} g_ω^{-1}(D_A^□), by explicit enumeration of every
    chronological A-word of length at most n (the empty word included). An INDEPENDENT second route
    to the descent's shell — the executable form of (4.11)'s "x ∈ D_A^safe iff every finite
    chronological A-word is defined at x and its endpoint lies in D_A^□"."""
    _require_compiled(req)
    if not isinstance(n, int) or n < 0:
        raise SupportRefusal("the horizon n must be a nonnegative integer", supplied=repr(n))
    cub = cubical_domain(req, max_support=max_support)
    maps = _maps(req)
    carrier = req.skeleton.carrier
    cub_set = frozenset(cub.domain)
    k = len(req.support)
    total = sum(k ** j for j in range(n + 1))                             # |A^{≤n}|, with 0^0 = 1
    if total > max_words:
        raise EnumerationBudgetRefusal(
            f"|A^{{<={n}}}| = {total} words, above the declared budget",
            horizon=n, word_count=total, max_words=max_words, support_size=k)
    memo: Dict[Tuple[str, ...], Any] = {}
    words: List[Tuple[str, ...]] = [()]
    frontier: List[Tuple[str, ...]] = [()]
    for _ in range(n):
        frontier = [w + (i,) for w in frontier for i in req.support]
        words.extend(frontier)
    out = frozenset(carrier)
    for w in words:
        dom, end = _recursive_domain(memo, w, maps, carrier)
        out &= frozenset(x for x in dom if end[x] in cub_set)             # g_ω^{-1}(D_A^□)
    return HorizonShell(n=n, word_count=len(words),
                        subset=_ordered(_pos_map(carrier), out), status=_set_status(out))


def _is_safe(U: FrozenSet[Any], cub_set: FrozenSet[Any], maps, support) -> bool:
    """Def 4.7 (4.8): U ⊆ D_A^□ and g_i(U) ⊆ U for every i ∈ A. Deliberately expressed with the
    IMAGE, exactly as the definition is — this predicate must not route through `_inverse_image`,
    so that a planted image-for-inverse-image mutation in Φ_A is caught rather than mirrored."""
    if not U <= cub_set:
        return False
    for i in support:
        dom, graph = maps[i]
        if not U <= dom:
            return False
        if any(graph[x] not in U for x in U):
            return False
    return True


def exhaustive_maximality(req: AdmissionRequest, *, max_support: int = MAX_SUPPORT,
                          max_carrier: int = MAX_SUBSET_CARRIER) -> MaximalityCertificate:
    """Thm 3.2 and Thm 4.8 by EXHAUSTIVE enumeration of the 2^|X| subsets — the note's own §9 item
    5 ("maximality by exhaustive enumeration of all subsets of each small carrier").

    Every subset is classified three ways: Thm 3.2 admitting, Def 4.7 A-safe (by the (4.8)
    definition, image-side, independent of Φ_A's implementation), and Φ_A-fixed. The drawer then
    REQUIRES that D_A^□ is the greatest admitting subset, and that D_A^safe contains every A-safe
    subset (4.8) and every fixed point (4.6). A failure here is an INTEGRITY halt, not a returned
    False: a reader that answers with SOME invariant subset instead of the maximum is the
    instrument reading wrong. `post_fixed_not_fixed` records the A-safe subsets that are NOT Φ_A
    fixed points — Thm 4.8's own remark that invariant subsets "are post-fixed subsets, and the
    greatest fixed point contains all of them"."""
    _require_compiled(req)
    carrier = req.skeleton.carrier
    if len(carrier) > max_carrier:
        raise EnumerationBudgetRefusal(
            f"|X|={len(carrier)} needs 2^{len(carrier)} subsets, above the declared budget",
            carrier_size=len(carrier), max_carrier=max_carrier)
    pos = _pos_map(carrier)
    kernel = safe_domain(req, max_support=max_support)
    cub_set = frozenset(kernel.cubical.domain)
    safe_set = frozenset(kernel.domain)
    maps = _maps(req)

    masks = [frozenset(r.mask) for r in req.required_slots]
    prefix_domains = [frozenset(d) for _w, d in kernel.cubical.prefix_domains]

    admitting: List[FrozenSet[Any]] = []
    safes: List[FrozenSet[Any]] = []
    fixed: List[FrozenSet[Any]] = []
    for bits in range(1 << len(carrier)):
        U = frozenset(carrier[j] for j in range(len(carrier)) if bits >> j & 1)
        if all(U <= p for p in prefix_domains) and all(U <= m for m in masks):
            admitting.append(U)                                           # Thm 3.2's two properties
        if _is_safe(U, cub_set, maps, req.support):
            safes.append(U)                                               # Def 4.7 (4.8)
        if _phi(cub_set, maps, req.support, U) == U:
            fixed.append(U)                                               # Thm 4.6

    greatest_admitting = max(admitting, key=len) if admitting else frozenset()
    greatest_safe = max(safes, key=len) if safes else frozenset()
    greatest_fixed = max(fixed, key=len) if fixed else frozenset()

    cubical_greatest = all(U <= cub_set for U in admitting) and cub_set in admitting
    safe_greatest = all(U <= safe_set for U in safes) and safe_set in safes
    gfp_greatest = all(U <= safe_set for U in fixed) and safe_set in fixed
    require(cubical_greatest, SafetyKernelIntegrityError,
            "Thm 3.2: D_A^square is the GREATEST subset on which every one-pass prefix is defined and "
            "every required slot is seed-admitted",
            "an admitting subset escapes the reported cubical domain",
            reported=_ordered(pos, cub_set), greatest_found=_ordered(pos, greatest_admitting))
    require(safe_greatest, SafetyKernelIntegrityError,
            "Thm 4.8: D_A^safe is A-safe and contains EVERY A-safe subset (4.8)",
            "an A-safe subset escapes the reported kernel - the reader returned some invariant "
            "subset rather than the maximum",
            reported=_ordered(pos, safe_set), greatest_found=_ordered(pos, greatest_safe))
    require(gfp_greatest, SafetyKernelIntegrityError,
            "Thm 4.6: D_A^safe is the GREATEST fixed point of Phi_A (4.6)",
            "a Phi_A fixed point escapes the reported kernel",
            reported=_ordered(pos, safe_set), greatest_found=_ordered(pos, greatest_fixed))

    fixed_set = set(fixed)
    return MaximalityCertificate(
        subset_count=1 << len(carrier), admitting_count=len(admitting),
        safe_subset_count=len(safes), fixed_point_count=len(fixed),
        maximal_admitting=_ordered(pos, greatest_admitting),
        maximal_safe=_ordered(pos, greatest_safe),
        maximal_fixed_point=_ordered(pos, greatest_fixed),
        cubical_greatest=cubical_greatest, safe_greatest=safe_greatest, gfp_greatest=gfp_greatest,
        post_fixed_not_fixed=tuple(_ordered(pos, U) for U in safes if U not in fixed_set))


# ---- §5: support antitonicity -------------------------------------------------------------------

def _roster_for(sk: Skeleton, support: Tuple[str, ...]) -> Tuple[SlotRecord, ...]:
    """R_A = {r ∈ R : supp(r) ⊆ A} (Def 1.3 (1.4)), in schema order then by name."""
    ss = frozenset(support)
    order = {q.name: i for i, q in enumerate(sk.schema)}
    picked = [r for r in sk.roster if r.support <= ss]
    return tuple(sorted(picked, key=lambda r: (order.get(r.name, len(order)), r.name)))


def literal_restriction(skeleton_a: Skeleton, support_a, skeleton_b: Skeleton,
                        support_b) -> LiteralRestriction:
    """Def 1.3: is the A-family a LITERAL restriction of the B-family? Names every disagreement
    exactly, so a NONLITERAL recompilation — the note's §9 planted mutation — is reported as data
    rather than silently admitted to Prop 3.4 / Thm 5.1."""
    A = _normalize_support(skeleton_a, support_a)
    B = _normalize_support(skeleton_b, support_b)
    if not frozenset(A) <= frozenset(B):
        raise SupportRefusal(
            "literal restriction is stated for A subset B (Def 1.3)", support_A=A, support_B=B)
    mismatches: List[str] = []
    if skeleton_a.carrier != skeleton_b.carrier:
        mismatches.append("carrier")
    if skeleton_a.base != skeleton_b.base:
        mismatches.append("base")
    if skeleton_a.schema != skeleton_b.schema:
        mismatches.append("schema")
    da, db = _direction_index(skeleton_a), _direction_index(skeleton_b)
    for i in A:
        if da.get(i) != db.get(i):
            mismatches.append(f"direction:{i}")
    ra = {r.name: r for r in _roster_for(skeleton_a, A)}
    rb = {r.name: r for r in _roster_for(skeleton_b, A)}
    for name in sorted(set(ra) | set(rb)):
        if name not in rb:
            mismatches.append(f"slot_absent_in_B:{name}")
        elif name not in ra:
            mismatches.append(f"slot_absent_in_A:{name}")
        elif ra[name] != rb[name]:
            mismatches.append(f"slot:{name}")
    return LiteralRestriction(support_A=A, support_B=B, literal=not mismatches,
                              mismatches=tuple(mismatches))


def antitonicity(skeleton_a: Skeleton, support_a, skeleton_b: Skeleton, support_b, *,
                 max_support: int = MAX_SUPPORT) -> AntitonicityResult:
    """Prop 3.4 (3.5) and Thm 5.1 (5.1) for A ⊆ B, with Cor 5.2's coverage-change flag.

    The LITERAL hypothesis is computed first and published as `theorem_applies`. Where it holds, a
    failed inclusion is an INTEGRITY halt (the theorem is proved; a breach is the instrument
    reading wrong). Where it does NOT hold, `cubical_holds`/`safe_holds` are raw set facts that
    confirm nothing: "Recompiling the smaller support on another branch may enlarge, shrink, or
    change the type of its domains and is not covered by (3.5)." Cor 5.2: a proper inclusion is
    retained as COVERAGE CHANGE — the A- and B-actions are not comparable as endomorphism families
    on one common carrier until both are restricted to a selected common locus."""
    restriction = literal_restriction(skeleton_a, support_a, skeleton_b, support_b)
    req_a = admission_request(skeleton_a, restriction.support_A)
    req_b = admission_request(skeleton_b, restriction.support_B)
    _require_compiled(req_a)
    _require_compiled(req_b)
    kernel_a = safe_domain(req_a, max_support=max_support)
    kernel_b = safe_domain(req_b, max_support=max_support)
    cub_a, cub_b = frozenset(kernel_a.cubical.domain), frozenset(kernel_b.cubical.domain)
    safe_a, safe_b = frozenset(kernel_a.domain), frozenset(kernel_b.domain)
    cubical_holds = cub_b <= cub_a
    safe_holds = safe_b <= safe_a
    if restriction.literal:
        require(cubical_holds, SafetyKernelIntegrityError,
                "Prop 3.4: literal restriction gives D_B^square subset D_A^square (3.5)",
                "the larger support's cubical domain escapes the smaller support's",
                support_A=restriction.support_A, support_B=restriction.support_B,
                escaping=tuple(sorted(cub_b - cub_a, key=repr)))
        require(safe_holds, SafetyKernelIntegrityError,
                "Thm 5.1: literal restriction gives D_B^safe subset D_A^safe (5.1)",
                "the larger support's safety kernel escapes the smaller support's",
                support_A=restriction.support_A, support_B=restriction.support_B,
                escaping=tuple(sorted(safe_b - safe_a, key=repr)))
    pos = _pos_map(skeleton_a.carrier)
    proper = safe_holds and safe_b < safe_a
    return AntitonicityResult(
        support_A=restriction.support_A, support_B=restriction.support_B, restriction=restriction,
        theorem_applies=restriction.literal,
        cubical_A=kernel_a.cubical.domain, cubical_B=kernel_b.cubical.domain,
        safe_A=kernel_a.domain, safe_B=kernel_b.domain,
        cubical_holds=cubical_holds, safe_holds=safe_holds, proper=proper,
        coverage_change=proper, dropped=_ordered(pos, safe_a - safe_b))
