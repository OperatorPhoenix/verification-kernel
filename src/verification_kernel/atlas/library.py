"""atlas/library.py -- the STANDING LIBRARY drawer: the machine-grade accreting home of
certified causal accounts of emerged behaviors.

(the s53 build lane, frozen contract `atlas_tools/docs/LIBRARY_INSTANTIATION_S53.md` --
the seven Phoenix-cleared rulings -- over the adopted schema body
`atlas_tools/docs/DRAFT_STANDING_LIBRARY_SCHEMA_S53.md`. Where a ruling amends the schema,
the ruling governs. This drawer converts the completed EMERGED-ACCOUNT demonstration
([273]-[278]) from one-off filings into standing capital. It STORES and re-VERIFIES certified
records; it certifies NOTHING itself and runs no forward in the routine tier -- the upstream
drawers own certification (nonclaims, contract).)

WHAT AN ENTRY IS (schema prior (a)): a MACHINE OBJECT, not prose. The filings stay the
PROVENANCE record; the entry is the drawers' own typed records -- `crystallize.CrystalRecord`,
`basis.BasisResult`, `tower_cert.DefectRecord`/`TowerVerdict`, the forecast pin -- cited by
handle and re-validated on load. An entry accretes the L0..L6 maturity chain; each link is a
citizen with a named next read (prior (b)).

THE RULINGS THIS FILE IMPLEMENTS (contract):
  #1 STORAGE FORM -- a gated drawer (this module + `_check_library.py`); the re-verification
     roster is a LITERAL gate, not prose.
  #2 CADENCE -- CHEAP-TIE ROUTINE / FULL-READ DEEP. The routine roster re-verifies banked
     invariants on the STORED records (certificate self-consistency, drawer invariants, pin
     SHA re-hash, provenance liveness) -- deterministic, sub-second, SKIP-aware. The FULL
     exact-read re-verification (substrate rebuild + both hash ties + the [276]-pattern
     certificate re-run) is the DEEP roster: typed callables, NOT run by the routine cells.
  #3 IDENTITY -- ONE accreting entry per `(substrate_hash x behavior_id)`. Links ACCRETE onto
     the same entry; maturity promotes MONOTONICALLY (a demotion attempt is a typed refusal;
     corrections are new accretions with provenance). Non-collapse is STRUCTURAL: the key
     contains the substrate hash, so cross-substrate structure can never accrete onto one
     entry -- it must take the SHAPE route.
  #4 SHAPES -- DECLARATION-GATED. A `ShapeRecord` is DECLARED (never auto-detected): the
     declarer states the RELATION as the first-class object, names >= 2 filler entries, and
     states the invariance. Shapes license DESIGNS, never identities -- a shape that attempts
     to merge/identify entries is a typed refusal.
  #5 MEMBERSHIP -- ALL CERTIFIED ACCOUNTS. The L1-audit result is a TAG and a standing VIEW
     (the emerged members), never a membership requirement.
  #6 VACUOUS L6 -- FULL MATURITY, tagged BOUND_VACUOUSLY. The audit ran and found no event
     claims to type; the tag preserves that for queries without punishing accounts that make
     no event claims.

DISCIPLINE (contract): ASCII only; EXACT ARITHMETIC in the maturity/accretion/shape logic (no
floats there -- the stored records may carry floats as DATA, e.g. forecast margins); every
public object documented with its contract citation; typed statuses never bare bools (napkin
20c). Pure python; no model, no forward.
"""
from __future__ import annotations

from dataclasses import dataclass, field, fields, is_dataclass, replace
from hashlib import sha256
import json
import re
from typing import Any, Callable, Dict, Optional, Tuple

from ..protocol.manifest import HASH_RE, manifest_digest
# The drawer contracts whose records the library CITES and re-validates (schema prior (a)).
from .crystallize import CrystalRecord                       # L3 state quotient (Q_B/Q_M/pi)
from .basis import BasisResult                               # L3 minimal separating basis
from .tower_cert import (                                    # L4 completeness certificate
    FINITE, PROVED_INFINITE, UNRESOLVED, VERDICTS,
    FINITE_CERT, INFINITE_CERT, PACKET_COMPONENTS,
    DefectRecord, TowerVerdict,
)
from .amalgamate import AmalgamationObstruction, DoctrineChecklist   # join edges (schema sec 4)


# =============================================================================================
# Typed refusals (napkin 20c: a typed status with public fields, never a bare numeric/bool)
# =============================================================================================
class LibraryError(ValueError):
    """Base for every library refusal -- a typed status, never a silently-repaired object."""


class MalformedLinkRefusal(LibraryError):
    """A link record is malformed: a missing required field, a wrong-typed field, or an
    internally impossible record (e.g. a state quotient whose mechanism refinement has FEWER
    blocks than its behavior quotient -- Q_M < Q_B is not a refinement). Construction refuses
    it; the reads recompute nothing from a malformed link (contract gate cell 1)."""


class SubstrateKeyRefusal(LibraryError):
    """An accretion was attempted under a DIFFERENT substrate hash than the entry's key. The
    key contains the substrate hash, so cross-substrate structure can NEVER accrete onto one
    entry -- it must take the SHAPE route (ruling #3 structural non-collapse; gate cell 5)."""


class BehaviorKeyRefusal(LibraryError):
    """An accretion was attempted under a different behavior id than the entry's key. One
    accreting entry per (substrate_hash x behavior_id) (ruling #3)."""


class MaturityDemotionRefusal(LibraryError):
    """An accretion would LOWER the entry's maturity. Maturity promotes MONOTONICALLY (ruling
    #3); a correction that would demote is refused -- corrections are new accretions with
    provenance, never a rewrite that drops a certified link (gate cell 5)."""


class ShapeFillerRefusal(LibraryError):
    """A relational shape was declared with fewer than two DISTINCT filler entries. A shape is
    a relation across >= 2 fillers (ruling #4; gate cell 6)."""


class ShapeIdentityRefusal(LibraryError):
    """A shape declaration attempted to MERGE or IDENTIFY its filler entries. Shapes license
    DESIGNS, never identities -- two entries on different substrates never silently identify
    (ruling #4 / schema prior (d); gate cell 6)."""


class JoinEdgeRefusal(LibraryError):
    """A join edge was claimed with NEITHER an earned amalgam handle NOR a typed
    `AmalgamationObstruction`. A refusal is a first-class citizen, but an edge that records no
    regime at all is not (schema sec 4 prior (e); gate cell 7)."""


# =============================================================================================
# The maturity lattice (schema sec 2; ruling #6)
# =============================================================================================
# L0 ADMITTED -> L1 EMERGED -> L2 LOCATED -> L3 CERTIFIED -> L4 BOUNDED -> L5 CAUSAL -> L6 TYPED
LEVEL_NAMES: Tuple[str, ...] = (
    "L0-ADMITTED", "L1-EMERGED", "L2-LOCATED", "L3-CERTIFIED",
    "L4-BOUNDED", "L5-CAUSAL", "L6-TYPED",
)
# The link slot that carries each level's content (index -> attribute; L0 is the substrate).
_LEVEL_SLOTS: Tuple[str, ...] = (
    "substrate", "behavior", "mechanism", "state_quotient",
    "completeness", "causal_close", "event_typing",
)
# The named next read a paused entry records at each pause boundary ("exact names a grain").
_NEXT_READ: Tuple[str, ...] = (
    "L1 EMERGED: run the declaration/emergence audit on the behavior",
    "L2 LOCATED: locate the mechanism (closure class typed first)",
    "L3 CERTIFIED: certify the state quotient (crystallize + basis)",
    "L4 BOUNDED: certify completeness (tower_cert, honest tail allowed)",
    "L5 CAUSAL: derive an edit, pin the forecast, apply, confirm pred == actual",
    "L6 TYPED: run the event-typing audit (may bind vacuously)",
)

# L6 event-typing dispositions.
L6_ABSENT = "L6-ABSENT"
L6_TYPED = "L6-TYPED"                 # substantive event claims typed
L6_BOUND_VACUOUSLY = "L6-BOUND_VACUOUSLY"   # the audit ran; no event claims (ruling #6)
_L6_BINDINGS = (L6_TYPED, L6_BOUND_VACUOUSLY)


@dataclass(frozen=True)
class MaturityStatus:
    """The DERIVED maturity of an entry (schema field #9). `level` is the highest CONTIGUOUS
    SUBSTANTIVELY-certified link (the contiguous-link rule: a gap stops the chain). A vacuously
    bound L6 does NOT raise `level` to L6 -- it keeps the highest substantive causal level
    (L5-CAUSAL) and sets `l6 = BOUND_VACUOUSLY` with `complete = True` (ruling #6: full
    maturity, tagged, nothing owed). `rank` is the exact monotonicity key for the accretion
    law (ruling #3): a strictly larger rank is a promotion, a smaller rank a refused demotion."""
    level: int                       # 0..6, highest contiguous substantive link
    name: str                        # LEVEL_NAMES[level]
    l6: str                          # L6_ABSENT | L6_TYPED | L6_BOUND_VACUOUSLY
    complete: bool                   # reached the top of the lattice (L6 typed, or L5 + vacuous L6)
    paused: bool                     # not complete; carries a named next read
    next_read: Optional[str]         # the pause boundary's named next read, or None
    rank: Tuple[int, int]            # exact ordering key: (level, 1 if L5+vacuous else 0)

    def describe(self) -> str:
        if self.l6 == L6_BOUND_VACUOUSLY:
            return f"{self.name} with L6 BOUND_VACUOUSLY"
        return self.name


def _compute_maturity(entry: "LibraryEntry") -> MaturityStatus:
    """The maturity calculus (schema sec 2; ruling #6). Exact integer arithmetic only."""
    present = tuple(getattr(entry, slot) is not None for slot in _LEVEL_SLOTS)
    # the highest contiguous PRESENT link from L0 (the substrate is always present -> index 0)
    contiguous = -1
    for i in range(len(_LEVEL_SLOTS)):
        if present[i]:
            contiguous = i
        else:
            break

    if contiguous == 6:
        binding = entry.event_typing.binding
        if binding == L6_TYPED:
            return MaturityStatus(level=6, name=LEVEL_NAMES[6], l6=L6_TYPED,
                                  complete=True, paused=False, next_read=None, rank=(6, 0))
        # BOUND_VACUOUSLY: full maturity, but the label stays the highest substantive causal level
        return MaturityStatus(level=5, name=LEVEL_NAMES[5], l6=L6_BOUND_VACUOUSLY,
                              complete=True, paused=False, next_read=None, rank=(5, 1))

    level = max(contiguous, 0)
    next_read = _NEXT_READ[level] if level < 6 else None
    return MaturityStatus(level=level, name=LEVEL_NAMES[level], l6=L6_ABSENT,
                          complete=False, paused=True, next_read=next_read, rank=(level, 0))


# =============================================================================================
# The nine typed link records (schema sec 1; each field cites the drawer object it IS)
# =============================================================================================
def _require_hash(value: Any, label: str) -> None:
    if not isinstance(value, str) or not HASH_RE.fullmatch(value):
        raise MalformedLinkRefusal(f"{label} must be a 64-hex sha256 digest (got {value!r})")


def _require_str(value: Any, label: str) -> None:
    if not isinstance(value, str) or not value.strip():
        raise MalformedLinkRefusal(f"{label} must be a non-empty string (got {value!r})")


@dataclass(frozen=True)
class RebuildRecipe:
    """The substrate rebuild recipe cited by the L0 link -- the family, the admission pipeline
    handle, and the compute-thread count. The DEEP roster consumes this to rebuild-and-tie; the
    routine tier never rebuilds (ruling #2). Detailed per-cell pipeline params live behind the
    cited `pipeline_handle` (transcribed by handle, not re-invented -- napkin 9)."""
    family: str
    pipeline_handle: str
    threads: int

    def __post_init__(self) -> None:
        _require_str(self.family, "rebuild_recipe.family")
        _require_str(self.pipeline_handle, "rebuild_recipe.pipeline_handle")
        if not isinstance(self.threads, int) or self.threads < 1:
            raise MalformedLinkRefusal("rebuild_recipe.threads must be a positive int")


@dataclass(frozen=True)
class SubstrateLink:
    """L0 ADMITTED -- the re-verification anchor (schema; cites
    `admission/pipeline_t0_artifact.py` MEMBERSHIP_PROOF). BOTH weights hashes (fp32/fp64) +
    the rebuild recipe. 'natural' is provenance, not kind -- a trained net with a recorded tape
    IS a constructed net (napkin 0j)."""
    membership_proof: str            # e.g. "MEMBERSHIP_PROOF(trained_artifact; no_widening)"
    weights_hash_fp32: str           # 64-hex
    weights_hash_fp64: str           # 64-hex
    rebuild_recipe: RebuildRecipe

    def __post_init__(self) -> None:
        _require_str(self.membership_proof, "substrate.membership_proof")
        _require_hash(self.weights_hash_fp32, "substrate.weights_hash_fp32")
        _require_hash(self.weights_hash_fp64, "substrate.weights_hash_fp64")
        if self.weights_hash_fp32 == self.weights_hash_fp64:
            raise MalformedLinkRefusal(
                "the fp32 and fp64 substrate hashes must differ (two precisions, two hashes)")
        if not isinstance(self.rebuild_recipe, RebuildRecipe):
            raise MalformedLinkRefusal("substrate.rebuild_recipe must be a RebuildRecipe")

    @property
    def substrate_id(self) -> str:
        """The canonical substrate identity: BOTH hashes. A change to EITHER is a different
        substrate (structural non-collapse, ruling #3)."""
        return f"fp32:{self.weights_hash_fp32}|fp64:{self.weights_hash_fp64}"


@dataclass(frozen=True)
class BehaviorLink:
    """L1 EMERGED -- the behavior's operational definition + the declaration/emergence audit
    result. For a library member the audit is NONE (no construction-time declaration names it);
    but membership is ALL certified accounts (ruling #5), so the audit is a TAG/VIEW, not a
    gate."""
    definition: str
    l1_audit: str                    # "NONE" for an emerged member; a declaration name otherwise
    audit_rationale: str

    def __post_init__(self) -> None:
        _require_str(self.definition, "behavior.definition")
        _require_str(self.l1_audit, "behavior.l1_audit")
        _require_str(self.audit_rationale, "behavior.audit_rationale")

    @property
    def emerged(self) -> bool:
        """The standing VIEW filter (schema sec 5): audit NONE == an emerged member."""
        return self.l1_audit.strip().upper() == "NONE"


@dataclass(frozen=True)
class MechanismLink:
    """L2 LOCATED -- the closure class TYPED FIRST (route/path by FM.162's structural causal
    zero), the carrier roster, the fan/deciding-set census with residual -> 0, and the lens
    blind-cell count (connections #2). Cites the exact-read core."""
    closure_class: str
    carrier_roster: Tuple[str, ...]
    dominant_carrier: str
    carrier_stability: Dict[str, str]        # carrier -> a stability descriptor (e.g. "94/100 in-set")
    fan_residual_max: float                  # DATA (a measured residual -> 0), not logic
    lens_distinct_signatures: int
    lens_collision_pairs: int
    cross_path_coherence: float              # kqp_rows vs FM.163 (DATA)

    def __post_init__(self) -> None:
        _require_str(self.closure_class, "mechanism.closure_class")
        _require_str(self.dominant_carrier, "mechanism.dominant_carrier")
        if not self.carrier_roster:
            raise MalformedLinkRefusal("mechanism.carrier_roster must be non-empty")
        if self.dominant_carrier not in self.carrier_roster:
            raise MalformedLinkRefusal(
                "mechanism.dominant_carrier must be a member of the carrier_roster")
        if self.lens_distinct_signatures < 0 or self.lens_collision_pairs < 0:
            raise MalformedLinkRefusal("mechanism lens counts must be non-negative")


@dataclass(frozen=True)
class StateQuotientLink:
    """L3 CERTIFIED -- crystallize's `CrystalRecord` + basis's `BasisResult` (cited). Q_B/Q_M,
    pi surjective, separation depth, the minimal separating basis with `bound_met` and per-member
    private witnesses (inclusion-minimality), and the endpoint-relative account cost. The
    per-column block census is stored so the routine self-tie RE-DERIVES Q_B exactly
    (sum(per_column_blocks) - cross_column_merges == Q_B)."""
    carrier_size: int                        # |X_R|
    q_b: int                                 # |Q_B| = crystallize blocks_B
    q_m: int                                 # |Q_M| = crystallize blocks_M
    pi_surjective: bool                      # crystallize asserts pi: Q_M -> Q_B surjective
    rounds_b: int                            # strict refinement rounds to the fixed point
    sep_depth_max: int                       # max separation depth d(x,y)
    per_column_blocks: Tuple[int, ...]       # the S2 per-column collapse
    cross_column_merges: int                 # cross-column merges surviving refinement
    basis_kind: str                          # basis.BasisResult.kind
    basis_achieved: int                      # |basis|
    basis_bound: int                         # k - 1 (Thm 3.1 breadth bound)
    basis_bound_met: bool                    # achieved <= bound (a BasisResult invariant)
    family_meet_k: int                       # |R / E_D| (basis universe k)
    private_witnesses: Dict[str, int]        # basis member -> its private-witness count (> 0)
    endpoint_k0: int                         # ker d_P block count
    endpoint_km: int                         # mechanism-target block count
    endpoint_bound: int                      # k_M - k_0 (CELLULAR Thm 2.2)
    endpoint_achieved: int                   # probes beyond behavior
    witness_example: str                     # a canonical shortest distinguishing word, cited

    def __post_init__(self) -> None:
        for name in ("carrier_size", "q_b", "q_m", "rounds_b", "sep_depth_max",
                     "cross_column_merges", "basis_achieved", "basis_bound", "family_meet_k",
                     "endpoint_k0", "endpoint_km", "endpoint_bound", "endpoint_achieved"):
            v = getattr(self, name)
            if not isinstance(v, int) or isinstance(v, bool) or v < 0:
                raise MalformedLinkRefusal(f"state_quotient.{name} must be a non-negative int")
        if self.q_b <= 0 or self.q_m <= 0:
            raise MalformedLinkRefusal("state_quotient Q_B and Q_M must be positive")
        # the refinement well-formedness: Q_M refines Q_B, so it can never have FEWER blocks
        # (the "overlapping/ill-formed partition" adversary of gate cell 1).
        if self.q_m < self.q_b:
            raise MalformedLinkRefusal(
                f"Q_M ({self.q_m}) < Q_B ({self.q_b}) -- the mechanism refinement cannot have "
                "fewer blocks than the behavior quotient (E_*^M subset E_*^B)")
        if not self.per_column_blocks:
            raise MalformedLinkRefusal("state_quotient.per_column_blocks must be non-empty")
        if not self.pi_surjective in (True, False):
            raise MalformedLinkRefusal("state_quotient.pi_surjective must be a bool")


@dataclass(frozen=True)
class CompletenessLink:
    """L4 BOUNDED -- tower_cert's typed trichotomy + the four-cell `DefectRecord` doctrine. The
    account may SPLIT scope: a declared-system tower FINITE and an account-level tower UNRESOLVED
    with a NAMED missing roster are equally BOUNDED (a forced FINITE is not -- the [276]
    discipline). Cites `tower_cert.TowerVerdict`/`DefectRecord`/`PACKET_DICTIONARY`."""
    tower_a_verdict: str                     # FINITE (the declared system)
    tower_a_stage: Optional[int]             # the stabilization stage (FINITE only)
    tower_a_zero_cells: Tuple[str, ...]      # the four PACKET_COMPONENTS, each zero (independent)
    tower_a_roster: Tuple[int, ...]          # the finite tail-generator roster H
    tower_b_verdict: str                     # UNRESOLVED (the account level)
    tower_b_missing: Tuple[str, ...]         # (FINITE_CERT, INFINITE_CERT)
    tower_b_state_series: Tuple[int, ...]    # the measured ladder (the tail is real)
    plateau_hazards: Tuple[str, ...]         # the fired plateau hazards (flat window vs live defect)
    named_missing_roster: Tuple[str, ...]    # the unmeasured tail, NAMED (payable, never hidden)
    scope_split: str                         # the scope-split statement

    def __post_init__(self) -> None:
        for label, verdict in (("tower_a_verdict", self.tower_a_verdict),
                               ("tower_b_verdict", self.tower_b_verdict)):
            if verdict not in VERDICTS:
                raise MalformedLinkRefusal(
                    f"completeness.{label} must be one of {VERDICTS} (got {verdict!r})")
        if self.tower_a_verdict == FINITE and self.tower_a_stage is None:
            raise MalformedLinkRefusal("a FINITE tower_a must name its stabilization stage")
        _require_str(self.scope_split, "completeness.scope_split")


@dataclass(frozen=True)
class CausalCloseLink:
    """L5 CAUSAL -- the account-derived edit, the per-instance post-edit forecast PINNED
    (canonical SHA) before any weight moved, and the pred == actual arms. Cites the frozen
    forecast pin + the manipulation-close protocol. `pin_object` is the STORED pin (the routine
    pin-integrity check re-hashes it; the DEEP roster re-derives the forecast from a rebuild)."""
    edit: str
    alpha_star: float                        # DATA
    target_flip: str
    pin_sha: str                             # the canonical SHA of pin_object (64-hex)
    pin_object: Dict[str, Any]               # the STORED forecast pin (opaque JSON)
    pin_recipe: str                          # the canonical-SHA convention, named
    arms: Dict[str, str]                     # arm name -> PASS/FAIL disposition
    winners_tied: str                        # e.g. "512/512"
    margin_residual_max: float               # DATA (max |measured - forecast|)
    margin_bar: float                        # DATA (the tie bar)
    fragile_census: int
    collateral_flips: int
    selectivity_spots: Tuple[str, ...]

    def __post_init__(self) -> None:
        _require_str(self.edit, "causal_close.edit")
        _require_hash(self.pin_sha, "causal_close.pin_sha")
        if not isinstance(self.pin_object, dict) or not self.pin_object:
            raise MalformedLinkRefusal("causal_close.pin_object must be a non-empty dict")
        if not isinstance(self.arms, dict) or not self.arms:
            raise MalformedLinkRefusal("causal_close.arms must be a non-empty dict")


@dataclass(frozen=True)
class EventTypingLink:
    """L6 TYPED -- the event-typing audit. May bind VACUOUSLY (ruling #6): the audit ran and
    found no event claims to type -- that is certification content, tagged BOUND_VACUOUSLY, full
    maturity. Cites `FM184_EVENT_TYPING_JOIN`."""
    binding: str                             # L6_TYPED | L6_BOUND_VACUOUSLY
    audit: str
    join_handle: str

    def __post_init__(self) -> None:
        if self.binding not in _L6_BINDINGS:
            raise MalformedLinkRefusal(
                f"event_typing.binding must be one of {_L6_BINDINGS} (got {self.binding!r})")
        _require_str(self.audit, "event_typing.audit")
        _require_str(self.join_handle, "event_typing.join_handle")


@dataclass(frozen=True)
class Provenance:
    """The provenance record (schema field #8): filing numbers + freeze commits + stdout
    records + genre -- keeps the filings as the provenance record (prior (a))."""
    filings: Dict[str, str]                  # link -> filing number (+ commit)
    freeze_commits: Dict[str, str]           # link -> freeze commit
    genre: str                               # EXPLORATORY-DISCLOSED | CONFIRMATORY
    stdout_records: Tuple[str, ...]

    def __post_init__(self) -> None:
        if not isinstance(self.filings, dict) or not self.filings:
            raise MalformedLinkRefusal("provenance.filings must be a non-empty dict")
        _require_str(self.genre, "provenance.genre")


# =============================================================================================
# The entry (the accreting typed object; ruling #3)
# =============================================================================================
@dataclass(frozen=True)
class LibraryEntry:
    """One accreting library entry keyed by `(substrate_id x behavior_id)` (ruling #3). The
    nine schema fields: the L0..L6 links (`substrate` required; `behavior`..`event_typing`
    optional -- an entry paused at L2 is a typed citizen), `provenance`, and the DERIVED
    `maturity`. Frozen and strict-JSON round-trippable (`to_json`/`from_json`);
    manifest-digested (`manifest_digest`)."""
    substrate: SubstrateLink                 # L0, required (the identity anchor)
    behavior_id: str                         # the second key component (a stable identifier)
    provenance: Provenance
    behavior: Optional[BehaviorLink] = None          # L1
    mechanism: Optional[MechanismLink] = None        # L2
    state_quotient: Optional[StateQuotientLink] = None   # L3
    completeness: Optional[CompletenessLink] = None      # L4
    causal_close: Optional[CausalCloseLink] = None       # L5
    event_typing: Optional[EventTypingLink] = None       # L6

    def __post_init__(self) -> None:
        if not isinstance(self.substrate, SubstrateLink):
            raise MalformedLinkRefusal("entry.substrate must be a SubstrateLink (L0 required)")
        _require_str(self.behavior_id, "entry.behavior_id")
        if not isinstance(self.provenance, Provenance):
            raise MalformedLinkRefusal("entry.provenance must be a Provenance")
        _expected = {
            "behavior": BehaviorLink, "mechanism": MechanismLink,
            "state_quotient": StateQuotientLink, "completeness": CompletenessLink,
            "causal_close": CausalCloseLink, "event_typing": EventTypingLink,
        }
        for slot, cls in _expected.items():
            value = getattr(self, slot)
            if value is not None and not isinstance(value, cls):
                raise MalformedLinkRefusal(
                    f"entry.{slot} must be a {cls.__name__} or None (got {type(value).__name__})")

    # ---- identity + maturity ----------------------------------------------------------------
    @property
    def substrate_id(self) -> str:
        return self.substrate.substrate_id

    @property
    def key(self) -> Tuple[str, str]:
        """The accretion key (ruling #3): (substrate_id, behavior_id)."""
        return (self.substrate_id, self.behavior_id)

    @property
    def maturity(self) -> MaturityStatus:
        """The DERIVED maturity (schema field #9)."""
        return _compute_maturity(self)

    # ---- accretion (ruling #3: monotone promotion; typed refusals) --------------------------
    def accrete(self, *, substrate_id: str, behavior_id: str,
                provenance: Optional[Provenance] = None, **link_updates: Any) -> "LibraryEntry":
        """Accrete new/corrected links under the SAME key (ruling #3). Refuses a different
        substrate hash (`SubstrateKeyRefusal`), a different behavior id (`BehaviorKeyRefusal`),
        and any update whose result would LOWER maturity (`MaturityDemotionRefusal`). The
        returned entry is a new frozen object; the original is unchanged."""
        if substrate_id != self.substrate_id:
            raise SubstrateKeyRefusal(
                f"accretion substrate {substrate_id!r} != entry substrate {self.substrate_id!r} "
                "-- cross-substrate structure takes the SHAPE route, never accretion")
        if behavior_id != self.behavior_id:
            raise BehaviorKeyRefusal(
                f"accretion behavior {behavior_id!r} != entry behavior {self.behavior_id!r}")
        allowed = set(_LEVEL_SLOTS[1:])       # the substrate (L0) is the immutable anchor
        for slot in link_updates:
            if slot not in allowed:
                raise MalformedLinkRefusal(
                    f"accretion slot {slot!r} is not an accretable link {sorted(allowed)}")
        updates = dict(link_updates)
        if provenance is not None:
            updates["provenance"] = provenance
        candidate = replace(self, **updates)
        if candidate.maturity.rank < self.maturity.rank:
            raise MaturityDemotionRefusal(
                f"accretion would demote maturity {self.maturity.describe()} (rank "
                f"{self.maturity.rank}) -> {candidate.maturity.describe()} (rank "
                f"{candidate.maturity.rank}); corrections are new accretions, never demotions")
        return candidate

    # ---- serialization (strict-JSON round-trippable; manifest-digested) ---------------------
    def to_json_obj(self) -> Dict[str, Any]:
        """A strict-JSON object (tuples -> lists). Includes the DERIVED maturity for readers;
        `from_json_obj` RECOMPUTES maturity from the links, never trusting the stored value."""
        obj = _to_jsonable(self)
        obj["maturity"] = _to_jsonable(self.maturity)
        return obj

    def to_json(self) -> str:
        """The canonical byte-stable JSON string (sorted keys, compact separators)."""
        return json.dumps(self.to_json_obj(), sort_keys=True,
                          separators=(",", ":"), ensure_ascii=False)

    @staticmethod
    def from_json_obj(obj: Dict[str, Any]) -> "LibraryEntry":
        return _entry_from_obj(obj)

    @staticmethod
    def from_json(text: str) -> "LibraryEntry":
        return _entry_from_obj(json.loads(text))

    def manifest_digest(self) -> str:
        """The entry's content digest (house `protocol.manifest.manifest_digest`). Over the
        full strict-JSON object; the derived maturity is deterministic, so it is stable."""
        return manifest_digest(self.to_json_obj())


# =============================================================================================
# Shapes (ruling #4: declaration-gated; designs, never identities)
# =============================================================================================
@dataclass(frozen=True)
class ShapeRecord:
    """A DECLARED relational shape (ruling #4 / schema prior (d)). The RELATION is the
    first-class object; the fillers are >= 2 DISTINCT entry keys on (typically) different
    substrates; `invariance` is the claimed invariance across fillers. A shape licenses
    DESIGNS, never identities -- `identify()` always refuses. Any law-grade consequence stays
    Phoenix-gated (register-elevation class) -- this object carries none."""
    relation: str                            # the first-class relation (order/succession/route/...)
    fillers: Tuple[Tuple[str, str], ...]     # >= 2 distinct (substrate_id, behavior_id) keys
    invariance: str

    def __post_init__(self) -> None:
        _require_str(self.relation, "shape.relation")
        _require_str(self.invariance, "shape.invariance")
        norm = tuple(tuple(f) for f in self.fillers)
        object.__setattr__(self, "fillers", norm)
        if len(set(norm)) < 2:
            raise ShapeFillerRefusal(
                f"a shape needs >= 2 DISTINCT filler entries (got {len(set(norm))})")

    @staticmethod
    def declare(relation: str, fillers, invariance: str, *, intent: str = "design") -> "ShapeRecord":
        """Declare a shape. `intent` MUST be 'design' -- an 'identity'/'merge' intent refuses
        (shapes never identify entries; schema prior (d))."""
        if intent != "design":
            raise ShapeIdentityRefusal(
                f"a shape licenses DESIGNS, never identities (intent={intent!r}); two entries "
                "on different substrates never silently identify")
        return ShapeRecord(relation=relation,
                           fillers=tuple(tuple(f) for f in fillers), invariance=invariance)

    def identify(self) -> None:
        """Always refuses: a shape is a design prior, never a substrate identity (ruling #4)."""
        raise ShapeIdentityRefusal(
            "a shape declares a RELATION across fillers; it never merges/identifies the entries")

    def to_json_obj(self) -> Dict[str, Any]:
        return _to_jsonable(self)


# =============================================================================================
# Join edges (schema sec 4: earned amalgams OR typed obstructions, both first-class)
# =============================================================================================
@dataclass(frozen=True)
class AmalgamHandle:
    """A handle to an EARNED amalgam at a located grain (schema sec 4). Regime BEFORE closure
    (prior (e)): `closure_laws_available` echoes a completed `amalgamate.DoctrineChecklist`
    (conditions 1-5). The handle carries the amalgam's public shape, not the full carrier."""
    level: str                               # the amalgamation level ('adm'/'B'/'M')
    strict: bool                             # the mixed-path split flag
    doctrine_conditions: Tuple[bool, ...]    # the five DoctrineChecklist conditions
    closure_laws_available: bool             # all five conditions verified

    def __post_init__(self) -> None:
        _require_str(self.level, "amalgam.level")
        if len(self.doctrine_conditions) != 5:
            raise MalformedLinkRefusal("amalgam.doctrine_conditions must have 5 entries")
        if self.closure_laws_available != all(self.doctrine_conditions):
            raise MalformedLinkRefusal(
                "amalgam.closure_laws_available must equal all(doctrine_conditions) "
                "(regime before closure -- amalgamate sec 14)")

    @staticmethod
    def from_checklist(level: str, strict: bool, checklist: DoctrineChecklist) -> "AmalgamHandle":
        conds = (checklist.condition_1, checklist.condition_2, checklist.condition_3,
                 checklist.condition_4, checklist.condition_5)
        return AmalgamHandle(level=level, strict=strict, doctrine_conditions=conds,
                             closure_laws_available=checklist.closure_laws_available)


@dataclass(frozen=True)
class JoinEdge:
    """A first-class edge between two entries (schema sec 4). Stores EITHER an earned
    `AmalgamHandle` OR a typed `AmalgamationObstruction` -- a refusal is a citizen. An edge with
    NEITHER is a `JoinEdgeRefusal` (gate cell 7); an edge with BOTH is malformed."""
    source_key: Tuple[str, str]
    target_key: Tuple[str, str]
    grain: str                               # the located grain the join is posed at
    amalgam: Optional[AmalgamHandle] = None
    obstruction: Optional[AmalgamationObstruction] = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "source_key", tuple(self.source_key))
        object.__setattr__(self, "target_key", tuple(self.target_key))
        _require_str(self.grain, "join_edge.grain")
        has_amalgam = self.amalgam is not None
        has_obstruction = self.obstruction is not None
        if not has_amalgam and not has_obstruction:
            raise JoinEdgeRefusal(
                "a join edge must record a regime: an earned amalgam handle OR a typed "
                "AmalgamationObstruction (schema sec 4 prior (e))")
        if has_amalgam and has_obstruction:
            raise JoinEdgeRefusal(
                "a join edge records EITHER an earned amalgam OR an obstruction, never both")
        if has_amalgam and not isinstance(self.amalgam, AmalgamHandle):
            raise MalformedLinkRefusal("join_edge.amalgam must be an AmalgamHandle")
        if has_obstruction and not isinstance(self.obstruction, AmalgamationObstruction):
            raise MalformedLinkRefusal(
                "join_edge.obstruction must be an amalgamate.AmalgamationObstruction")

    @property
    def earned(self) -> bool:
        return self.amalgam is not None


# =============================================================================================
# The verification statuses + report (SKIP-aware; the FM.718 fix)
# =============================================================================================
PASS = "PASS"
RED = "RED"
SKIP = "SKIP"
_STATUSES = (PASS, RED, SKIP)


@dataclass(frozen=True)
class CheckResult:
    """One re-verification result (napkin 20c: a typed status + a public detail, never a bare
    bool). `status` is PASS/RED/SKIP; a SKIP is EXCLUDED from the denominator, never green."""
    name: str
    status: str
    detail: str

    def __post_init__(self) -> None:
        if self.status not in _STATUSES:
            raise MalformedLinkRefusal(f"check status must be one of {_STATUSES}")


@dataclass(frozen=True)
class VerificationReport:
    """A re-verification report (ruling #2 / schema sec 3). SKIP-aware: `denominator` counts
    only run checks (PASS + RED); a SKIP is reported and EXCLUDED, NEVER counted green (the
    FM.718 fix -- a never-run check that counted green). A red entry is QUARANTINED with the
    failing cell named, never silently green."""
    tier: str                                # "routine" | "deep"
    results: Tuple[CheckResult, ...]

    @property
    def passed(self) -> int:
        return sum(1 for r in self.results if r.status == PASS)

    @property
    def failed(self) -> int:
        return sum(1 for r in self.results if r.status == RED)

    @property
    def skipped(self) -> int:
        return sum(1 for r in self.results if r.status == SKIP)

    @property
    def denominator(self) -> int:
        """Run checks only -- SKIPs excluded (the FM.718 fix)."""
        return self.passed + self.failed

    @property
    def green(self) -> bool:
        """Green iff NO check failed AND at least one check ran. A SKIP alone is never green."""
        return self.failed == 0 and self.denominator > 0

    def result_for(self, name: str) -> CheckResult:
        for r in self.results:
            if r.name == name:
                return r
        raise KeyError(name)

    def summary(self) -> str:
        return (f"{self.tier}: {self.passed}/{self.denominator} PASS"
                + (f" ({self.skipped} SKIP)" if self.skipped else "")
                + (" GREEN" if self.green else " RED"))


# =============================================================================================
# The ROUTINE re-verification roster (ruling #2 cheap tier; schema sec 3) -- STORED records only
# =============================================================================================
def _tie(name: str, ok: bool, detail_ok: str, detail_bad: str) -> CheckResult:
    return CheckResult(name=name, status=(PASS if ok else RED),
                       detail=(detail_ok if ok else detail_bad))


def check_substrate_identity(entry: LibraryEntry, *, substrate_available: bool = True) -> CheckResult:
    """Routine substrate identity (schema sec 3 item 1, cheap tier). The recorded hashes are
    well-formed and distinct and the recipe resolves. SKIP-aware: if the substrate artifact is
    UNAVAILABLE the full rebuild-and-tie cannot run, so this returns SKIP (excluded, never
    green -- the FM.718 fix). The rebuild+tie itself is the DEEP roster (ruling #2)."""
    if not substrate_available:
        return CheckResult("substrate_identity", SKIP,
                           "substrate unavailable -- rebuild-and-tie deferred to the deep roster")
    s = entry.substrate
    ok = (bool(HASH_RE.fullmatch(s.weights_hash_fp32))
          and bool(HASH_RE.fullmatch(s.weights_hash_fp64))
          and s.weights_hash_fp32 != s.weights_hash_fp64
          and isinstance(s.rebuild_recipe, RebuildRecipe))
    return _tie("substrate_identity", ok,
                "both weights hashes well-formed and distinct; recipe present",
                "malformed or colliding substrate hashes / missing recipe")


def check_certificate_self_tie(entry: LibraryEntry) -> CheckResult:
    """Routine certificate self-tie (schema sec 3 item 2). RE-DERIVES Q_B from the stored
    per-column census (`sum(per_column_blocks) - cross_column_merges == Q_B`), checks the
    refinement inequality (`Q_M >= Q_B`), the basis breadth bound (`bound == k - 1`,
    `achieved <= bound`), and the endpoint-relative bound (`bound == k_M - k_0`). A tampered
    Q_B breaks the per-column tie -> RED (gate cell 3). SKIP if the L3 link is absent."""
    q = entry.state_quotient
    if q is None:
        return CheckResult("certificate_self_tie", SKIP, "no L3 state-quotient link to tie")
    checks = []
    derived_qb = sum(q.per_column_blocks) - q.cross_column_merges
    checks.append(("Q_B per-column tie", derived_qb == q.q_b,
                   f"sum({sum(q.per_column_blocks)}) - {q.cross_column_merges} = {derived_qb} vs Q_B {q.q_b}"))
    checks.append(("Q_M refines Q_B", q.q_m >= q.q_b, f"Q_M {q.q_m} >= Q_B {q.q_b}"))
    checks.append(("basis breadth bound", q.basis_bound == max(q.family_meet_k - 1, 0),
                   f"bound {q.basis_bound} vs k-1 {max(q.family_meet_k - 1, 0)}"))
    checks.append(("basis bound_met", q.basis_bound_met and q.basis_achieved <= q.basis_bound,
                   f"achieved {q.basis_achieved} <= bound {q.basis_bound}"))
    checks.append(("endpoint-relative bound", q.endpoint_bound == max(q.endpoint_km - q.endpoint_k0, 0),
                   f"bound {q.endpoint_bound} vs k_M-k_0 {max(q.endpoint_km - q.endpoint_k0, 0)}"))
    bad = [c for c in checks if not c[1]]
    ok = not bad
    detail = ("all self-ties hold: " + "; ".join(c[2] for c in checks)) if ok \
        else ("self-tie BROKEN: " + "; ".join(f"{c[0]} ({c[2]})" for c in bad))
    return _tie("certificate_self_tie", ok, detail, detail)


def check_drawer_invariants(entry: LibraryEntry) -> CheckResult:
    """Routine drawer invariants (schema sec 3 item 3). pi surjectivity (the banked crystallize
    flag + the necessary condition Q_M >= Q_B), inclusion-minimality (every basis member carries
    a strictly-positive private witness; count == achieved), and the FOUR INDEPENDENT completeness
    cells (the FINITE tower names exactly the four PACKET_COMPONENTS as its zero-witnesses; the
    UNRESOLVED tower carries the two-item missing roster -- no cell collapsed to a bool). The
    full pi-map re-run is the DEEP roster."""
    q = entry.state_quotient
    c = entry.completeness
    if q is None and c is None:
        return CheckResult("drawer_invariants", SKIP, "no L3/L4 links to check")
    checks = []
    if q is not None:
        checks.append(("pi surjective", q.pi_surjective and q.q_m >= q.q_b,
                       f"pi_surjective={q.pi_surjective}, Q_M {q.q_m} >= Q_B {q.q_b}"))
        pw_ok = (len(q.private_witnesses) == q.basis_achieved
                 and all(v > 0 for v in q.private_witnesses.values()))
        checks.append(("inclusion-minimal basis", pw_ok,
                       f"{len(q.private_witnesses)} members, all private witnesses > 0"))
    if c is not None:
        if c.tower_a_verdict == FINITE:
            four = tuple(c.tower_a_zero_cells) == tuple(PACKET_COMPONENTS)
            checks.append(("four independent cells", four,
                           f"zero-cells {tuple(c.tower_a_zero_cells)} vs {tuple(PACKET_COMPONENTS)}"))
        if c.tower_b_verdict == UNRESOLVED:
            roster = tuple(c.tower_b_missing) == (FINITE_CERT, INFINITE_CERT)
            checks.append(("UNRESOLVED missing roster", roster,
                           f"missing {tuple(c.tower_b_missing)}"))
    bad = [ck for ck in checks if not ck[1]]
    ok = not bad
    detail = ("invariants hold: " + "; ".join(ck[2] for ck in checks)) if ok \
        else ("invariant BROKEN: " + "; ".join(f"{ck[0]} ({ck[2]})" for ck in bad))
    return _tie("drawer_invariants", ok, detail, detail)


def check_pin_integrity(entry: LibraryEntry) -> CheckResult:
    """Routine causal-pin integrity (schema sec 3 item 4). Re-hashes the STORED forecast pin
    with the canonical convention and ties the recorded SHA. One mutated forecast row breaks the
    hash -> RED (gate cell 4). SKIP if the L5 link is absent."""
    cc = entry.causal_close
    if cc is None:
        return CheckResult("pin_integrity", SKIP, "no L5 causal-close link to tie")
    recomputed = canonical_pin_sha(cc.pin_object)
    ok = recomputed == cc.pin_sha
    return _tie("pin_integrity", ok,
                f"pin re-hash ties {cc.pin_sha[:12]}...",
                f"pin re-hash {recomputed[:12]}... != recorded {cc.pin_sha[:12]}... (tamper-evident)")


def check_provenance_liveness(entry: LibraryEntry, *,
                              prober: Optional[Callable[[str], bool]] = None) -> CheckResult:
    """Routine provenance liveness (schema sec 3 item 5). Cited filings/freeze commits present,
    stdout records named, genre tagged. SKIP-aware: if a `prober` is supplied and reports a cited
    artifact missing, this returns SKIP (excluded, never green)."""
    p = entry.provenance
    if prober is not None:
        for handle in p.stdout_records:
            if not prober(handle):
                return CheckResult("provenance_liveness", SKIP,
                                   f"cited artifact {handle!r} did not resolve -- excluded")
    ok = bool(p.filings) and bool(p.genre.strip()) and bool(p.freeze_commits)
    return _tie("provenance_liveness", ok,
                f"{len(p.filings)} filings, genre {p.genre!r}, {len(p.stdout_records)} stdout records",
                "provenance incomplete: missing filings / freeze commits / genre")


def verify_routine(entry: LibraryEntry, *, substrate_available: bool = True,
                   prober: Optional[Callable[[str], bool]] = None) -> VerificationReport:
    """The routine re-verification roster (ruling #2 cheap tier; schema sec 3): the five
    STORED-record ties. Deterministic, sub-second, SKIP-aware. Runs NO forward and rebuilds NO
    substrate."""
    results = (
        check_substrate_identity(entry, substrate_available=substrate_available),
        check_certificate_self_tie(entry),
        check_drawer_invariants(entry),
        check_pin_integrity(entry),
        check_provenance_liveness(entry, prober=prober),
    )
    return VerificationReport(tier="routine", results=results)


# =============================================================================================
# The DEEP re-verification roster (ruling #2 full-read tier) -- TYPED CALLABLES, not run routinely
# =============================================================================================
def deep_verify_substrate_identity(
        entry: LibraryEntry,
        hasher: Optional[Callable[[RebuildRecipe], Tuple[str, str]]]) -> CheckResult:
    """DEEP: rebuild the substrate from the recorded recipe and tie BOTH weights hashes (the
    [273] hash-literal discipline). `hasher(recipe) -> (fp32_hash, fp64_hash)`. SKIP if no
    hasher is supplied (substrate unavailable). NOT run by the routine gate cells (ruling #2)."""
    if hasher is None:
        return CheckResult("deep_substrate_identity", SKIP, "no substrate hasher supplied")
    h32, h64 = hasher(entry.substrate.rebuild_recipe)
    ok = (h32 == entry.substrate.weights_hash_fp32 and h64 == entry.substrate.weights_hash_fp64)
    return _tie("deep_substrate_identity", ok,
                "rebuilt substrate ties both banked hashes",
                "rebuilt substrate hashes do NOT tie the banked identity -- HALT")


def deep_verify_certificate_rerun(
        entry: LibraryEntry,
        crystallizer: Optional[Callable[[], CrystalRecord]]) -> CheckResult:
    """DEEP: re-run crystallize on the rebuilt declared system and tie the banked Q_B/Q_M
    exactly (as [276]'s re-run tied [275] -- cross-probe coherence). `crystallizer() ->
    CrystalRecord`. SKIP if none supplied. NOT run by the routine gate cells (ruling #2)."""
    q = entry.state_quotient
    if q is None:
        return CheckResult("deep_certificate_rerun", SKIP, "no L3 link to re-run")
    if crystallizer is None:
        return CheckResult("deep_certificate_rerun", SKIP, "no crystallizer supplied")
    record = crystallizer()
    qb = len(record.blocks_B)
    qm = len(record.blocks_M) if record.blocks_M is not None else None
    ok = (qb == q.q_b and qm == q.q_m
          and record.pi is not None and set(record.pi.values()) == set(range(qb)))
    return _tie("deep_certificate_rerun", ok,
                f"crystallize re-run ties Q_B={qb} / Q_M={qm}; pi surjective",
                f"crystallize re-run Q_B={qb}/Q_M={qm} does NOT tie banked {q.q_b}/{q.q_m}")


def deep_roster() -> Tuple[Tuple[str, str], ...]:
    """The named deep callables (ruling #2). The routine gate does NOT invoke these; a deep
    opt-in cell family (the `--with-slow` precedent) rebuilds the substrate and re-runs the
    certificate for available substrates (the [276] pattern)."""
    return (
        ("deep_substrate_identity",
         "rebuild from the recipe; tie BOTH weights hashes (the [273] discipline)"),
        ("deep_certificate_rerun",
         "re-run crystallize on the rebuild; tie banked Q_B/Q_M (the [276] pattern)"),
    )


# =============================================================================================
# Canonical digests
# =============================================================================================
def canonical_pin_sha(obj: Any) -> str:
    """The forecast-pin canonical SHA (the [277] convention): sha256 over
    `json.dumps(obj, sort_keys=True, separators=(",",":"))` of the parsed object. This ties
    the banked pin SHA `2edf7db4...` when `obj` is the parsed `forecast_277.json`."""
    encoded = json.dumps(obj, sort_keys=True, separators=(",", ":"))
    return sha256(encoded.encode("utf-8")).hexdigest()


# =============================================================================================
# Serialization plumbing (strict-JSON round-trip; generic to-jsonable, explicit from-obj)
# =============================================================================================
def _to_jsonable(x: Any) -> Any:
    """Recursively convert a frozen dataclass / tuple / dict of scalars to a strict-JSON object
    (dataclass -> dict, tuple -> list, dict -> dict). Scalars pass through. Opaque dicts (the
    forecast pin) are preserved verbatim."""
    if is_dataclass(x) and not isinstance(x, type):
        return {f.name: _to_jsonable(getattr(x, f.name)) for f in fields(x)}
    if isinstance(x, tuple) or isinstance(x, list):
        return [_to_jsonable(i) for i in x]
    if isinstance(x, dict):
        return {k: _to_jsonable(v) for k, v in x.items()}
    return x


def _rebuild_recipe_from(o: Dict[str, Any]) -> RebuildRecipe:
    return RebuildRecipe(family=o["family"], pipeline_handle=o["pipeline_handle"],
                         threads=int(o["threads"]))


def _substrate_from(o: Dict[str, Any]) -> SubstrateLink:
    return SubstrateLink(membership_proof=o["membership_proof"],
                         weights_hash_fp32=o["weights_hash_fp32"],
                         weights_hash_fp64=o["weights_hash_fp64"],
                         rebuild_recipe=_rebuild_recipe_from(o["rebuild_recipe"]))


def _behavior_from(o: Optional[Dict[str, Any]]) -> Optional[BehaviorLink]:
    if o is None:
        return None
    return BehaviorLink(definition=o["definition"], l1_audit=o["l1_audit"],
                        audit_rationale=o["audit_rationale"])


def _mechanism_from(o: Optional[Dict[str, Any]]) -> Optional[MechanismLink]:
    if o is None:
        return None
    return MechanismLink(closure_class=o["closure_class"],
                         carrier_roster=tuple(o["carrier_roster"]),
                         dominant_carrier=o["dominant_carrier"],
                         carrier_stability=dict(o["carrier_stability"]),
                         fan_residual_max=o["fan_residual_max"],
                         lens_distinct_signatures=int(o["lens_distinct_signatures"]),
                         lens_collision_pairs=int(o["lens_collision_pairs"]),
                         cross_path_coherence=o["cross_path_coherence"])


def _state_quotient_from(o: Optional[Dict[str, Any]]) -> Optional[StateQuotientLink]:
    if o is None:
        return None
    return StateQuotientLink(
        carrier_size=int(o["carrier_size"]), q_b=int(o["q_b"]), q_m=int(o["q_m"]),
        pi_surjective=bool(o["pi_surjective"]), rounds_b=int(o["rounds_b"]),
        sep_depth_max=int(o["sep_depth_max"]),
        per_column_blocks=tuple(int(v) for v in o["per_column_blocks"]),
        cross_column_merges=int(o["cross_column_merges"]), basis_kind=o["basis_kind"],
        basis_achieved=int(o["basis_achieved"]), basis_bound=int(o["basis_bound"]),
        basis_bound_met=bool(o["basis_bound_met"]), family_meet_k=int(o["family_meet_k"]),
        private_witnesses={k: int(v) for k, v in o["private_witnesses"].items()},
        endpoint_k0=int(o["endpoint_k0"]), endpoint_km=int(o["endpoint_km"]),
        endpoint_bound=int(o["endpoint_bound"]), endpoint_achieved=int(o["endpoint_achieved"]),
        witness_example=o["witness_example"])


def _completeness_from(o: Optional[Dict[str, Any]]) -> Optional[CompletenessLink]:
    if o is None:
        return None
    return CompletenessLink(
        tower_a_verdict=o["tower_a_verdict"],
        tower_a_stage=(None if o["tower_a_stage"] is None else int(o["tower_a_stage"])),
        tower_a_zero_cells=tuple(o["tower_a_zero_cells"]),
        tower_a_roster=tuple(int(v) for v in o["tower_a_roster"]),
        tower_b_verdict=o["tower_b_verdict"], tower_b_missing=tuple(o["tower_b_missing"]),
        tower_b_state_series=tuple(int(v) for v in o["tower_b_state_series"]),
        plateau_hazards=tuple(o["plateau_hazards"]),
        named_missing_roster=tuple(o["named_missing_roster"]), scope_split=o["scope_split"])


def _causal_close_from(o: Optional[Dict[str, Any]]) -> Optional[CausalCloseLink]:
    if o is None:
        return None
    return CausalCloseLink(
        edit=o["edit"], alpha_star=o["alpha_star"], target_flip=o["target_flip"],
        pin_sha=o["pin_sha"], pin_object=o["pin_object"], pin_recipe=o["pin_recipe"],
        arms=dict(o["arms"]), winners_tied=o["winners_tied"],
        margin_residual_max=o["margin_residual_max"], margin_bar=o["margin_bar"],
        fragile_census=int(o["fragile_census"]), collateral_flips=int(o["collateral_flips"]),
        selectivity_spots=tuple(o["selectivity_spots"]))


def _event_typing_from(o: Optional[Dict[str, Any]]) -> Optional[EventTypingLink]:
    if o is None:
        return None
    return EventTypingLink(binding=o["binding"], audit=o["audit"], join_handle=o["join_handle"])


def _provenance_from(o: Dict[str, Any]) -> Provenance:
    return Provenance(filings=dict(o["filings"]), freeze_commits=dict(o["freeze_commits"]),
                      genre=o["genre"], stdout_records=tuple(o["stdout_records"]))


def _entry_from_obj(o: Dict[str, Any]) -> LibraryEntry:
    """Reconstruct a `LibraryEntry` from its strict-JSON object; the derived maturity is
    RECOMPUTED, never trusted from the stored value."""
    return LibraryEntry(
        substrate=_substrate_from(o["substrate"]),
        behavior_id=o["behavior_id"],
        provenance=_provenance_from(o["provenance"]),
        behavior=_behavior_from(o.get("behavior")),
        mechanism=_mechanism_from(o.get("mechanism")),
        state_quotient=_state_quotient_from(o.get("state_quotient")),
        completeness=_completeness_from(o.get("completeness")),
        causal_close=_causal_close_from(o.get("causal_close")),
        event_typing=_event_typing_from(o.get("event_typing")),
    )


# #############################################################################################
# THE functional_spec ACCRETIVE EXTENSION (the s56 schema pass; frozen contract
# atlas_tools/docs/FUNCTIONAL_SPEC_EXTENSION_S56.md -- Phoenix's full authorization). This
# rides BESIDE LibraryEntry/ShapeRecord and retrofits NEITHER: declaration-gated ShapeRecords
# and LibraryEntry records remain valid citizens and upgrade by ACCRETION (never a rewrite).
#
# A FunctionalSpec is the functional-shape form the LIBRARY_INSTANTIATION_S53 Phoenix-prior
# rider named: a DOMAIN SPEC (the structure a substrate must expose) + per-instantiation
# BINDINGS + a computable TEST with witnesses + the constructions below. Membership is
# per-substrate BY PROOF; "same shape" is a THEOREM with per-substrate witnesses, never an
# identity. The ten accreted slots and their source laws (contract sec "The FunctionalSpec
# schema"):
#   1  relation (napkin 0l)                      6  reachable_range_requirement (C122; nap 20b)
#   2  domain_spec + bindings (prior rider)      7  planted_negative
#   3  test + witnesses                          8  realization_fidelity (C124/C125; +coverage)
#   4  null_constructor + alternative (C122/130) 9  staging (C131; two-field)
#   5  lens_class + transport_coords (C127/128)  10 carrier_retention (s54 rider)
#
# DISCIPLINE (as the drawer above): ASCII only; typed statuses never bare bools (napkin 20c);
# the stored records carry floats as DATA (bars, c_w, gap, null centers) but the membership
# arithmetic is COMPARISON only, never quotient logic; every public object cites its law.
# #############################################################################################

# ---- typed refusals for the functional_spec extension (each a first-class status) -----------
class FunctionalSpecRefusal(LibraryError):
    """Base for every functional_spec refusal -- a typed status, never a silently-repaired
    spec (the s56 extension's analogue of MalformedLinkRefusal for the drawer above)."""


class SpecConstructionRefusal(FunctionalSpecRefusal):
    """A functional spec is malformed: a MISSING required slot (no null_constructor / no
    planted_negative / no lens_class / no alternative_statement), a wrong-typed slot, or an
    internally impossible construction (c_lo >= c_bar; a non-member planted as MEMBER). 'A
    shape with no possible non-member is not a shape' (contract gate cell 1)."""


class NullConstantsRefusal(FunctionalSpecRefusal):
    """A spec's null was given as VALUES (a constants mapping / a bare number) where the
    CONSTRUCTOR recipe belongs. A functional spec ships its null CONSTRUCTOR (arch-matched
    construction through the identical machinery, committed tail probability), NEVER null
    constants -- their nulls do not travel (C122; contract gate cell 2)."""


class DisguiseCoordinateRefusal(FunctionalSpecRefusal):
    """A membership statistic was committed on a coordinate the spec DECLARES as per-draw /
    disguise. The content lives in the coordinate that TRANSPORTS; a statistic on a disguise
    coordinate reads absence where the content is fully present (C128; contract gate cell 3)."""


class StagingArityRefusal(FunctionalSpecRefusal):
    """A staging record was constructed as a single bit / single field. Staging is a TWO-field
    record -- COORDINATE staging and SYMBOLIC staging are opposite questions on one substrate
    (the quantity/word split); collapsing them to one bit erases the finding (C131; gate
    cell 4)."""


class StagingLensRefusal(FunctionalSpecRefusal):
    """A staging field was constructed without NAMING its lens. Every staging claim -- presence
    OR absence -- names the lens under which it is posed (the C128 negative-claim rider: absence
    claims are lens-indexed; contract gate cell 4)."""


class MembershipProofRefusal(FunctionalSpecRefusal):
    """A filler membership was asserted without witnesses or without certification handles, or a
    declaration-gated filler was upgraded to functional without a proof. Membership is BY PROOF
    (per-substrate witnesses + certification), never a bare assertion (contract gate cell 5)."""


class CarrierRetentionRefusal(FunctionalSpecRefusal):
    """A JOIN-eligible entry was stored without a raw-carrier handle, or a non-join-eligible
    entry did not TYPE its boundary. A library storing only summaries is provably lossy under
    joins; the honest boundary (DEEP-SKIP) is made visible, never silently passed (the s54
    carrier-retention rider; contract gate cell 6)."""


# ---- membership verdicts (the [284] typed (c_w, gap) plane; napkin 15 sub-verdicts) ---------
MEMBER = "MEMBER"
NONMEMBER_RESOLVED = "NONMEMBER_RESOLVED"
DRAW_UNRESOLVED = "UNRESOLVED"       # the near-degenerate-gap tie-lottery branch (C124 visibility)
INDETERMINATE = "INDETERMINATE"
MEMBERSHIP_VERDICTS = (MEMBER, NONMEMBER_RESOLVED, DRAW_UNRESOLVED, INDETERMINATE)
_NONMEMBER_VERDICTS = (NONMEMBER_RESOLVED, DRAW_UNRESOLVED)

# ---- staging + realization + carrier dispositions (typed, never bare) -----------------------
STAGED = "STAGED"
NOT_STAGED = "NOT_STAGED"
PARTIAL = "PARTIAL"
NOT_APPLICABLE = "NOT_APPLICABLE"    # a spec that does not POSE this coordinate (typed, not blank)
MEASURED = "MEASURED"
_STAGING_DISPOSITIONS = (STAGED, NOT_STAGED, PARTIAL, NOT_APPLICABLE)
_STAGING_KINDS = ("COORDINATE", "SYMBOLIC")
JOIN_ELIGIBLE = "JOIN_ELIGIBLE"
NOT_JOIN_ELIGIBLE = "NOT_JOIN_ELIGIBLE"
_CARRIER_ELIGIBILITY = (JOIN_ELIGIBLE, NOT_JOIN_ELIGIBLE)


def _require_real(value: Any, label: str) -> None:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise SpecConstructionRefusal(f"{label} must be a real number (got {value!r})")


# ---- slot 2: domain_spec + bindings ---------------------------------------------------------
@dataclass(frozen=True)
class DomainSpec:
    """Slot 2 (the Phoenix-prior rider): what a substrate must EXPOSE for the test to be posable
    (`structure_required`) + how THIS instantiation binds it (`bindings`). The domain is the
    shape's precondition; the bindings are the per-instantiation realization (config, roster,
    the fork chain)."""
    structure_required: str
    bindings: str

    def __post_init__(self) -> None:
        _require_str(self.structure_required, "domain.structure_required")
        _require_str(self.bindings, "domain.bindings")


# ---- slot 3: the computable test (the typed (c_w, gap) plane) + per-filler witnesses ---------
@dataclass(frozen=True)
class TypedPlane:
    """Slot 3's decision rule: the (c_w, gap) typed plane ([284] sec 2a). MACHINE-EVALUABLE so
    the gate RE-DERIVES each witness's verdict from its (c_w, gap) and ties the recorded verdict
    (a tampered bar breaks the tie -> RED; contract gate cell 7). Bars are stored as DATA; the
    arithmetic here is comparison only. `committed_coordinate` names the coordinate the statistic
    is read on -- the FunctionalSpec refuses it if that is a declared disguise coordinate."""
    statistic: str
    committed_coordinate: str
    c_bar: float                 # MEMBER threshold (upper)
    c_lo: float                  # NONMEMBER / UNRESOLVED threshold (lower)
    gap_bar: float               # the resolution gap bar (sigma1/sigma2)

    def __post_init__(self) -> None:
        _require_str(self.statistic, "test.statistic")
        _require_str(self.committed_coordinate, "test.committed_coordinate")
        _require_real(self.c_bar, "test.c_bar")
        _require_real(self.c_lo, "test.c_lo")
        _require_real(self.gap_bar, "test.gap_bar")
        if not self.c_lo < self.c_bar:
            raise SpecConstructionRefusal(
                f"test.c_lo ({self.c_lo}) must be < test.c_bar ({self.c_bar})")
        if self.gap_bar <= 0:
            raise SpecConstructionRefusal("test.gap_bar must be positive")

    def verdict(self, c_w: float, gap: float) -> str:
        """Apply the typed plane to an observed (c_w, gap) ([284] sec 2a). MEMBER is checked
        first and is gap-independent (the resolution-robust clause: the 1x arm went MEMBER at a
        near-degenerate gap)."""
        if c_w > self.c_bar:
            return MEMBER
        if c_w < self.c_lo and gap >= self.gap_bar:
            return NONMEMBER_RESOLVED
        if c_w < self.c_lo and gap < self.gap_bar:
            return DRAW_UNRESOLVED
        return INDETERMINATE


@dataclass(frozen=True)
class ArmWitness:
    """One arm's committed witness: the observed (c_w, gap) and the RECORDED verdict, plus the
    disclosed riders (context only, never scored). The gate ties `plane.verdict(c_w, gap) ==
    verdict` (contract gate cell 7)."""
    arm: str                     # "2x" | "1x"
    role: str                    # "PRIMARY" | "SECONDARY"
    c_w: float
    gap: float
    verdict: str
    disclosed: Dict[str, Any]    # zA sibling, half-stability (DEMOTED), singular values, EF -- context

    def __post_init__(self) -> None:
        _require_str(self.arm, "arm_witness.arm")
        _require_str(self.role, "arm_witness.role")
        _require_real(self.c_w, "arm_witness.c_w")
        _require_real(self.gap, "arm_witness.gap")
        if self.verdict not in MEMBERSHIP_VERDICTS:
            raise SpecConstructionRefusal(
                f"arm_witness.verdict must be one of {MEMBERSHIP_VERDICTS} (got {self.verdict!r})")
        if not isinstance(self.disclosed, dict):
            raise SpecConstructionRefusal("arm_witness.disclosed must be a dict (context riders)")


@dataclass(frozen=True)
class MembershipProof:
    """Slot 3's witness (per filler): a substrate's membership BY PROOF. Carries the filler id,
    the population roster, the per-arm witnesses, the fork-iii precondition disposition, the
    certification handles (filing / freeze / pin), and the raw-carrier pointer. A proof with NO
    arm witnesses or NO certification handles is a typed MembershipProofRefusal -- membership is
    never a bare assertion (contract gate cell 5)."""
    filler: str
    population_roster: str
    arms: Tuple[ArmWitness, ...]
    precondition: str
    certification: Dict[str, str]
    carrier_pointer: str

    def __post_init__(self) -> None:
        _require_str(self.filler, "membership_proof.filler")
        _require_str(self.population_roster, "membership_proof.population_roster")
        object.__setattr__(self, "arms", tuple(self.arms))
        if not self.arms:
            raise MembershipProofRefusal(
                "a membership proof needs >= 1 arm witness -- membership is BY PROOF, never asserted")
        for a in self.arms:
            if not isinstance(a, ArmWitness):
                raise SpecConstructionRefusal("membership_proof.arms must be ArmWitness records")
        if not isinstance(self.certification, dict) or not self.certification:
            raise MembershipProofRefusal(
                "a membership proof needs certification handles (filing / freeze / pin)")
        _require_str(self.precondition, "membership_proof.precondition")
        _require_str(self.carrier_pointer, "membership_proof.carrier_pointer")


# ---- slot 4: null_constructor + alternative_statement (C122 + C130) -------------------------
@dataclass(frozen=True)
class NullConstructor:
    """Slot 4 (C122 + C130): the null as a RECIPE, never constants. `recipe` is the arch-matched
    construction through the identical machinery (or, for a coordinate statistic, the exact
    analytic null); `tail_method` names HOW the committed tail probability is computed; `matched`
    names what the null is matched to (arch / (P) / dimension). Constructing a null from VALUES
    (a constants mapping) instead of a recipe is refused at the NullTyping slot
    (NullConstantsRefusal, C122's teeth)."""
    recipe: str
    tail_method: str
    matched: str

    def __post_init__(self) -> None:
        _require_str(self.recipe, "null_constructor.recipe")
        _require_str(self.tail_method, "null_constructor.tail_method")
        _require_str(self.matched, "null_constructor.matched")


@dataclass(frozen=True)
class AlternativeStatement:
    """C130: WHICH alternative the null TYPES ('beats random' is not 'beats the rival
    mechanism'). `alternative` states it; `veto_control` is the default committed control arm
    where the live rival is TRAINED structure ([288]'s P3 / [289]'s trained-reference repair) --
    a VetoControl statement, or a typed 'NOT_REQUIRED: <reason>' where the null is analytic (no
    trained rival in play)."""
    alternative: str
    veto_control: str

    def __post_init__(self) -> None:
        _require_str(self.alternative, "alternative_statement.alternative")
        _require_str(self.veto_control, "alternative_statement.veto_control")


@dataclass(frozen=True)
class NullTyping:
    """Slot 4: the null CONSTRUCTOR (C122) + the ALTERNATIVE it types (C130). A null given as
    VALUES (a constants mapping / a bare number) instead of a NullConstructor recipe is a typed
    NullConstantsRefusal; a missing constructor or missing alternative is a SpecConstructionRefusal
    (the 'missing null_constructor / missing alternative_statement' adversaries, gate cell 1)."""
    null_constructor: Optional[NullConstructor] = None
    alternative_statement: Optional[AlternativeStatement] = None

    def __post_init__(self) -> None:
        nc = self.null_constructor
        if nc is None:
            raise SpecConstructionRefusal("a functional spec MUST carry a null_constructor (C122)")
        if not isinstance(nc, NullConstructor):
            if isinstance(nc, (dict, list, tuple, int, float)):
                raise NullConstantsRefusal(
                    "the null is a CONSTRUCTOR (a recipe), never null VALUES/constants -- their "
                    "nulls do not travel (C122). Put the printed range in reachable_range instead")
            raise SpecConstructionRefusal("null_typing.null_constructor must be a NullConstructor")
        if self.alternative_statement is None:
            raise SpecConstructionRefusal(
                "a functional spec MUST state WHICH alternative its null types (C130)")
        if not isinstance(self.alternative_statement, AlternativeStatement):
            raise SpecConstructionRefusal(
                "null_typing.alternative_statement must be an AlternativeStatement")


# ---- slot 5: lens_class + transport_coordinates (C127 + C128) -------------------------------
@dataclass(frozen=True)
class LensClass:
    """C127: the declared coefficient system / lens class -- a summary is read THROUGH a lens,
    and structure can sit entirely below a lens class. `coefficient_system` (e.g. norm-grade
    real-coordinate), `precision` (fp64), `statistic_grade` (|cos| at d=6), `unread` (what this
    lens does NOT resolve -- the honest lens boundary named in the claim)."""
    coefficient_system: str
    precision: str
    statistic_grade: str
    unread: str

    def __post_init__(self) -> None:
        _require_str(self.coefficient_system, "lens_class.coefficient_system")
        _require_str(self.precision, "lens_class.precision")
        _require_str(self.statistic_grade, "lens_class.statistic_grade")
        _require_str(self.unread, "lens_class.unread")


@dataclass(frozen=True)
class TransportCoordinates:
    """C128: the derivation of which coordinates TRANSPORT vs which are per-draw DISGUISE.
    `transport_coordinate` carries the membership statistic (survives instantiation);
    `disguise_coordinates` re-randomize per instantiation (declared disguise dimensions);
    `derivation` states WHY. A statistic committed on a disguise coordinate is refused at the
    FunctionalSpec (DisguiseCoordinateRefusal)."""
    transport_coordinate: str
    disguise_coordinates: Tuple[str, ...]
    derivation: str

    def __post_init__(self) -> None:
        _require_str(self.transport_coordinate, "transport_coordinates.transport_coordinate")
        object.__setattr__(self, "disguise_coordinates", tuple(self.disguise_coordinates))
        if not self.disguise_coordinates:
            raise SpecConstructionRefusal(
                "transport_coordinates.disguise_coordinates must name >= 1 declared disguise "
                "dimension (the per-draw coordinate is part of the disguise -- C128)")
        for d in self.disguise_coordinates:
            _require_str(d, "transport_coordinates.disguise_coordinate")
        _require_str(self.derivation, "transport_coordinates.derivation")


@dataclass(frozen=True)
class LensAndTransport:
    """Slot 5: the declared LensClass (C127) + the TransportCoordinates derivation (C128). A
    missing lens_class is the 'missing lens_class' adversary (gate cell 1)."""
    lens_class: Optional[LensClass] = None
    transport_coordinates: Optional[TransportCoordinates] = None

    def __post_init__(self) -> None:
        if self.lens_class is None:
            raise SpecConstructionRefusal("a functional spec MUST declare its lens_class (C127)")
        if not isinstance(self.lens_class, LensClass):
            raise SpecConstructionRefusal("lens_and_transport.lens_class must be a LensClass")
        if self.transport_coordinates is None:
            raise SpecConstructionRefusal(
                "a functional spec MUST derive its transport_coordinates (C128)")
        if not isinstance(self.transport_coordinates, TransportCoordinates):
            raise SpecConstructionRefusal(
                "lens_and_transport.transport_coordinates must be a TransportCoordinates")


# ---- slot 6: reachable_range_requirement (C122; napkin 20b elevated) ------------------------
@dataclass(frozen=True)
class ReachableRangeRequirement:
    """Slot 6 (C122, napkin 20b elevated to the spec's own definition): every instantiation
    prints its null's reachable range BEFORE the bars pin. `obligation` is the spec-level
    requirement; `printed_range` is the DATA printed at this instantiation's burn (the null's
    center/SD/tail table) -- stored so the range is a standing record, not a transient stdout
    line."""
    obligation: str
    printed_range: Dict[str, Any]

    def __post_init__(self) -> None:
        _require_str(self.obligation, "reachable_range.obligation")
        if not isinstance(self.printed_range, dict) or not self.printed_range:
            raise SpecConstructionRefusal(
                "reachable_range.printed_range must be a non-empty dict (the null range printed "
                "before the bars pinned -- napkin 20b)")


# ---- slot 7: planted_negative ---------------------------------------------------------------
@dataclass(frozen=True)
class PlantedNegative:
    """Slot 7: a DECLARED substrate that must FAIL the test -- the gate adversary and the
    definition's teeth ('a shape with no possible non-member is not a shape'). `declared_substrate`
    names it; `must_fail_verdict` is the typed NON-member verdict it must land; `rationale` states
    why it must fail."""
    declared_substrate: str
    must_fail_verdict: str
    rationale: str

    def __post_init__(self) -> None:
        _require_str(self.declared_substrate, "planted_negative.declared_substrate")
        _require_str(self.rationale, "planted_negative.rationale")
        if self.must_fail_verdict not in _NONMEMBER_VERDICTS:
            raise SpecConstructionRefusal(
                f"planted_negative.must_fail_verdict must be a NON-member verdict "
                f"{_NONMEMBER_VERDICTS} (got {self.must_fail_verdict!r}) -- a planted negative "
                "that could pass is not a negative")


# ---- slot 8: realization_fidelity (C124/C125) with optional coverage sub-field --------------
@dataclass(frozen=True)
class CoverageForecast:
    """The optional typed coverage sub-field (s56 lead addition; provenance e101/e102 + the s56
    discussion): does the mechanism's value-space image span held-out values -- the weights-grain
    generalization forecast read (C120's forecast-obligation class)."""
    obligation: str
    held_out_span: str
    disposition: str

    def __post_init__(self) -> None:
        _require_str(self.obligation, "coverage.obligation")
        _require_str(self.held_out_span, "coverage.held_out_span")
        _require_str(self.disposition, "coverage.disposition")


@dataclass(frozen=True)
class RealizationFidelity:
    """Slot 8 (C124/C125): the THIRD certificate beside behavior/mechanism -- authority SHARE
    plus territory MAP (authority is a territory, not a scalar; the mechanism is its own
    referee). A membership-shape spec that poses no authority read types
    `disposition = NOT_APPLICABLE` with a reason (a typed not-applicability, never a bare
    absence). `coverage` is the optional coverage sub-field; `freedom` is the optional
    FreedomProfile certificate sub-field (the s58 accretion 2 -- the certificate-grain
    complement of `coverage`; OPTIONAL, so every existing entry is absent-typed and remains a
    valid citizen, exactly as `coverage`)."""
    disposition: str
    authority_share: str
    territory_map: str
    reason: str
    coverage: Optional[CoverageForecast] = None
    freedom: Optional["FreedomProfile"] = None   # <-- the s58 accretion 2 (OPTIONAL; the coverage precedent)

    def __post_init__(self) -> None:
        if self.disposition not in (MEASURED, NOT_APPLICABLE):
            raise SpecConstructionRefusal(
                f"realization_fidelity.disposition must be {MEASURED!r} or {NOT_APPLICABLE!r}")
        _require_str(self.authority_share, "realization_fidelity.authority_share")
        _require_str(self.territory_map, "realization_fidelity.territory_map")
        _require_str(self.reason, "realization_fidelity.reason")
        if self.coverage is not None and not isinstance(self.coverage, CoverageForecast):
            raise SpecConstructionRefusal(
                "realization_fidelity.coverage must be a CoverageForecast or None")
        if self.freedom is not None and not isinstance(self.freedom, FreedomProfile):
            raise SpecConstructionRefusal(
                "realization_fidelity.freedom must be a FreedomProfile or None (s58 accretion 2)")


# ---- slot 9: staging (C131; the two-field quantity/word record) -----------------------------
@dataclass(frozen=True)
class StagingField:
    """One field of the two-field staging record (C131): a `kind` (COORDINATE | SYMBOLIC), a
    typed `disposition`, and -- REQUIRED -- the `lens` under which the claim is posed. A field
    without a lens is a StagingLensRefusal (the C128 negative-claim rider: absence claims name
    their lens)."""
    kind: str
    disposition: str
    lens: str

    def __post_init__(self) -> None:
        if self.kind not in _STAGING_KINDS:
            raise SpecConstructionRefusal(
                f"staging_field.kind must be one of {_STAGING_KINDS} (got {self.kind!r})")
        if self.disposition not in _STAGING_DISPOSITIONS:
            raise SpecConstructionRefusal(
                f"staging_field.disposition must be one of {_STAGING_DISPOSITIONS} "
                f"(got {self.disposition!r})")
        if not isinstance(self.lens, str) or not self.lens.strip():
            raise StagingLensRefusal(
                "a staging field MUST name its lens (C128 negative-claim rider: every staging "
                "claim -- presence or absence -- is lens-indexed)")


@dataclass(frozen=True)
class StagingRecord:
    """Slot 9 (C131): the TWO-field staging record -- COORDINATE staging and SYMBOLIC staging,
    each a StagingField with its own lens. NEVER a single bit: 'does the net stage the
    composition' is two questions with opposite answers (the intermediate as internal COORDINATES
    vs BOUND to a readable symbol). A single-field / bare-bit construction is a StagingArityRefusal."""
    coordinate: StagingField
    symbolic: StagingField

    def __post_init__(self) -> None:
        if not isinstance(self.coordinate, StagingField) or not isinstance(self.symbolic, StagingField):
            raise StagingArityRefusal(
                "staging is a TWO-field record (a COORDINATE field and a SYMBOLIC field, each "
                "lens-named), never a single bit (C131)")
        if self.coordinate.kind != "COORDINATE":
            raise SpecConstructionRefusal("staging.coordinate must be the COORDINATE field")
        if self.symbolic.kind != "SYMBOLIC":
            raise SpecConstructionRefusal("staging.symbolic must be the SYMBOLIC field")

    @staticmethod
    def not_applicable(coordinate_lens: str, symbolic_lens: str) -> "StagingRecord":
        """The founding-entry disposition: a membership-shape spec poses no staging claim. BOTH
        fields are typed NOT_APPLICABLE, EACH still naming its lens -- the two-field + lens
        discipline holds even for not-applicable (a lens-less absence is refused)."""
        return StagingRecord(
            coordinate=StagingField("COORDINATE", NOT_APPLICABLE, coordinate_lens),
            symbolic=StagingField("SYMBOLIC", NOT_APPLICABLE, symbolic_lens))


# ---- slot 10: carrier_retention (the s54 rider) ---------------------------------------------
@dataclass(frozen=True)
class CarrierRetention:
    """Slot 10 (the s54 carrier-retention rider): every JOIN-eligible entry retains -- or
    hash-points to with per-load verification -- enough RAW CARRIER to re-run future saturation
    at join time (a library storing only summaries is provably lossy under joins). A JOIN_ELIGIBLE
    entry with NO carrier handle is a CarrierRetentionRefusal; a NOT_JOIN_ELIGIBLE entry TYPES its
    boundary (the honest DEEP-SKIP pattern), never silently passing."""
    eligibility: str
    carrier_handle: str
    verification: str
    boundary_reason: str

    def __post_init__(self) -> None:
        if self.eligibility not in _CARRIER_ELIGIBILITY:
            raise SpecConstructionRefusal(
                f"carrier_retention.eligibility must be one of {_CARRIER_ELIGIBILITY}")
        if self.eligibility == JOIN_ELIGIBLE:
            if not isinstance(self.carrier_handle, str) or not self.carrier_handle.strip():
                raise CarrierRetentionRefusal(
                    "a JOIN_ELIGIBLE entry MUST retain a raw-carrier handle (or a hash-pointer with "
                    "per-load verification) -- gluing quotiented summaries misses mixed words")
            _require_str(self.verification, "carrier_retention.verification")
        else:  # NOT_JOIN_ELIGIBLE
            if not isinstance(self.boundary_reason, str) or not self.boundary_reason.strip():
                raise CarrierRetentionRefusal(
                    "a NOT_JOIN_ELIGIBLE entry MUST type its boundary (the honest DEEP-SKIP made "
                    "visible), never silently pass")


# ---- the FunctionalSpec (the ten slots woven; frozen, round-trippable, manifest-digested) ----
@dataclass(frozen=True)
class FunctionalSpec:
    """The functional-shape form (the Phoenix-prior rider), the ACCRETIVE s56 extension. The ten
    slots: `relation` (1), `domain` (2), `test` + `witnesses` (3), `null_typing` (4),
    `lens_and_transport` (5), `reachable_range` (6), `planted_negative` (7),
    `realization_fidelity` (8), `staging` (9), `carrier_retention` (10). Required compound slots
    default None and refuse None with a slot-naming SpecConstructionRefusal (the gate-cell-1
    'missing X' adversaries); `witnesses` may be empty (a declared-but-unfilled spec is a citizen)
    but each witness is a valid MembershipProof. Frozen, strict-JSON round-trippable, and
    manifest-digested (as LibraryEntry)."""
    relation: str
    domain: DomainSpec
    test: TypedPlane
    witnesses: Tuple[MembershipProof, ...] = ()
    null_typing: Optional[NullTyping] = None
    lens_and_transport: Optional[LensAndTransport] = None
    reachable_range: Optional[ReachableRangeRequirement] = None
    planted_negative: Optional[PlantedNegative] = None
    realization_fidelity: Optional[RealizationFidelity] = None
    staging: Optional[StagingRecord] = None
    carrier_retention: Optional[CarrierRetention] = None

    def __post_init__(self) -> None:
        _require_str(self.relation, "functional_spec.relation")
        if not isinstance(self.domain, DomainSpec):
            raise SpecConstructionRefusal("functional_spec.domain must be a DomainSpec")
        if not isinstance(self.test, TypedPlane):
            raise SpecConstructionRefusal("functional_spec.test must be a TypedPlane")
        object.__setattr__(self, "witnesses", tuple(self.witnesses))
        for w in self.witnesses:
            if not isinstance(w, MembershipProof):
                raise SpecConstructionRefusal("functional_spec.witnesses must be MembershipProof records")
        # required compound slots -- a None is the typed 'missing X' refusal (gate cell 1)
        required = {
            "null_typing": (self.null_typing, NullTyping,
                            "a null_constructor + alternative_statement (C122/C130)"),
            "lens_and_transport": (self.lens_and_transport, LensAndTransport,
                                   "a lens_class + transport_coordinates (C127/C128)"),
            "reachable_range": (self.reachable_range, ReachableRangeRequirement,
                                "a reachable_range_requirement (C122, napkin 20b)"),
            "planted_negative": (self.planted_negative, PlantedNegative,
                                 "a planted_negative ('a shape with no non-member is not a shape')"),
            "realization_fidelity": (self.realization_fidelity, RealizationFidelity,
                                     "a realization_fidelity certificate (C124/C125)"),
            "staging": (self.staging, StagingRecord, "a two-field staging record (C131)"),
            "carrier_retention": (self.carrier_retention, CarrierRetention,
                                  "a carrier_retention record (the s54 rider)"),
        }
        for slot, (value, cls, what) in required.items():
            if value is None:
                raise SpecConstructionRefusal(f"a functional spec MUST carry {what} [slot {slot!r}]")
            if not isinstance(value, cls):
                raise SpecConstructionRefusal(
                    f"functional_spec.{slot} must be a {cls.__name__} (got {type(value).__name__})")
        # C128 cross-slot invariant: the statistic must be committed on the TRANSPORT coordinate,
        # never a declared disguise coordinate.
        tc = self.lens_and_transport.transport_coordinates
        if self.test.committed_coordinate in tc.disguise_coordinates:
            raise DisguiseCoordinateRefusal(
                f"the membership statistic is committed on {self.test.committed_coordinate!r}, a "
                f"DECLARED per-draw DISGUISE coordinate {tc.disguise_coordinates} -- a statistic on "
                "a disguise coordinate reads absence where the content transports (C128)")
        if self.test.committed_coordinate != tc.transport_coordinate:
            raise SpecConstructionRefusal(
                f"the test's committed coordinate {self.test.committed_coordinate!r} is neither the "
                f"transport coordinate {tc.transport_coordinate!r} nor a declared disguise coordinate")

    # ---- serialization (strict-JSON round-trippable; manifest-digested) ---------------------
    def to_json_obj(self) -> Dict[str, Any]:
        return _to_jsonable(self)

    def to_json(self) -> str:
        return json.dumps(self.to_json_obj(), sort_keys=True,
                          separators=(",", ":"), ensure_ascii=False)

    @staticmethod
    def from_json_obj(obj: Dict[str, Any]) -> "FunctionalSpec":
        return _functional_spec_from_obj(obj)

    @staticmethod
    def from_json(text: str) -> "FunctionalSpec":
        return _functional_spec_from_obj(json.loads(text))

    def manifest_digest(self) -> str:
        """The spec's content digest (house `protocol.manifest.manifest_digest`) over the full
        strict-JSON object -- stable across reload (as LibraryEntry)."""
        return manifest_digest(self.to_json_obj())


# ---- the declaration-gated -> functional upgrade (ruling #4 interim -> the target form) ------
@dataclass(frozen=True)
class FunctionalShape:
    """The UPGRADE of a declaration-gated `ShapeRecord` (s53 ruling #4, the INTERIM form) to a
    functional shape (the Phoenix-prior rider's TARGET): the DECLARED ShapeRecord + the
    FunctionalSpec that gives it a computable test + the per-filler MembershipProofs re-passing
    that test by proof. Declaration-gated entries remain valid citizens and upgrade by ACCRETION
    (never a retrofit). It still licenses DESIGNS, never identities -- the ShapeRecord's identity
    refusal carries. A declared filler upgraded WITHOUT a membership proof is a
    MembershipProofRefusal (contract gate cell 5)."""
    declaration: ShapeRecord
    spec: FunctionalSpec
    proofs: Tuple[MembershipProof, ...]

    def __post_init__(self) -> None:
        if not isinstance(self.declaration, ShapeRecord):
            raise SpecConstructionRefusal("functional_shape.declaration must be a ShapeRecord")
        if not isinstance(self.spec, FunctionalSpec):
            raise SpecConstructionRefusal("functional_shape.spec must be a FunctionalSpec")
        object.__setattr__(self, "proofs", tuple(self.proofs))
        for p in self.proofs:
            if not isinstance(p, MembershipProof):
                raise SpecConstructionRefusal("functional_shape.proofs must be MembershipProof records")
        proof_fillers = {p.filler for p in self.proofs}
        for key in self.declaration.fillers:
            token = _filler_token(key)
            if token not in proof_fillers:
                raise MembershipProofRefusal(
                    f"declared filler {token!r} upgraded to functional WITHOUT a membership proof "
                    "-- membership is by proof, per substrate (the upgrade never asserts)")

    @staticmethod
    def upgrade(declaration: ShapeRecord, spec: FunctionalSpec,
                proofs) -> "FunctionalShape":
        """Upgrade a declaration-gated ShapeRecord to a functional shape by attaching the spec and
        the per-filler proofs. Every declared filler MUST carry a proof (keyed by
        `_filler_token`), else MembershipProofRefusal."""
        return FunctionalShape(declaration=declaration, spec=spec, proofs=tuple(proofs))

    def to_json_obj(self) -> Dict[str, Any]:
        return _to_jsonable(self)


def _filler_token(key: Tuple[str, str]) -> str:
    """The canonical filler token joining a (substrate_id, behavior_id) key -- the handle a
    MembershipProof carries to match a declared ShapeRecord filler on upgrade."""
    k = tuple(key)
    return f"{k[0]}::{k[1]}"


# ---- the functional-spec re-verification (the tamper-detecting reverdict tie) ---------------
def check_test_reverdict(spec: FunctionalSpec) -> CheckResult:
    """Routine functional-spec self-tie: RE-DERIVE each witness arm's verdict from its (c_w, gap)
    via the typed plane and tie the recorded verdict. A tampered bar (e.g. c_bar mutated above an
    observed c_w) re-derives a different verdict -> RED (the founding-entry adversary, contract
    gate cell 7). SKIP if the spec carries no witnesses (a declared-but-unfilled spec)."""
    arm_witnesses = [(p, a) for p in spec.witnesses for a in p.arms]
    if not arm_witnesses:
        return CheckResult("test_reverdict", SKIP, "no witnesses to reverdict")
    bad = []
    for proof, a in arm_witnesses:
        rederived = spec.test.verdict(a.c_w, a.gap)
        if rederived != a.verdict:
            bad.append(f"{proof.filler}/{a.arm}: (c_w={a.c_w}, gap={a.gap}) re-derives "
                       f"{rederived} != recorded {a.verdict}")
    ok = not bad
    detail = ("every arm's recorded verdict ties the typed-plane re-derivation ("
              + "; ".join(f"{p.filler}/{a.arm}={a.verdict}" for p, a in arm_witnesses) + ")") if ok \
        else ("reverdict BROKEN: " + "; ".join(bad))
    return _tie("test_reverdict", ok, detail, detail)


def check_planted_negative(spec: FunctionalSpec) -> CheckResult:
    """Routine planted-negative discipline: the spec declares a substrate that MUST fail, and its
    `must_fail_verdict` is a typed NON-member verdict (enforced at construction; re-asserted here
    for the standing record). 'A shape with no possible non-member is not a shape.'"""
    pn = spec.planted_negative
    ok = pn is not None and pn.must_fail_verdict in _NONMEMBER_VERDICTS
    return _tie("planted_negative", ok,
                f"declared non-member {pn.declared_substrate!r} must land {pn.must_fail_verdict}",
                "no planted negative (a shape with no possible non-member is not a shape)")


def verify_functional_spec(spec: FunctionalSpec) -> VerificationReport:
    """The routine functional-spec roster: the reverdict self-tie + the planted-negative
    discipline. Deterministic, sub-second, SKIP-aware (as `verify_routine`). Runs no forward and
    rebuilds no substrate."""
    results = (
        check_test_reverdict(spec),
        check_planted_negative(spec),
    )
    return VerificationReport(tier="routine-functional", results=results)


# ---- serialization plumbing for the functional_spec records (explicit from-obj) -------------
def _domain_from(o: Dict[str, Any]) -> DomainSpec:
    return DomainSpec(structure_required=o["structure_required"], bindings=o["bindings"])


def _typed_plane_from(o: Dict[str, Any]) -> TypedPlane:
    return TypedPlane(statistic=o["statistic"], committed_coordinate=o["committed_coordinate"],
                      c_bar=o["c_bar"], c_lo=o["c_lo"], gap_bar=o["gap_bar"])


def _arm_witness_from(o: Dict[str, Any]) -> ArmWitness:
    return ArmWitness(arm=o["arm"], role=o["role"], c_w=o["c_w"], gap=o["gap"],
                      verdict=o["verdict"], disclosed=dict(o["disclosed"]))


def _membership_proof_from(o: Dict[str, Any]) -> MembershipProof:
    return MembershipProof(filler=o["filler"], population_roster=o["population_roster"],
                           arms=tuple(_arm_witness_from(a) for a in o["arms"]),
                           precondition=o["precondition"], certification=dict(o["certification"]),
                           carrier_pointer=o["carrier_pointer"])


def _null_constructor_from(o: Dict[str, Any]) -> NullConstructor:
    return NullConstructor(recipe=o["recipe"], tail_method=o["tail_method"], matched=o["matched"])


def _alternative_from(o: Dict[str, Any]) -> AlternativeStatement:
    return AlternativeStatement(alternative=o["alternative"], veto_control=o["veto_control"])


def _null_typing_from(o: Dict[str, Any]) -> NullTyping:
    return NullTyping(null_constructor=_null_constructor_from(o["null_constructor"]),
                      alternative_statement=_alternative_from(o["alternative_statement"]))


def _lens_class_from(o: Dict[str, Any]) -> LensClass:
    return LensClass(coefficient_system=o["coefficient_system"], precision=o["precision"],
                     statistic_grade=o["statistic_grade"], unread=o["unread"])


def _transport_from(o: Dict[str, Any]) -> TransportCoordinates:
    return TransportCoordinates(transport_coordinate=o["transport_coordinate"],
                                disguise_coordinates=tuple(o["disguise_coordinates"]),
                                derivation=o["derivation"])


def _lens_and_transport_from(o: Dict[str, Any]) -> LensAndTransport:
    return LensAndTransport(lens_class=_lens_class_from(o["lens_class"]),
                            transport_coordinates=_transport_from(o["transport_coordinates"]))


def _reachable_range_from(o: Dict[str, Any]) -> ReachableRangeRequirement:
    return ReachableRangeRequirement(obligation=o["obligation"],
                                     printed_range=dict(o["printed_range"]))


def _planted_negative_from(o: Dict[str, Any]) -> PlantedNegative:
    return PlantedNegative(declared_substrate=o["declared_substrate"],
                           must_fail_verdict=o["must_fail_verdict"], rationale=o["rationale"])


def _coverage_from(o: Optional[Dict[str, Any]]) -> Optional[CoverageForecast]:
    if o is None:
        return None
    return CoverageForecast(obligation=o["obligation"], held_out_span=o["held_out_span"],
                            disposition=o["disposition"])


def _realization_from(o: Dict[str, Any]) -> RealizationFidelity:
    return RealizationFidelity(disposition=o["disposition"], authority_share=o["authority_share"],
                              territory_map=o["territory_map"], reason=o["reason"],
                              coverage=_coverage_from(o.get("coverage")),
                              freedom=_freedom_from(o.get("freedom")))    # s58 accretion 2 (the coverage precedent: o.get -> legacy JSON without the key still thaws)


def _staging_field_from(o: Dict[str, Any]) -> StagingField:
    return StagingField(kind=o["kind"], disposition=o["disposition"], lens=o["lens"])


def _staging_from(o: Dict[str, Any]) -> StagingRecord:
    return StagingRecord(coordinate=_staging_field_from(o["coordinate"]),
                         symbolic=_staging_field_from(o["symbolic"]))


def _carrier_retention_from(o: Dict[str, Any]) -> CarrierRetention:
    return CarrierRetention(eligibility=o["eligibility"], carrier_handle=o["carrier_handle"],
                            verification=o["verification"], boundary_reason=o["boundary_reason"])


def _functional_spec_from_obj(o: Dict[str, Any]) -> FunctionalSpec:
    """Reconstruct a FunctionalSpec from its strict-JSON object (the round-trip / digest cell)."""
    return FunctionalSpec(
        relation=o["relation"],
        domain=_domain_from(o["domain"]),
        test=_typed_plane_from(o["test"]),
        witnesses=tuple(_membership_proof_from(w) for w in o["witnesses"]),
        null_typing=_null_typing_from(o["null_typing"]),
        lens_and_transport=_lens_and_transport_from(o["lens_and_transport"]),
        reachable_range=_reachable_range_from(o["reachable_range"]),
        planted_negative=_planted_negative_from(o["planted_negative"]),
        realization_fidelity=_realization_from(o["realization_fidelity"]),
        staging=_staging_from(o["staging"]),
        carrier_retention=_carrier_retention_from(o["carrier_retention"]),
    )


# #############################################################################################
# THE REGENERABLE-CONSTRUCTION RECORD (the s56 policy ruling; CONSTRUCTED_STOCK_CENSUS_S56
# "THE POLICY RULING"). RULED (napkin 0j): regenerable-from-a-frozen-script IS a bankable
# construction record -- "a declared construction is a constructed net; persistence is a
# convenience, never an evidence requirement". A library filler whose substrate is
# regenerable-but-not-persisted (e.g. a LIVING-ATLAS rung) cites `(repo, script_path, commit)`
# as its RebuildRecipe, with per-load regeneration + native-read re-verification (the DEEP
# tier). The commit-pin FREEZES the script, so it is REQUIRED; the read-only dependency on the
# cited repo is accepted and disclosed per entry. This rides BESIDE the functional_spec
# extension (append-only; it retrofits nothing -- an existing filler's certification handles
# remain valid, and a regenerable filler cites this record by handle).
# #############################################################################################
class RegenerableConstructionRefusal(FunctionalSpecRefusal):
    """A regenerable-construction record was built without its commit-pin (or with a malformed
    one). Persistence is a convenience, but the FROZEN SCRIPT is the evidence -- the git object
    name that freezes it cannot be absent (the s56 policy ruling; contract gate cell 22)."""


_GIT_OBJECT_RE = re.compile(r"[0-9a-f]{7,40}")   # a git object name (abbreviated 7-hex .. full 40-hex)


@dataclass(frozen=True)
class RegenerableConstruction:
    """The regenerable-from-frozen-script construction record (the s56 policy ruling). Cites
    `(repo, script_path, commit)` -- the RebuildRecipe for a regenerable-but-not-persisted
    filler -- plus the read-only-dependency flag (accepted + disclosed per the ruling) and the
    per-load `regeneration` recipe (native read to residual -> 0, the DEEP tier). `commit` is a
    git object name (7..40 hex) and is REQUIRED: an absent/malformed pin is a typed
    `RegenerableConstructionRefusal` (the pin freezes the script, which IS the evidence). Frozen,
    strict-JSON round-trippable (as `FunctionalSpec`)."""
    repo: str
    script_path: str
    commit: str
    read_only: bool = True
    regeneration: str = "per-load regeneration + native read re-verification (DEEP tier)"

    def __post_init__(self) -> None:
        _require_str(self.repo, "regenerable_construction.repo")
        _require_str(self.script_path, "regenerable_construction.script_path")
        if not isinstance(self.commit, str) or not _GIT_OBJECT_RE.fullmatch(self.commit.strip()):
            raise RegenerableConstructionRefusal(
                "a regenerable-construction record MUST carry its commit-pin (a git object name "
                "that freezes the cited script) -- persistence is a convenience, but the FROZEN "
                "SCRIPT is the evidence, so an absent/malformed pin is refused (the s56 ruling)")
        if not isinstance(self.read_only, bool):
            raise RegenerableConstructionRefusal(
                "regenerable_construction.read_only must be a bool (the disclosed dependency flag)")
        _require_str(self.regeneration, "regenerable_construction.regeneration")

    @property
    def handle(self) -> str:
        """The canonical citation handle a filler carries: `repo/script_path@commit` -- the
        RebuildRecipe pin the DEEP tier regenerates from."""
        return f"{self.repo}/{self.script_path}@{self.commit}"

    def to_json_obj(self) -> Dict[str, Any]:
        return _to_jsonable(self)

    def to_json(self) -> str:
        return json.dumps(self.to_json_obj(), sort_keys=True,
                          separators=(",", ":"), ensure_ascii=False)

    @staticmethod
    def from_json_obj(o: Dict[str, Any]) -> "RegenerableConstruction":
        return RegenerableConstruction(
            repo=o["repo"], script_path=o["script_path"], commit=o["commit"],
            read_only=bool(o.get("read_only", True)),
            regeneration=o.get("regeneration",
                               "per-load regeneration + native read re-verification (DEEP tier)"))

    @staticmethod
    def from_json(text: str) -> "RegenerableConstruction":
        return RegenerableConstruction.from_json_obj(json.loads(text))


# #############################################################################################
# THE COMPOSITION-FAMILY SIDECAR RECORD (the s56 POST-[292]/[293] SIDECAR PREREG INPUTS;
# DRAFT_NOTEQUAL_ARC_S56 -- the two BINDING derivations any composition-family spec carries,
# frame provenance MATH). Landed for the AllDifferent banking pass ([293]); it rides BESIDE the
# FunctionalSpec (append-only, retrofits nothing -- the founding [284] and NotEqual specs remain
# valid citizens; a composition-family spec CITES this record by handle and carries its content
# in its own disclosed fields). The record has TEETH: a sidecar built without the gamma-freedom
# note or without the reachable-intermediate conservation law is a typed refusal (gate cell 24).
# #############################################################################################
class CompositionSidecarRefusal(FunctionalSpecRefusal):
    """A composition-family sidecar was built WITHOUT its gamma-freedom note or WITHOUT its
    reachable-intermediate conservation law. Both are BINDING inputs for any composition-family
    spec (the s56 SIDECAR PREREG INPUTS): the coupling share is a FREE implementation coordinate
    (a gamma=0 trained filler is a LEGITIMATE member -- zero generic-plane share must NOT be read
    as 'not computing the composite', the C128 discipline), and a composite's reachable
    intermediate set is SMALLER than the product of its parts' ranges (for AllDiff s in {0,1,3},
    never 2 -- transitivity). A sidecar missing either is a typed refusal -- the sidecar-protection
    has teeth (contract gate cell 24)."""


@dataclass(frozen=True)
class CompositionSidecar:
    """The composition-family sidecar record (the s56 POST-[292]/[293] SIDECAR PREREG INPUTS;
    DRAFT_NOTEQUAL_ARC_S56; frame provenance MATH). Two BINDING derivations any composition-family
    spec carries in its records, with this typed home enforcing their presence:
      1. `gamma_freedom` -- coupling can legally hide in the argmax. An affine-in-s logit
         classifies the composite PERFECTLY with ZERO generic-plane energy (s itself is
         lines-only; the third-order interaction deferred to the argmax DOWNSTREAM of the logit
         lens), so the logit-field coupling share is a FREE IMPLEMENTATION COORDINATE spanning
         [0, truth-table-level] and a gamma=0 trained filler is a LEGITIMATE member -- zero
         generic share is NEVER 'not computing the composite' (C128). REQUIRED (the teeth): a
         sidecar without it is a CompositionSidecarRefusal.
      2. `reachable_intermediate` -- the conservation law. A composite's reachable intermediate
         set is SMALLER than the product of its parts' ranges; the forbidden intermediate is
         NAMED in `forbidden_intermediate` (for AllDiff: s = #equal-pairs in {0,1,3}; s=2 is
         impossible on three variables by transitivity). REQUIRED (the teeth).
    `coupling_share_range` names the free coordinate's span; `measured_constituents` records the
    split that MEASURES the gamma-freedom (for AllDiff/[293]: the binarized-field generic share
    ~4.4% vs the logit-field generic share ~1.1% -- the coupling partly lives downstream of the
    logit lens). Frozen, strict-JSON round-trippable (as RegenerableConstruction)."""
    family: str
    gamma_freedom: str
    coupling_share_range: str
    reachable_intermediate: str
    forbidden_intermediate: str
    measured_constituents: str

    def __post_init__(self) -> None:
        _require_str(self.family, "composition_sidecar.family")
        if not isinstance(self.gamma_freedom, str) or not self.gamma_freedom.strip():
            raise CompositionSidecarRefusal(
                "a composition-family sidecar MUST carry its gamma-freedom note (the coupling "
                "share is a FREE implementation coordinate; a gamma=0 filler is a LEGITIMATE "
                "member) -- zero generic share is never 'not computing the composite' (C128); a "
                "spec of this family without the gamma=0-legitimate note is REFUSED (the teeth)")
        if not isinstance(self.reachable_intermediate, str) or not self.reachable_intermediate.strip():
            raise CompositionSidecarRefusal(
                "a composition-family sidecar MUST carry its reachable-intermediate conservation "
                "law (the reachable set is SMALLER than the product of the parts' ranges; the "
                "forbidden intermediate is named -- s=2 impossible for AllDiff by transitivity)")
        _require_str(self.coupling_share_range, "composition_sidecar.coupling_share_range")
        _require_str(self.forbidden_intermediate, "composition_sidecar.forbidden_intermediate")
        _require_str(self.measured_constituents, "composition_sidecar.measured_constituents")

    def to_json_obj(self) -> Dict[str, Any]:
        return _to_jsonable(self)

    def to_json(self) -> str:
        return json.dumps(self.to_json_obj(), sort_keys=True,
                          separators=(",", ":"), ensure_ascii=False)

    @staticmethod
    def from_json_obj(o: Dict[str, Any]) -> "CompositionSidecar":
        return CompositionSidecar(
            family=o["family"], gamma_freedom=o["gamma_freedom"],
            coupling_share_range=o["coupling_share_range"],
            reachable_intermediate=o["reachable_intermediate"],
            forbidden_intermediate=o["forbidden_intermediate"],
            measured_constituents=o["measured_constituents"])

    @staticmethod
    def from_json(text: str) -> "CompositionSidecar":
        return CompositionSidecar.from_json_obj(json.loads(text))


# #############################################################################################
# THE DERIVED-JOIN / SPEC-FIRST ENTRY (the s56 LADDER-DOCTRINE capability; DRAFT_NOTEQUAL_ARC_S56
# item 2, "Spec-first / derived-join entries"). The s56 doctrine: the convolution/sumset calculus
# makes spec(f o g) COMPUTABLE from the parts' specs (support arithmetic, exact coefficients,
# planted negatives, state-carrier composition), so the library's named NEXT schema capability is
# the DERIVED-JOIN entry -- a COMPLETE certificate existing BEFORE its filler, the plant as
# instantiation. THE FLOW INVERTS: the library EMITS the rung's answer sheet; the experiment
# CERTIFIES it. Adoption gate (arc rider): ">= 2 rungs live" -- LONG satisfied by the constructed-
# composition ladder ([292] NE / [293] AllDiff / [294] COUNT / [295] BCP step / [296] recurrent
# crossing; S57_SESSION_HANDOFF "its >=2-live-rungs condition long satisfied"). This rides BESIDE
# the FunctionalSpec (append-only; it retrofits nothing -- an existing spec is a valid citizen and
# a derived-join simply WRAPS one with its parent-derivation provenance + a typed filler status).
#
# The predicted_answer_sheet is a DERIVATION (spec(f o g) computed from the parts by exact
# convolution/sumset arithmetic), NOT an outcome guess: a derived sheet is a MATHEMATICAL
# prediction, legitimately pinned before the run (napkin 6's feasibility-derivation discipline),
# never a fabricated result (napkin 0m2 -- which forbids an OUTCOME text drafted before a run, not
# a DERIVED answer sheet the run is meant to certify). The status discipline has TEETH: a FILLED
# join must carry a certified filler witness; a PREDICTED / AWAITING_FILLER join must NOT (the
# certificate precedes the filler -- the inverted flow), each a typed refusal.
# #############################################################################################
class DerivedJoinRefusal(FunctionalSpecRefusal):
    """A derived-join / spec-first entry is malformed: fewer than two DISTINCT parent handles (a
    join is a composition over >= 2 live rungs -- the adoption gate's per-instance witness), or a
    filler-status / witness INCONSISTENCY (a FILLED join with no certified filler witness, or a
    PREDICTED / AWAITING_FILLER join that already carries a filler witness -- the inverted flow's
    teeth: the certificate precedes the filler). A typed status, never a silently-repaired join."""


# The typed filler statuses of a derived-join entry (the inverted flow's stages).
PREDICTED = "PREDICTED"                   # the certificate is emitted; no filler exists yet
AWAITING_FILLER = "AWAITING_FILLER"       # a plant is being built to instantiate the prediction
FILLED = "FILLED"                         # a filler was built and CERTIFIED the emitted sheet
_FILLER_STATUSES = (PREDICTED, AWAITING_FILLER, FILLED)
_UNFILLED_STATUSES = (PREDICTED, AWAITING_FILLER)


@dataclass(frozen=True)
class DerivedJoinSpec:
    """The spec-first / derived-join entry (the s56 ladder-doctrine capability; DRAFT_NOTEQUAL_ARC_S56
    item 2). A COMPLETE certificate existing BEFORE its filler: a FunctionalSpec DERIVED from >= 2
    parent rung specs via the convolution/sumset calculus (spec(f o g) from the parts), the
    PREDICTED answer sheet carried as DATA, and a typed filler status (the inverted flow's stage).
      `relation`             -- the joined relation (the composite the parts assemble)
      `parent_handles`       -- >= 2 DISTINCT live-rung handles the join is derived FROM (both the
                                join's definition AND the >=2-live-rungs adoption-gate witness)
      `derivation`           -- the convolution/sumset calculus deriving spec(f o g) from the parts
      `predicted_answer_sheet` -- the certificate BEFORE the filler (DATA; a DERIVED sheet, napkin 6)
      `spec`                 -- the derived FunctionalSpec (declared-but-unfilled while PREDICTED /
                                AWAITING_FILLER; carries the certified witness once FILLED)
      `filler_status`        -- PREDICTED | AWAITING_FILLER | FILLED
    The status discipline has TEETH (DerivedJoinRefusal): a FILLED join MUST carry a filler
    witness (spec.witnesses non-empty); a PREDICTED / AWAITING_FILLER join MUST NOT (the
    certificate precedes the filler -- the flow inverts, the experiment certifies later). Frozen,
    strict-JSON round-trippable, manifest-digested (as FunctionalSpec)."""
    relation: str
    parent_handles: Tuple[str, ...]
    derivation: str
    predicted_answer_sheet: Dict[str, Any]
    spec: FunctionalSpec
    filler_status: str

    def __post_init__(self) -> None:
        _require_str(self.relation, "derived_join.relation")
        object.__setattr__(self, "parent_handles", tuple(self.parent_handles))
        for h in self.parent_handles:
            _require_str(h, "derived_join.parent_handle")
        if len(set(self.parent_handles)) < 2:
            raise DerivedJoinRefusal(
                "a derived-join entry needs >= 2 DISTINCT parent-rung handles (a join is a "
                "composition over >= 2 live rungs -- the s56 adoption gate's per-instance witness; "
                f"got {len(set(self.parent_handles))})")
        _require_str(self.derivation, "derived_join.derivation")
        if not isinstance(self.predicted_answer_sheet, dict) or not self.predicted_answer_sheet:
            raise SpecConstructionRefusal(
                "derived_join.predicted_answer_sheet must be a non-empty dict (the DERIVED "
                "certificate emitted BEFORE the filler -- the inverted flow's answer sheet)")
        if not isinstance(self.spec, FunctionalSpec):
            raise SpecConstructionRefusal("derived_join.spec must be a FunctionalSpec")
        if self.filler_status not in _FILLER_STATUSES:
            raise SpecConstructionRefusal(
                f"derived_join.filler_status must be one of {_FILLER_STATUSES} "
                f"(got {self.filler_status!r})")
        # the inverted-flow teeth: the certificate precedes the filler
        if self.filler_status == FILLED and not self.spec.witnesses:
            raise DerivedJoinRefusal(
                "a FILLED derived-join MUST carry a certified filler witness (the experiment "
                "certified the emitted sheet) -- a FILLED join with no witness is the inverted "
                "flow claimed but not delivered")
        if self.filler_status in _UNFILLED_STATUSES and self.spec.witnesses:
            raise DerivedJoinRefusal(
                f"a {self.filler_status} derived-join MUST NOT carry a filler witness (the "
                "certificate is emitted BEFORE the filler -- the flow inverts; a witness present "
                "means the join is FILLED, not predicted/awaiting)")

    @property
    def emitted_before_filler(self) -> bool:
        """The standing VIEW filter: a spec-first entry whose certificate precedes its filler."""
        return self.filler_status in _UNFILLED_STATUSES

    def to_json_obj(self) -> Dict[str, Any]:
        return _to_jsonable(self)

    def to_json(self) -> str:
        return json.dumps(self.to_json_obj(), sort_keys=True,
                          separators=(",", ":"), ensure_ascii=False)

    def manifest_digest(self) -> str:
        """The derived-join's content digest (house `protocol.manifest.manifest_digest`)."""
        return manifest_digest(self.to_json_obj())

    @staticmethod
    def from_json_obj(o: Dict[str, Any]) -> "DerivedJoinSpec":
        return DerivedJoinSpec(
            relation=o["relation"], parent_handles=tuple(o["parent_handles"]),
            derivation=o["derivation"], predicted_answer_sheet=dict(o["predicted_answer_sheet"]),
            spec=_functional_spec_from_obj(o["spec"]), filler_status=o["filler_status"])

    @staticmethod
    def from_json(text: str) -> "DerivedJoinSpec":
        return DerivedJoinSpec.from_json_obj(json.loads(text))


# #############################################################################################
# THE s58 ACCRETION 1 -- THE FAULT-SPECIMEN ENTRY TYPE (DRAFT_SCHEMA_ACCRETION_DESIGN_S58 sec 1;
# the a3194e3-named candidate, lead-ruled LD-4/LD-5/LD-6). A first-class certified specimen of
# WRONG behavior whose slots ARE the CONNECTIONS C135 fault-locus matrix ROW
# (locus x {fault, signature, detector, actuator}) + the DIAGONAL competent-baseline tie +
# membership BY PROOF; a declared FaultRelation (napkin 0l) groups >= 2 specimens as fillers of
# one "kind of wrong"; the query "which kind of wrong is this net" is a coordinate read against
# the banked specimens. This RIDES BESIDE FunctionalSpec (append-only; it retrofits NOTHING -- the
# existing FunctionalSpec/PlantedNegative are byte-untouched: the FaultSpecimen->spec bridge is
# ONE-DIRECTIONAL, so no field is added to PlantedNegative, LD-4). A specimen CROSS-REFERENCES the
# FunctionalSpec relation it is a certified non-member of; it REUSES MembershipProof verbatim.
#
# DISCIPLINE (as the drawer above): ASCII only; typed dispositions never bare bools (napkin 20c);
# identity/locus/verdict logic is exact strings (the measured censuses may carry floats as DATA);
# frozen, strict-JSON round-trippable, manifest-digested (as DerivedJoinSpec).
# #############################################################################################
class FaultSpecimenRefusal(FunctionalSpecRefusal):
    """A fault specimen is malformed: no signature census, no `competent_baseline` tie (a fault
    that names no baseline is NOT diagnostic -- the x80 fingerprint is BASELINE_RELATIVE), a
    `detector.announce` outside `_ANNOUNCE_KINDS` (a bare-bool announce), a `signature_coordinate`
    whose `locus` disagrees with the specimen's `locus` (a topology signature filed under a
    semantics locus -- the C135 disjoint-block violation), or a signature EQUAL TO THE DIAGONAL
    (status BASELINE_CLEAN, zero deviation -- competence is not an off-diagonal cell). Membership
    is BY PROOF, never a bare assertion (the reused MembershipProofRefusal genre; design sec 1.2)."""


class FaultRelationRefusal(FunctionalSpecRefusal):
    """A fault relation is malformed: fewer than 2 DISTINCT filler specimens, or a merge/identify
    attempt. A relation licenses locate-DESIGNS, never specimen identities (the ShapeIdentityRefusal
    genre lifted to faults; napkin 0l / design sec 1.2, LD-5)."""


# ---- typed dispositions (napkin 20c: never a bare bool) -------------------------------------
SELF_ANNOUNCES = "SELF_ANNOUNCES"    # the fault flags itself with no baseline
SILENT = "SILENT"                    # detectable but does not self-announce (the more-silent class)
MASKED = "MASKED"                    # actively hidden (zero anomalies AS AN IDENTITY -- [299])
_ANNOUNCE_KINDS = (SELF_ANNOUNCES, SILENT, MASKED)
BASELINE_RELATIVE = "BASELINE_RELATIVE"   # the detector fingerprint needs the diagonal to read
BASELINE_FREE = "BASELINE_FREE"           # the fingerprint reads with no baseline
_BASELINE_KINDS = (BASELINE_RELATIVE, BASELINE_FREE)
# the C135 off-diagonal / diagonal status of the signature at the specimen's locus
CORRUPTED = "CORRUPTED"                    # the locus coordinate deviates from the baseline (OFF-diagonal)
BASELINE_CLEAN = "BASELINE_CLEAN"          # the locus coordinate matches the baseline (the DIAGONAL == competence)
_LOCUS_STATUS = (CORRUPTED, BASELINE_CLEAN)
UNMATCHED = "UNMATCHED"                    # which_kind: a candidate matching NO reference specimen


@dataclass(frozen=True)
class FaultSignature:
    """The C135 column 'signature' -- the measured census (DATA) + the MACHINE-COMPARABLE query
    key. `signature_coordinate` is the coordinate the `which_kind` read matches on; it MUST carry
    a `'locus'` (str, tied to the specimen's locus -- the disjoint-block check) and a `'status'`
    in `_LOCUS_STATUS` (`CORRUPTED` == an off-diagonal cell; `BASELINE_CLEAN` == the diagonal ==
    competence, which a fault specimen REFUSES). Extra keys ride as free DATA (m_T scalar, sign,
    true-violating share, ...). `census` is the transcribed census prose; an empty census is the
    'no signature census' adversary (design sec 1.6 cell 33)."""
    statistic: str                          # what is measured (e.g. "SAT-oracle true-violating share of SOLVED")
    signature_coordinate: Dict[str, Any]    # MUST carry 'locus' + 'status'; the which-kind query key (DATA)
    census: str                             # the transcribed census prose (e.g. "CROWN-EQ 23,806 = 100% of SOLVED")

    def __post_init__(self) -> None:
        if not isinstance(self.statistic, str) or not self.statistic.strip():
            raise FaultSpecimenRefusal("fault_signature.statistic must be a non-empty string")
        if not isinstance(self.census, str) or not self.census.strip():
            raise FaultSpecimenRefusal(
                "fault_signature.census must be a non-empty string -- a specimen with no signature "
                "census is refused (the C135 signature column)")
        if not isinstance(self.signature_coordinate, dict) or not self.signature_coordinate:
            raise FaultSpecimenRefusal(
                "fault_signature.signature_coordinate must be a non-empty dict carrying 'locus' + 'status'")
        loc = self.signature_coordinate.get("locus")
        if not isinstance(loc, str) or not loc.strip():
            raise FaultSpecimenRefusal(
                "fault_signature.signature_coordinate must carry a non-empty 'locus' (the C135 "
                "disjoint-block index the which-kind read matches on)")
        status = self.signature_coordinate.get("status")
        if status not in _LOCUS_STATUS:
            raise FaultSpecimenRefusal(
                f"fault_signature.signature_coordinate['status'] must be one of {_LOCUS_STATUS} "
                f"(got {status!r}) -- typed, never a bare bool")


@dataclass(frozen=True)
class FaultDetector:
    """The C135 column 'detector' -- how the fault is caught + the masking facts (the teeth).
    `announce` is typed (`_ANNOUNCE_KINDS`), NEVER a bare bool -- a bare-bool announce is the
    gate-33 adversary; `baseline_relative` types whether the fingerprint needs the diagonal (the
    x80 working-harder fingerprint is BASELINE_RELATIVE)."""
    detector: str                           # the catching statistic (e.g. "the x80 working-harder fingerprint")
    baseline_relative: str                  # BASELINE_RELATIVE | BASELINE_FREE (needs the diagonal?)
    announce: str                           # SELF_ANNOUNCES | SILENT | MASKED (typed; never a bare bool)
    masking: str                            # the masking census (e.g. "all ten arc-unsat states masked under both faults")

    def __post_init__(self) -> None:
        _require_str(self.detector, "fault_detector.detector")
        _require_str(self.masking, "fault_detector.masking")
        if self.baseline_relative not in _BASELINE_KINDS:
            raise FaultSpecimenRefusal(
                f"fault_detector.baseline_relative must be one of {_BASELINE_KINDS} "
                f"(got {self.baseline_relative!r})")
        if self.announce not in _ANNOUNCE_KINDS:
            raise FaultSpecimenRefusal(
                f"fault_detector.announce must be one of {_ANNOUNCE_KINDS} (got {self.announce!r}) "
                "-- a typed disposition, never a bare bool (napkin 20c)")


@dataclass(frozen=True)
class FaultActuator:
    """The C135 column 'actuator' -- the coordinate-specific injection/repair. `coordinate_specific`
    (a bool, DATA) states each actuator writes ONE locus; `cross_coordinate_note` states that a
    cross-coordinate repair makes a single fault a consistent DOUBLE fault (the [297] disjoint-block
    poison discipline)."""
    recipe: str                             # the fault injection ("a [297]-class NE->EQ fault composed into [298]: [297]o[298]")
    coordinate_specific: bool               # each actuator writes ONE locus (DATA)
    cross_coordinate_note: str              # "a cross-coordinate repair makes a single fault a consistent DOUBLE fault"

    def __post_init__(self) -> None:
        _require_str(self.recipe, "fault_actuator.recipe")
        _require_str(self.cross_coordinate_note, "fault_actuator.cross_coordinate_note")
        if not isinstance(self.coordinate_specific, bool):
            raise FaultSpecimenRefusal(
                "fault_actuator.coordinate_specific must be a bool (each actuator writes ONE locus)")


@dataclass(frozen=True)
class FaultSpecimen:
    """ONE certified specimen of WRONG behavior -- the C135 matrix ROW + the DIAGONAL tie +
    membership BY PROOF (design sec 1). `locus` is the weight-partition block the fault writes (the
    C135 disjoint-block index); `signature`/`detector`/`actuator` are the three matrix columns;
    `competent_baseline` is the certified-competent handle the fault is read AGAINST (THE DIAGONAL;
    a specimen that names no baseline is NOT diagnostic -- the fingerprint is BASELINE_RELATIVE);
    `membership_proof` is a REUSED `MembershipProof` (the signature MEASURED from the faulted net +
    the certification handles); `contested_competence` is the `FunctionalSpec` relation this
    specimen is a certified NON-member of (the ONE-DIRECTIONAL bridge, LD-4). `substrate` optionally
    cites the faulted net identity. A signature whose `locus` disagrees with `self.locus` (the
    disjoint-block violation) or whose `status` is `BASELINE_CLEAN` (the diagonal -- competence is
    not an off-diagonal cell) is a `FaultSpecimenRefusal`. Frozen, strict-JSON round-trippable,
    manifest-digested (as DerivedJoinSpec)."""
    locus: str
    fault_relation: str                     # the fault RELATION applied at the locus ("NE->EQ (crown F1)")
    signature: FaultSignature
    detector: FaultDetector
    actuator: FaultActuator
    competent_baseline: str                 # THE DIAGONAL: the certified-competent handle read AGAINST
    membership_proof: MembershipProof       # membership BY PROOF (witnesses + certification) -- REUSED
    contested_competence: str               # the FunctionalSpec relation this specimen is a certified NON-member of
    substrate: Optional[SubstrateLink] = None   # the faulted net identity (OPTIONAL: a compiled specimen may cite by handle)

    def __post_init__(self) -> None:
        _require_str(self.locus, "fault_specimen.locus")
        _require_str(self.fault_relation, "fault_specimen.fault_relation")
        _require_str(self.contested_competence, "fault_specimen.contested_competence")
        if not isinstance(self.signature, FaultSignature):
            raise FaultSpecimenRefusal("fault_specimen.signature must be a FaultSignature")
        if not isinstance(self.detector, FaultDetector):
            raise FaultSpecimenRefusal("fault_specimen.detector must be a FaultDetector")
        if not isinstance(self.actuator, FaultActuator):
            raise FaultSpecimenRefusal("fault_specimen.actuator must be a FaultActuator")
        if not isinstance(self.competent_baseline, str) or not self.competent_baseline.strip():
            raise FaultSpecimenRefusal(
                "a fault specimen MUST name its competent_baseline (THE DIAGONAL) -- a fault that "
                "names no baseline is NOT diagnostic (the fingerprint is BASELINE_RELATIVE)")
        if not isinstance(self.membership_proof, MembershipProof):
            raise FaultSpecimenRefusal(
                "fault_specimen.membership_proof must be a MembershipProof -- membership is BY PROOF")
        # the C135 disjoint-block tie: the signature's locus MUST equal the specimen's locus
        sig_locus = self.signature.signature_coordinate.get("locus")
        if sig_locus != self.locus:
            raise FaultSpecimenRefusal(
                f"the signature_coordinate locus {sig_locus!r} disagrees with the specimen locus "
                f"{self.locus!r} -- a topology signature filed under a semantics locus is a C135 "
                "disjoint-block violation")
        # the off-diagonal requirement: the signature must be CORRUPTED, never the diagonal
        if self.signature.signature_coordinate.get("status") == BASELINE_CLEAN:
            raise FaultSpecimenRefusal(
                "the signature status is BASELINE_CLEAN (equal to the diagonal, zero deviation) -- "
                "competence is NOT an off-diagonal cell; a fault specimen requires a CORRUPTED "
                "signature (design sec 1.3)")
        if self.substrate is not None and not isinstance(self.substrate, SubstrateLink):
            raise FaultSpecimenRefusal("fault_specimen.substrate must be a SubstrateLink or None")

    def to_json_obj(self) -> Dict[str, Any]:
        return _to_jsonable(self)

    def to_json(self) -> str:
        return json.dumps(self.to_json_obj(), sort_keys=True,
                          separators=(",", ":"), ensure_ascii=False)

    def manifest_digest(self) -> str:
        """The specimen's content digest (house `protocol.manifest.manifest_digest`)."""
        return manifest_digest(self.to_json_obj())

    @staticmethod
    def from_json_obj(o: Dict[str, Any]) -> "FaultSpecimen":
        return _fault_specimen_from_obj(o)

    @staticmethod
    def from_json(text: str) -> "FaultSpecimen":
        return _fault_specimen_from_obj(json.loads(text))


@dataclass(frozen=True)
class FaultRelation:
    """A DECLARED relation grouping >= 2 specimens as fillers of ONE "kind of wrong" (napkin 0l;
    mirrors ShapeRecord). `relation` is the first-class object; `fillers` are >= 2 DISTINCT specimen
    handles (manifest digests / keys); `invariance` is the claimed same-kind-of-wrong invariance. A
    relation licenses locate-DESIGNS, never identities -- `identify()` always refuses (LD-5 / design
    sec 1.2)."""
    relation: str
    fillers: Tuple[str, ...]
    invariance: str

    def __post_init__(self) -> None:
        _require_str(self.relation, "fault_relation.relation")
        _require_str(self.invariance, "fault_relation.invariance")
        norm = tuple(self.fillers)
        object.__setattr__(self, "fillers", norm)
        for h in norm:
            _require_str(h, "fault_relation.filler")
        if len(set(norm)) < 2:
            raise FaultRelationRefusal(
                f"a fault relation needs >= 2 DISTINCT filler specimens (got {len(set(norm))}) -- "
                "standalone specimens are valid citizens, but a RELATION groups >= 2 (LD-5)")

    @staticmethod
    def declare(relation: str, fillers, invariance: str, *, intent: str = "design") -> "FaultRelation":
        """Declare a fault relation. `intent` MUST be 'design' -- an 'identity'/'merge' intent
        refuses (a relation licenses locate-DESIGNS, never specimen identities)."""
        if intent != "design":
            raise FaultRelationRefusal(
                f"a fault relation licenses locate-DESIGNS, never specimen identities (intent={intent!r})")
        return FaultRelation(relation=relation, fillers=tuple(fillers), invariance=invariance)

    def identify(self) -> None:
        """Always refuses: a fault relation declares a RELATION across fillers; it never
        merges/identifies the specimens (the ShapeRecord discipline, LD-5)."""
        raise FaultRelationRefusal(
            "a fault relation declares a same-kind-of-wrong RELATION; it never merges/identifies "
            "the specimens (a relation licenses locate-designs)")

    def to_json_obj(self) -> Dict[str, Any]:
        return _to_jsonable(self)


def which_kind(candidate_signature_coordinate: Dict[str, Any],
               roster: Tuple[FaultSpecimen, ...]) -> Any:
    """The C135 reading (1): "which kind of wrong is this net" as a COORDINATE READ against the
    banked reference specimens (design sec 1.5). Reads a candidate's `(locus, status)` and returns
    the matching `FaultSpecimen`, or the typed `UNMATCHED` string. A candidate equal to the diagonal
    (`status == BASELINE_CLEAN`) never matches (competence is not a fault cell); a candidate whose
    locus is in no reference specimen returns `UNMATCHED` (never a false match). This is the
    pathology atlas as a reference LIBRARY, not a taxonomy."""
    if not isinstance(candidate_signature_coordinate, dict):
        return UNMATCHED
    if candidate_signature_coordinate.get("status") == BASELINE_CLEAN:
        return UNMATCHED
    loc = candidate_signature_coordinate.get("locus")
    for specimen in roster:
        if specimen.locus == loc:
            return specimen
    return UNMATCHED


# ---- serialization plumbing for the fault-specimen records (explicit from-obj) --------------
def _fault_signature_from(o: Dict[str, Any]) -> FaultSignature:
    return FaultSignature(statistic=o["statistic"],
                          signature_coordinate=dict(o["signature_coordinate"]),
                          census=o["census"])


def _fault_detector_from(o: Dict[str, Any]) -> FaultDetector:
    return FaultDetector(detector=o["detector"], baseline_relative=o["baseline_relative"],
                         announce=o["announce"], masking=o["masking"])


def _fault_actuator_from(o: Dict[str, Any]) -> FaultActuator:
    return FaultActuator(recipe=o["recipe"], coordinate_specific=bool(o["coordinate_specific"]),
                         cross_coordinate_note=o["cross_coordinate_note"])


def _fault_specimen_from_obj(o: Dict[str, Any]) -> FaultSpecimen:
    """Reconstruct a FaultSpecimen from its strict-JSON object (the round-trip / digest cell)."""
    sub = o.get("substrate")
    return FaultSpecimen(
        locus=o["locus"], fault_relation=o["fault_relation"],
        signature=_fault_signature_from(o["signature"]),
        detector=_fault_detector_from(o["detector"]),
        actuator=_fault_actuator_from(o["actuator"]),
        competent_baseline=o["competent_baseline"],
        membership_proof=_membership_proof_from(o["membership_proof"]),
        contested_competence=o["contested_competence"],
        substrate=(None if sub is None else _substrate_from(sub)))


# #############################################################################################
# THE s58 ACCRETION 2 -- FreedomProfile (a field on RealizationFidelity;
# DRAFT_SCHEMA_ACCRETION_DESIGN_S58 sec 2; the a3194e3-named candidate, lead-ruled LD-3). The
# certificate-grain complement of CoverageForecast: an OPTIONAL typed sub-field on
# RealizationFidelity that TYPES which coordinates of a realization are FREE (implementation-free),
# GAMMA_ZERO_LEGITIMATE (a measured zero that is NOT absence -- the C128 discipline), or DISGUISE
# (per-draw re-randomized). It CITES CompositionSidecar.gamma_freedom for composition families by
# `sidecar_handle` rather than restating it (no duplication -- point, don't restate). The field is
# OPTIONAL, so every existing entry is absent-typed and remains a valid citizen (the coverage
# precedent); the field-add shifts every spec's manifest_digest by a `"freedom": null` key exactly
# as `coverage` does its `"coverage": null` key (verified consumer-free -- LD-3).
# #############################################################################################
class FreedomProfileRefusal(FunctionalSpecRefusal):
    """A freedom profile is malformed: an empty `coordinates` tuple, a `freedom_kind` outside
    `_FREEDOM_KINDS`, or -- the no-duplication teeth -- a `GAMMA_ZERO_LEGITIMATE` coordinate with NO
    `sidecar_handle` (gamma=0-legitimacy is a composition-family notion OWNED by
    CompositionSidecar.gamma_freedom; a gamma=0 claim with no sidecar citation RESTATES what the
    sidecar owns -- point, don't restate; design sec 2.2)."""


# ---- typed freedom kinds (napkin 20c: never a bare bucket) ----------------------------------
FREE = "FREE"                             # a free implementation coordinate (the CONTROL POLICY; the coupling share)
GAMMA_ZERO_LEGITIMATE = "GAMMA_ZERO_LEGITIMATE"   # a measured ZERO that is legitimate, NOT absence (C128)
DISGUISE = "DISGUISE"                     # per-draw re-randomized (the C128 disguise dimension)
_FREEDOM_KINDS = (FREE, GAMMA_ZERO_LEGITIMATE, DISGUISE)


@dataclass(frozen=True)
class FreedomCoordinate:
    """One typed freedom coordinate (design sec 2.2): the named `coordinate`, its `freedom_kind`
    (in `_FREEDOM_KINDS` -- typed, never a bare bucket), and the `justification` (WHY it is free /
    gamma=0-legitimate / disguise)."""
    coordinate: str
    freedom_kind: str
    justification: str

    def __post_init__(self) -> None:
        _require_str(self.coordinate, "freedom_coordinate.coordinate")
        _require_str(self.justification, "freedom_coordinate.justification")
        if self.freedom_kind not in _FREEDOM_KINDS:
            raise FreedomProfileRefusal(
                f"freedom_coordinate.freedom_kind must be one of {_FREEDOM_KINDS} "
                f"(got {self.freedom_kind!r}) -- a typed disposition, never a bare bucket")


@dataclass(frozen=True)
class FreedomProfile:
    """The certificate-grain freedom profile (design sec 2.2): >= 1 typed `coordinates`, the
    certificate-grain `derivation`, and an OPTIONAL `sidecar_handle` that CITES a CompositionSidecar
    (family + digest) rather than restating it. The no-duplication TEETH: any GAMMA_ZERO_LEGITIMATE
    coordinate MUST carry a `sidecar_handle` (gamma=0-legitimacy is OWNED by the sidecar -- cite,
    don't restate). A primitive aggregate (FREE/DISGUISE only) owes no `sidecar_handle`. Serialized
    generically via `_to_jsonable` (as a RealizationFidelity sub-field), thawed by `_freedom_from`."""
    coordinates: Tuple[FreedomCoordinate, ...]   # >= 1
    derivation: str
    sidecar_handle: Optional[str] = None    # CITES a CompositionSidecar (family + digest); NEVER restates it

    def __post_init__(self) -> None:
        object.__setattr__(self, "coordinates", tuple(self.coordinates))
        if not self.coordinates:
            raise FreedomProfileRefusal(
                "a freedom profile needs >= 1 FreedomCoordinate (an empty coordinates tuple is refused)")
        for c in self.coordinates:
            if not isinstance(c, FreedomCoordinate):
                raise FreedomProfileRefusal("freedom_profile.coordinates must be FreedomCoordinate records")
        _require_str(self.derivation, "freedom_profile.derivation")
        has_gamma_zero = any(c.freedom_kind == GAMMA_ZERO_LEGITIMATE for c in self.coordinates)
        if has_gamma_zero and (not isinstance(self.sidecar_handle, str) or not self.sidecar_handle.strip()):
            raise FreedomProfileRefusal(
                "a GAMMA_ZERO_LEGITIMATE coordinate MUST carry a sidecar_handle -- gamma=0-legitimacy "
                "is a composition-family notion OWNED by CompositionSidecar.gamma_freedom; a gamma=0 "
                "claim with no sidecar citation RESTATES what the sidecar owns (point, don't restate)")
        if self.sidecar_handle is not None and not isinstance(self.sidecar_handle, str):
            raise FreedomProfileRefusal("freedom_profile.sidecar_handle must be a string or None")

    def to_json_obj(self) -> Dict[str, Any]:
        return _to_jsonable(self)


def _freedom_coordinate_from(o: Dict[str, Any]) -> FreedomCoordinate:
    return FreedomCoordinate(coordinate=o["coordinate"], freedom_kind=o["freedom_kind"],
                             justification=o["justification"])


def _freedom_from(o: Optional[Dict[str, Any]]) -> Optional[FreedomProfile]:
    """Thaw an OPTIONAL FreedomProfile (the coverage precedent: `_realization_from` calls this on
    `o.get("freedom")`, so legacy JSON without the key thaws to None -- absent-typed)."""
    if o is None:
        return None
    return FreedomProfile(
        coordinates=tuple(_freedom_coordinate_from(c) for c in o["coordinates"]),
        derivation=o["derivation"], sidecar_handle=o.get("sidecar_handle"))
