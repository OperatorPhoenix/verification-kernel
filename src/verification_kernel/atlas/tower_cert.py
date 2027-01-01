"""atlas/tower_cert.py — the four-cell stabilization certificate on declared finite towers

(the s51 review-by-instantiation of the Codex freeform note
CRYSTALLIZATION_TOWER_STABILIZATION_AND_PRESENTATION.md in ATLAS-SCRATCHPAD/
mechanism-crystallization/; review of record CODEX_CORPUS_REVIEW_S51.md, note 14 verdict
SOUND/zero-errors at 01:47 bytes; frozen build contract
atlas_tools/docs/TOWER_CERT_INSTANTIATION_S51.md. Wave 2 of the Codex-corpus translation.
Companion to atlas/crystallize.py and atlas/basis.py: crystallize.py computes a state
quotient FROM a declared system; basis.py answers which kernel subfamily recovers that
quotient; tower_cert.py CERTIFIES a handed tower of already-compiled realized packets —
does it stabilize FINITE at a stage, is it PROVED_INFINITE, or is that UNRESOLVED. This
drawer is its own object; it does NOT import crystallize.)

The laws implemented (each cites its reviewed source):

  the four-cell defect record (TOWER (0.4)/(3.7)): stabilization at stage N is full-packet
    equivalence in FOUR INDEPENDENT cells — realized-state/support (Def^Y), marked
    local-algebra (Def^A), pointed seed/future-module (Def^F), typed path/identity/
    maximal-trace (Def^W). Independence is inherited from the STATE_DEPENDENT §6.2–6.5
    quartet (all four verified by the review lane): no three cells imply the fourth. Every
    cell is computed INDEPENDENTLY and carries its OWN witness (a split pair, a missing
    algebra element, a module-rank jump, a path label); DefectRecord never collapses them
    to a combined boolean.
  the verdict trichotomy (TOWER §0/(0.3), §4): FINITE (a stage-N full-packet equivalence,
    all four defects zero, certificate = the stage + the four zero-witnesses); PROVED_INFINITE
    (a cofinal sequence of named nonzero completed defects OR a limit-only tail object);
    UNRESOLVED (neither certificate supplied). UNRESOLVED is strictly EPISTEMIC — relative to
    the supplied evidence, never a third semantic kind — and NO default promotes it.
  the plateau law (TOWER §8.1/§4.3): equal quotient size, dimension, rank, or any scalar
    invariant across ANY finite window proves NOTHING. plateau_audit REPORTS the flat windows
    of every scalar invariant BESIDE the four-cell truth; a flat window with a nonzero later
    defect is the demonstrated hazard, never hidden. A stationarity-based FINITE verdict is
    refused (finite-stage stationarity is not the completion certificate — §4.1).
  the inverse-limit ghost discipline (TOWER §8.4/(5.5)/2.1): surjective bonding maps do not
    make the inverse limit realized; the realized-state cell is the IMAGE of the plant in the
    limit (realized_points), never the formal inverse limit. A compatible-but-unrealized thread
    (a ghost) is excluded, never adjoined by formal compatibility.
  the pinned component dictionary (review §4.2 X2, discharged here): the packet components map
    explicitly — state ↔ the realized quotient Y_n; algebra ↔ the marked local algebra;
    future ↔ the pointed seed/future-module; paths ↔ typed path/identity/trace data — and the
    mapping is the PUBLIC constant PACKET_DICTIONARY that consumers cite. require_packet_components
    refuses a renamed-component impostor (TOWER's ε∈{B,R} fine fork refines by formula
    regularity, CELLULAR's σ∈{B,M} by exact mechanism — different refinements; never conflate).

NONCLAIMS (contract §4): finite explicit packet stages only — this drawer CERTIFIES towers it
is handed; it does not build towers from models (upstream drawers do). No transfinite/
ordinal-indexed claim (finite stage lists only; the note's transfinite caveat carried). No
natural-substrate or population claim; no register/FM/CANON move. The coherent-morphism mixed
squares (TOWER §1.2) are HYPOTHESES of the tower datum, supplied by the caller — this drawer
compares the four cells it is handed, exact arithmetic only (ints, frozensets, and hashable
marks — no floats anywhere).

REFUSALS (the s65 T3 hardening; atlas/refusal.py owns the taxonomy). Malformed input is declined at
the META-LEVEL rung — StageShapeRefusal (the empty tower included, guarded since s51) and
PacketDictionaryRefusal — each with a registered machine-readable code. The one certified identity
this MODULE asserts about itself, the PACKET_DICTIONARY pin, is the INTEGRITY rung and raises
TowerCertIntegrityError from `_require_dictionary_pinned` on the import path; pre-T3 it rode a
module-level `assert` that `python -O` deleted outright.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, FrozenSet, Iterable, List, Optional, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, require

# ---- the verdict trichotomy + the missing-certificate roster (typed constants) -------------

FINITE = "FINITE"
PROVED_INFINITE = "PROVED_INFINITE"
UNRESOLVED = "UNRESOLVED"
VERDICTS = (FINITE, PROVED_INFINITE, UNRESOLVED)

FINITE_CERT = "finite_completion_certificate"     # a stage-N stabilization + tail-generator closure
INFINITE_CERT = "infinite_escape_certificate"     # a cofinal defect sequence OR a limit-only tail

# ---- the pinned component dictionary (review §4.2 X2; discharged as a PUBLIC constant) ------

PACKET_DICTIONARY: Dict[str, str] = {
    "state":   ("the realized quotient Y_n = X/E_n — the plant's realized IMAGE in the limit, "
                "never the formal inverse limit (TOWER (0.4) Def^Y; §8.4/2.1 ghost discipline)"),
    "algebra": ("the marked local algebra: semantic strata, idempotents, selected sheets, "
                "denominators, operation labels (TOWER Def^A; STATE_DEPENDENT §1.1 𝔐/𝔯)"),
    "future":  ("the pointed seed/future-module O ⊆ V ⊆ F, provenance-aware — equal rank does "
                "not identify seeds (TOWER Def^F; STATE_DEPENDENT §4.3)"),
    "paths":   ("typed path/identity/maximal-trace data: labels, recovery bars, tail "
                "dispositions (TOWER Def^W; STATE_DEPENDENT §4.4)"),
}
PACKET_COMPONENTS: Tuple[str, ...] = ("state", "algebra", "future", "paths")

# ---- witness kinds (each cell's OWN witness type; never a combined boolean) -----------------

WITNESS_SPLIT_PAIR = "split_pair"          # Def^Y: two carrier points together in one stage, split in the other
WITNESS_SUPPORT_POINT = "support_point"    # Def^Y: a realized-support point present in one carrier only
WITNESS_ALGEBRA_ELEMENT = "algebra_element"  # Def^A: a marked algebra element (denominator/sheet/idempotent)
WITNESS_MODULE_RANK_JUMP = "module_rank_jump"    # Def^F: a seed the ranks disagree on (a rank jump)
WITNESS_MODULE_SEED = "module_seed_mismatch"     # Def^F: an equal-rank seed mismatch (§4.3: rank ≠ seed)
WITNESS_PATH_LABEL = "path_label"          # Def^W: a typed path/identity/trace label


class StageShapeRefusal(AtlasRefusal):
    """A tower is malformed (empty; a non-PacketStage element; a state partition whose blocks
    overlap, miss, or repeat; an out-of-range stabilization stage), or a supplied certificate is
    CONTRADICTED by the observed defects. The certificate reads recompute nothing from a
    malformed tower or a false certificate (napkin 20c degenerate-input discipline)."""
    code = "TOWER_CERT_STAGE_SHAPE"


class PacketDictionaryRefusal(AtlasRefusal):
    """A packet-component mapping does not match the pinned PACKET_DICTIONARY (review §4.2 X2:
    a house join MUST pin the dictionary; a renamed component is a DIFFERENT packet — TOWER's
    ε∈{B,R} fork and CELLULAR's σ∈{B,M} fork are different refinements and must never be
    conflated)."""
    code = "TOWER_CERT_PACKET_DICTIONARY"


class TowerCertIntegrityError(AtlasIntegrityError):
    """A certified identity of THIS module failed at runtime (§7.75). The one such identity is the
    pinned PACKET_DICTIONARY's own completeness and ordering over PACKET_COMPONENTS — the dictionary
    every consumer cites (review §4.2 X2). Pre-T3 it rode a MODULE-LEVEL `assert`, which `python -O`
    deletes: the pin that makes a renamed component detectable was itself erased by a flag."""
    code = "TOWER_CERT_INTEGRITY"


def _require_dictionary_pinned(dictionary: Dict[str, str], components: Tuple[str, ...]) -> None:
    """The dictionary pin, as an EXPLICIT raise on the import path (§4 ruling 5). Takes its inputs
    as arguments so a gate can plant a poisoned dictionary and read the typed halt, rather than
    trusting a statement no cell can turn red."""
    require(tuple(dictionary) == components, TowerCertIntegrityError,
            "PACKET_DICTIONARY is complete and ordered over the four cells (review §4.2 X2)",
            f"dictionary keys {tuple(dictionary)!r} != components {components!r}",
            dictionary_keys=tuple(dictionary), components=components)


_require_dictionary_pinned(PACKET_DICTIONARY, PACKET_COMPONENTS)


# ---- the four-cell defect record (each cell independent, each with its own witness) --------

@dataclass(frozen=True)
class CellDefect:
    cell: str                     # one of PACKET_COMPONENTS
    zero: bool                    # Def^cell == 0
    witness: Any                  # None when zero; else the named witness (never a bare bool)
    witness_kind: Optional[str]   # one of the WITNESS_* kinds, or None when zero


@dataclass(frozen=True)
class DefectRecord:
    """The four INDEPENDENT cells of one packet comparison (TOWER (0.4)). Exposes each cell's
    own witness; there is deliberately NO combined-boolean field — a consumer that wants the
    verdict computes it from the four cells (`nonzero_cells`), which is the whole discipline:
    no three cells imply the fourth (STATE_DEPENDENT §6.2–6.5)."""
    state: CellDefect
    algebra: CellDefect
    future: CellDefect
    paths: CellDefect
    fine: str = ""
    coarse: str = ""

    def cell(self, name: str) -> CellDefect:
        """Look a cell up BY its pinned PACKET_DICTIONARY component name."""
        if name not in PACKET_COMPONENTS:
            raise PacketDictionaryRefusal(
                f"{name!r} is not a packet component {PACKET_COMPONENTS} (review §4.2 X2)")
        return getattr(self, name)

    def nonzero_cells(self) -> Tuple[str, ...]:
        return tuple(n for n in PACKET_COMPONENTS if not getattr(self, n).zero)

    def witnesses(self) -> Dict[str, Any]:
        return {n: getattr(self, n).witness for n in PACKET_COMPONENTS}


@dataclass(frozen=True)
class PlateauAudit:
    """Every scalar invariant's flat windows REPORTED beside the four-cell truth (TOWER §8.1).
    `hazards` names the flat windows that a genuine four-cell defect later contradicts — the
    demonstrated plateau hazard, never hidden."""
    invariant_series: Dict[str, Tuple[int, ...]]                  # invariant -> per-stage values
    flat_windows: Dict[str, Tuple[Tuple[int, int], ...]]         # invariant -> (start,end) constant runs
    defects: Tuple[DefectRecord, ...]                            # consecutive four-cell truth beside them
    hazards: Tuple[Tuple[str, int, int, int, str], ...]          # (invariant,start,end,defect_index,cell)


@dataclass(frozen=True)
class Evidence:
    """The proof context Π (TOWER §4.4): the certificates a consumer supplies. The drawer
    verifies the OBSERVABLE part against the handed stages; the persistence/escape attestations
    are the caller's declared Π. No field defaults to a semantic claim."""
    stabilizes_at: Optional[int] = None       # a claimed stabilization stage N
    tail_generator_closed: bool = False       # §4.5/§6-preamble: a finite roster closes all four cells,
    #                                           no limit-only escape, upward-persistent (the certificate
    #                                           that upgrades observed stationarity to FINITE)
    generator_roster: Tuple[Any, ...] = ()    # the named finite roster H (recorded, optional)
    cofinal_defect: Optional[str] = None      # a PACKET component claimed cofinally nonzero (§4.3 cert 1)
    tail_witness: Optional[Any] = None        # a limit-only tail object outside every finite stage (§4.3 cert 3)


@dataclass(frozen=True)
class TowerVerdict:
    verdict: str                                       # one of VERDICTS
    stage: Optional[int]                               # the stabilization stage N (FINITE only)
    zero_witnesses: Optional[Dict[str, CellDefect]]    # the four zero-witnesses (FINITE only)
    cofinal_cell: Optional[str]                        # the cofinally-nonzero cell (PROVED_INFINITE)
    tail_witness: Optional[Any]                        # the limit-only tail object (PROVED_INFINITE)
    missing: Tuple[str, ...]                           # the missing-certificate roster (UNRESOLVED)
    defects: Tuple[DefectRecord, ...]                  # the consecutive four-cell truth for the tower
    generator_roster: Tuple[Any, ...] = ()             # H, echoed for a FINITE certificate

    @property
    def epistemic(self) -> bool:
        """UNRESOLVED is a statement about the supplied evidence, not the packet's ontology."""
        return self.verdict == UNRESOLVED


@dataclass(frozen=True)
class PacketStage:
    """One already-compiled realized packet P_n, as its four INDEPENDENT cells (finite, explicit,
    exact). `state` is the realized quotient Y_n given as a block partition; `algebra`, `future`,
    and `paths` are hashable-mark frozensets (the pointed seed O ⊆ V ⊆ F may be encoded as tagged
    future labels). Construction validates the partition; a malformed cell is a typed refusal."""
    state: FrozenSet[FrozenSet]
    algebra: FrozenSet[Any]
    future: FrozenSet[Any]
    paths: FrozenSet[Any]
    name: str = ""

    def __post_init__(self) -> None:
        object.__setattr__(self, "state", _normalize_partition(self.state))
        object.__setattr__(self, "algebra", frozenset(self.algebra))
        object.__setattr__(self, "future", frozenset(self.future))
        object.__setattr__(self, "paths", frozenset(self.paths))


# ---- partition plumbing (exact; a realized state is an equivalence given as a block partition) ---

def _canon(x: Any) -> str:
    """A total, deterministic sort key over heterogeneous hashable witnesses."""
    return str(x)


def _normalize_partition(blocks: Iterable) -> FrozenSet[FrozenSet]:
    """Validate that `blocks` is a genuine partition (non-empty, disjoint blocks) and return it
    as a frozenset of frozensets. A malformed state is a typed refusal, never silently repaired."""
    seen: set = set()
    norm: List[frozenset] = []
    for raw in blocks:
        block = frozenset(raw)
        if not block:
            raise StageShapeRefusal("empty block in a realized-state partition")
        for x in block:
            if x in seen:
                raise StageShapeRefusal(
                    f"element {x!r} lies in two state blocks — not a partition")
            seen.add(x)
        norm.append(block)
    return frozenset(norm)


def _blockid(partition: FrozenSet[FrozenSet]) -> Dict[Any, int]:
    """elem -> a canonical block id (blocks ordered by their canonical-min element)."""
    ordered = sorted(partition, key=lambda b: min(_canon(x) for x in b))
    return {x: i for i, block in enumerate(ordered) for x in block}


def _carrier(partition: FrozenSet[FrozenSet]) -> FrozenSet:
    out: set = set()
    for block in partition:
        out |= block
    return frozenset(out)


# ---- the four cell defects (each independent, each carrying its own named witness) ----------

def _state_cell(fine: FrozenSet[FrozenSet], coarse: FrozenSet[FrozenSet]) -> CellDefect:
    """Def^Y (TOWER (3.1)/(3.2)): the realized-state/support cell. A support mismatch (unequal
    carriers) is the sharpest witness; otherwise a split pair (together in one stage, split in
    the other) witnesses a partition difference. Zero iff the realized quotients coincide."""
    fine_elems, coarse_elems = _carrier(fine), _carrier(coarse)
    if fine_elems != coarse_elems:
        extra = fine_elems ^ coarse_elems
        pt = sorted(extra, key=_canon)[0]
        return CellDefect("state", False, ("support", pt), WITNESS_SUPPORT_POINT)
    fmap, cmap = _blockid(fine), _blockid(coarse)
    elems = sorted(fine_elems, key=_canon)
    for i in range(len(elems)):
        for j in range(i + 1, len(elems)):
            x, y = elems[i], elems[j]
            if (fmap[x] == fmap[y]) != (cmap[x] == cmap[y]):
                return CellDefect("state", False, ("split_pair", (x, y)), WITNESS_SPLIT_PAIR)
    return CellDefect("state", True, None, None)


def _mark_cell(cell: str, fine: FrozenSet, coarse: FrozenSet, kind: str) -> CellDefect:
    """A marked-set cell (Def^A / Def^W): zero iff the mark sets coincide; else the canonical
    least element of the symmetric difference is the missing/extra mark witness."""
    diff = fine ^ coarse
    if not diff:
        return CellDefect(cell, True, None, None)
    return CellDefect(cell, False, sorted(diff, key=_canon)[0], kind)


def _future_cell(fine: FrozenSet, coarse: FrozenSet) -> CellDefect:
    """Def^F (TOWER (3.4); STATE_DEPENDENT §4.3): the pointed seed/future-module cell. Zero iff
    the seed bases coincide. A rank disagreement witnesses a module-rank jump; an EQUAL-rank
    basis mismatch witnesses a seed mismatch (equal vector-space rank does not identify
    distinguished seeds — the §4.3 subtlety)."""
    diff = fine ^ coarse
    if not diff:
        return CellDefect("future", True, None, None)
    kind = WITNESS_MODULE_RANK_JUMP if len(fine) != len(coarse) else WITNESS_MODULE_SEED
    return CellDefect("future", False, sorted(diff, key=_canon)[0], kind)


def stage_defects(stage_fine: PacketStage, stage_coarse: PacketStage) -> DefectRecord:
    """The four INDEPENDENT cells of the comparison ρ: P_fine → P_coarse (TOWER (0.4)/(3.7)).
    Each cell is computed on its OWN component and carries its OWN witness; the record never
    reports a combined boolean. The comparison catches a kernel-carried defect that per-stage
    scalar health misses (NW-C4)."""
    if not isinstance(stage_fine, PacketStage) or not isinstance(stage_coarse, PacketStage):
        raise StageShapeRefusal("stage_defects requires two PacketStage inputs",
                                fine_type=type(stage_fine).__name__,
                                coarse_type=type(stage_coarse).__name__)
    return DefectRecord(
        state=_state_cell(stage_fine.state, stage_coarse.state),
        algebra=_mark_cell("algebra", stage_fine.algebra, stage_coarse.algebra, WITNESS_ALGEBRA_ELEMENT),
        future=_future_cell(stage_fine.future, stage_coarse.future),
        paths=_mark_cell("paths", stage_fine.paths, stage_coarse.paths, WITNESS_PATH_LABEL),
        fine=stage_fine.name, coarse=stage_coarse.name)


def _all_zero(record: DefectRecord) -> bool:
    return not record.nonzero_cells()


# ---- the realized-point discipline (TOWER §8.4/(5.5)/2.1: the ghost is excluded) -----------

def realized_points(points: Iterable, is_realized) -> FrozenSet:
    """The realized state is the IMAGE of the plant in the limit, not the formal inverse limit
    (TOWER (2.1)/(5.4)): keep only points a plant state realizes. A compatible-but-unrealized
    inverse-limit thread — a ghost (TOWER §8.4: e,e,e,… with no plant e^ω) — is EXCLUDED, never
    adjoined by formal compatibility. A formal-limit constructor that adjoined it would be wrong.

    NAME PROVENANCE (the s65 T3 homonym resolution): this function was `realized_image`, a name it
    SHARED with `atlas/realized_image.py`'s drawer entry point — two unrelated objects, one name.
    They are not the same kind of thing: THIS is a POINT-SET FILTER over candidate limit threads
    returning a frozenset; that one computes a variety-vs-realized-state comparison and returns a
    `RealizedImage` record. Renamed on the register principle (§7.71/§7.74). No alias is kept —
    the only consumer was this drawer's own gate, migrated in the same commit."""
    return frozenset(p for p in points if is_realized(p))


def require_packet_components(components: Iterable[str]) -> None:
    """Refuse a packet-component mapping that does not match the pinned PACKET_DICTIONARY
    (review §4.2 X2). A renamed component is a different packet — pin the dictionary, never
    conflate the forks."""
    got = set(components)
    if got != set(PACKET_COMPONENTS):
        raise PacketDictionaryRefusal(
            f"packet components {sorted(got)!r} do not match the pinned PACKET_DICTIONARY "
            f"{list(PACKET_COMPONENTS)!r} — a renamed component is a different packet "
            "(review §4.2 X2; never conflate TOWER's B/R fork with CELLULAR's B/M fork)",
            got=tuple(sorted(got)), expected=PACKET_COMPONENTS,
            missing=tuple(sorted(set(PACKET_COMPONENTS) - got)),
            unexpected=tuple(sorted(got - set(PACKET_COMPONENTS))))


# ---- scalar invariants + the plateau audit (TOWER §8.1: flat windows are not stabilization) --

_SCALAR_INVARIANTS = ("state_size", "algebra_dim", "future_rank", "path_count")


def _scalars(stage: PacketStage) -> Dict[str, int]:
    return {"state_size": len(stage.state), "algebra_dim": len(stage.algebra),
            "future_rank": len(stage.future), "path_count": len(stage.paths)}


def _flat_windows(seq: Tuple[int, ...]) -> Tuple[Tuple[int, int], ...]:
    """Maximal constant runs of length >= 2, as inclusive (start, end) index pairs."""
    out: List[Tuple[int, int]] = []
    i, n = 0, len(seq)
    while i < n:
        j = i
        while j + 1 < n and seq[j + 1] == seq[i]:
            j += 1
        if j > i:
            out.append((i, j))
        i = j + 1
    return tuple(out)


def _hazards(flat_windows: Dict[str, Tuple[Tuple[int, int], ...]],
             defects: Tuple[DefectRecord, ...]) -> Tuple[Tuple[str, int, int, int, str], ...]:
    """A flat window is a demonstrated hazard when a genuine four-cell defect occurs at or after
    its start (TOWER §8.1: the invariant is flat while the packet is not actually stable)."""
    out: List[Tuple[str, int, int, int, str]] = []
    for inv, windows in flat_windows.items():
        for start, end in windows:
            for k in range(start, len(defects)):
                nz = defects[k].nonzero_cells()
                if nz:
                    out.append((inv, start, end, k, nz[0]))
                    break
    return tuple(out)


def plateau_audit(stages: Iterable[PacketStage]) -> PlateauAudit:
    """Every scalar invariant's flat windows reported BESIDE the four-cell truth (TOWER §8.1).
    A flat window followed by a nonzero four-cell defect is surfaced in `hazards` — the drawer
    never lets a scalar plateau stand in for stabilization."""
    stages = _validate_stages(stages)
    series = {inv: tuple(_scalars(s)[inv] for s in stages) for inv in _SCALAR_INVARIANTS}
    windows = {inv: _flat_windows(series[inv]) for inv in _SCALAR_INVARIANTS}
    defects = tuple(stage_defects(stages[i + 1], stages[i]) for i in range(len(stages) - 1))
    return PlateauAudit(invariant_series=series, flat_windows=windows,
                        defects=defects, hazards=_hazards(windows, defects))


# ---- the verdict (FINITE / PROVED_INFINITE / UNRESOLVED, on supplied evidence) --------------

def _validate_stages(stages: Iterable[PacketStage]) -> List[PacketStage]:
    stages = list(stages)
    if not stages:
        raise StageShapeRefusal(
            "an empty tower has no packet to certify (napkin 20c degenerate-input discipline)",
            stages=0)
    for s in stages:
        if not isinstance(s, PacketStage):
            raise StageShapeRefusal(f"tower element {s!r} is not a PacketStage",
                                    element_type=type(s).__name__)
    return stages


def tower_cert(stages: Iterable[PacketStage], *, evidence: Optional[Evidence] = None) -> TowerVerdict:
    """Certify a handed finite tower (TOWER (0.3)/§4). Returns the typed trichotomy:

      FINITE          — a stabilization stage N with all four defects zero for every supplied
                        j >= N, backed by the §4.5 finite-tail-generator certificate (observed
                        stationarity ALONE is refused — §4.1);
      PROVED_INFINITE — a cofinal sequence of a named nonzero completed defect, verified on every
                        supplied comparison, OR a supplied limit-only tail object (§4.3);
      UNRESOLVED      — neither certificate supplied; carries the missing-certificate roster.
                        Strictly EPISTEMIC (relative to Π), never a third semantic kind; no
                        default promotes it (§4.4).

    A supplied certificate that the observed defects CONTRADICT is a typed refusal, never a
    silent verdict."""
    stages = _validate_stages(stages)
    evidence = evidence or Evidence()
    defects = tuple(stage_defects(stages[i + 1], stages[i]) for i in range(len(stages) - 1))

    finite_claim = evidence.stabilizes_at is not None and evidence.tail_generator_closed
    infinite_claim = evidence.cofinal_defect is not None or evidence.tail_witness is not None
    if finite_claim and infinite_claim:
        raise StageShapeRefusal(
            "contradictory certificates: a finite tail-generator and an infinite-escape "
            "witness cannot both be supplied for one tower")

    # ---- FINITE: stage N + tail-generator closure, verified against the observed defects -----
    if finite_claim:
        n = evidence.stabilizes_at
        if not (0 <= n < len(stages)):
            raise StageShapeRefusal(
                f"stabilizes_at={n} is out of range for a {len(stages)}-stage tower")
        for j in range(n + 1, len(stages)):
            record = stage_defects(stages[j], stages[n])
            if record.nonzero_cells():
                raise StageShapeRefusal(
                    f"tail-generator certificate contradicted: Def[{j}/{n}] is nonzero in "
                    f"{record.nonzero_cells()} — a plateau or observed split is not a completion "
                    "certificate (TOWER §4.1)")
        # the four zero-witnesses (the certificate is the stage + these four zeros); when the
        # tower is one constant stage there is no later comparison, so the self-comparison serves
        upper = n + 1 if n + 1 < len(stages) else n
        zero = stage_defects(stages[upper], stages[n])
        zero_witnesses = {c: zero.cell(c) for c in PACKET_COMPONENTS}
        return TowerVerdict(
            verdict=FINITE, stage=n, zero_witnesses=zero_witnesses, cofinal_cell=None,
            tail_witness=None, missing=(), defects=defects,
            generator_roster=tuple(evidence.generator_roster))

    # ---- PROVED_INFINITE: a cofinal named-defect sequence verified on every comparison -------
    if evidence.cofinal_defect is not None:
        cell = evidence.cofinal_defect
        if cell not in PACKET_COMPONENTS:
            raise PacketDictionaryRefusal(
                f"cofinal_defect {cell!r} is not a packet component {PACKET_COMPONENTS}",
                cofinal_defect=cell, expected=PACKET_COMPONENTS)
        if len(defects) == 0:
            raise StageShapeRefusal(
                "a cofinal-defect certificate needs at least one comparison to verify")
        for i, record in enumerate(defects):
            if record.cell(cell).zero:
                raise StageShapeRefusal(
                    f"cofinal_defect {cell!r} claimed but Def[{i + 1}/{i}].{cell} is zero — "
                    "the cofinal nonzero-defect sequence breaks (TOWER §4.3 cert 1)")
        return TowerVerdict(
            verdict=PROVED_INFINITE, stage=None, zero_witnesses=None, cofinal_cell=cell,
            tail_witness=None, missing=(), defects=defects)

    # ---- PROVED_INFINITE: a supplied limit-only tail object outside every finite stage -------
    if evidence.tail_witness is not None:
        return TowerVerdict(
            verdict=PROVED_INFINITE, stage=None, zero_witnesses=None, cofinal_cell=None,
            tail_witness=evidence.tail_witness, missing=(), defects=defects)

    # ---- UNRESOLVED: neither certificate; epistemic, no default promotes ---------------------
    return TowerVerdict(
        verdict=UNRESOLVED, stage=None, zero_witnesses=None, cofinal_cell=None,
        tail_witness=None, missing=(FINITE_CERT, INFINITE_CERT), defects=defects)
