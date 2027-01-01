"""atlas/refusal.py — the shared refusal taxonomy for the atlas drawers (the s65 T3 hardening)

(the conformance lane's T3 item, chartered at DRAFT_CONFORMANCE_SCOPING_S64.md §5 and §4 ruling 5;
design inputs TRANSITION_INVENTORY_S59.md §7.72 THE DISPOSITION-LEVEL LADDER, §7.74 THE TYPED-FIELD
PRINCIPLE, §7.75 THE INTEGRITY RUNG. The absorption seed is `_check_affine_seam.py`'s local
`AffineSeamRefusal` — a ValueError base carrying a machine-readable `code`, every refusal an EXPLICIT
raise so the vocabulary survives `python -O`.)

WHAT THIS MODULE IS. One home for the two disposition levels that a drawer can emit through the
EXCEPTION channel, kept BY TYPE distinct so no consumer can witness one by the other:

  META-LEVEL refusal  (§7.72) — the computation declines MALFORMED INPUT. The caller handed the
    drawer something that is not a complete validated finite presentation; nothing was computed and
    nothing is claimed. Base `AtlasRefusal`, a ValueError (a caller may reasonably catch it).

  INTEGRITY halt      (§7.75) — the module's OWN CERTIFIED IDENTITY failed at runtime. The input was
    well-formed, the computation ran, and a theorem invariant the drawer asserts about its own output
    did not hold (κ injectivity, the P = im κ ⊔ Ω split, the fiber identity, the descent chain, the
    two-route `agree`). This is not a disposition of the input — it is the instrument reading wrong,
    the fan-identity pattern at the drawer grain. Base `AtlasIntegrityError`, a RuntimeError
    DELIBERATELY OUTSIDE the ValueError tree: a caller's malformed-input handler must not swallow it.

The third and fourth ladder rungs live elsewhere by construction: SEMANTIC dispositions are VALUES in
the drawers' own codomains (`BIJECTIVE`, `FINITE`, `STRICT`, `AmalgamationObstruction`) and EPISTEMIC
verdicts likewise (`UNRESOLVED`); neither is ever an exception. A mathematical no-go and an executable
typed refusal are two columns and no row may witness one by the other (§4 ruling 3).

THE REGISTER (napkin 0h; §7.71's fourth grain per §7.74). Every load-bearing refusal carries a
REGISTERED code, and this module is the ONE authority for that vocabulary. Registration is automatic:
`__init_subclass__` files any subclass that declares its OWN `code` into `_REGISTRY`, so a vocabulary
cannot be added and forgotten. A code claimed twice by two different classes is exactly the disease the
register cures — it raises `RefusalCodeCollision` at import. Consumers (gates included) IMPORT OR QUERY
this authority; they never restate its counts.

THE `vocabulary` FLAG (§7.74: a convention promoted from prose to a typed field of the object it
governs). A class that exists to be SUBCLASSED — this module's two bases, a per-drawer family base —
sets `vocabulary = False`: its code names the family, not a refusal any site raises. `codes_for` counts
only `vocabulary = True` leaves, which is what a per-module census means.

`python -O` (§4 ruling 5). Nothing here rides `assert`. Every check in this module and in every drawer
that imports it is an explicit `raise`, so the taxonomy is identical with and without the flag. A
certificate resting on an assert rests on a flag.
"""
from __future__ import annotations

from typing import Any, Dict, Optional, Tuple

# ---- the disposition levels this module carries (the exception-channel half of §7.72's ladder) ----

LEVEL_META = "meta-level"        # the computation declines malformed input
LEVEL_INTEGRITY = "integrity"    # the module's own certified identity failed at runtime
LEVELS: Tuple[str, ...] = (LEVEL_META, LEVEL_INTEGRITY)


class RefusalCodeCollision(RuntimeError):
    """Two DIFFERENT classes claimed one refusal code. The register principle (§7.71/§7.74) says a
    load-bearing name is registered ONCE; a collision is the `KernelMismatchRefusal` disease at the
    code grain, caught at import rather than discovered in a consumer."""


class ReservedFieldCollision(RuntimeError):
    """A raise site named a public witness/detail field after one of the TYPED FIELDS that classify
    the exception itself. Caught at construction because the alternative is silent: the witness
    value would shadow the classifying field and a consumer reading `exc.level` would get the
    drawer's σ grain instead of the disposition rung — the register-principle disease one grain
    down, inside a single object. Found exactly this way at s65 T3, in the amalgamate `agree`
    halt."""


# The typed fields that classify an exception. A public field may never take one of these names:
# the object's own vocabulary comes first, and a witness that wants the word picks another.
RESERVED_FIELDS = frozenset({
    "args", "code", "detail", "invariant", "level", "message", "vocabulary", "witness",
})


def _check_public_fields(cls: type, fields: Dict[str, Any], kind: str) -> None:
    clash = sorted(set(fields) & RESERVED_FIELDS)
    if clash:
        raise ReservedFieldCollision(
            f"{cls.__name__} was raised with {kind} field(s) {clash} that shadow the typed fields "
            f"classifying the exception ({sorted(RESERVED_FIELDS)}) -- rename the field at the "
            "raise site (the object's own vocabulary is registered first)")


# ---- the register (the ONE authority for the code vocabulary; napkin 0h) --------------------------

_REGISTRY: Dict[str, Dict[str, Any]] = {}


def _register(cls: type) -> None:
    """File a class that declares its OWN `code`. Re-registration by the same (module, qualname) is a
    module reload and is allowed; a different class claiming a live code is a collision."""
    code = cls.__dict__["code"]
    if not isinstance(code, str) or not code:
        raise RefusalCodeCollision(f"{cls.__qualname__} declared a non-string refusal code {code!r}")
    identity = (cls.__module__, cls.__qualname__)
    prior = _REGISTRY.get(code)
    if prior is not None and prior["identity"] != identity:
        raise RefusalCodeCollision(
            f"refusal code {code!r} is claimed by {prior['identity'][0]}.{prior['identity'][1]} and "
            f"again by {identity[0]}.{identity[1]} -- a load-bearing name is registered once "
            "(SS7.71 the register principle; SS7.74 refusals are its fourth grain)")
    _REGISTRY[code] = {
        "identity": identity,
        "module": cls.__module__,
        "class_name": cls.__name__,
        "level": getattr(cls, "level", LEVEL_META),
        # `vocabulary` is read from the class's OWN dict, never inherited: a leaf under a family
        # base must not inherit the base's opt-out, so every class is a vocabulary entry unless it
        # says otherwise in its own body.
        "vocabulary": bool(cls.__dict__.get("vocabulary", True)),
    }


def codes_for(module: Optional[str] = None, *, level: Optional[str] = None,
              include_bases: bool = False) -> Dict[str, str]:
    """The registered vocabulary as {code: class name}, optionally narrowed to one defining module
    and/or one disposition level. Family BASES (`vocabulary = False`) are excluded unless asked for:
    a per-module census counts the codes sites actually raise. This is the census surface — read it,
    never restate it (napkin 0h)."""
    out: Dict[str, str] = {}
    for code, row in _REGISTRY.items():
        if module is not None and row["module"] != module:
            continue
        if level is not None and row["level"] != level:
            continue
        if not include_bases and not row["vocabulary"]:
            continue
        out[code] = row["class_name"]
    return dict(sorted(out.items()))


def registry_rows() -> Tuple[Dict[str, Any], ...]:
    """Every registered row, complete, in code order — the authority's full surface for a consumer
    that needs the level and defining module beside the name."""
    return tuple(dict(row, code=code) for code, row in sorted(_REGISTRY.items()))


def code_of(exc: BaseException) -> Optional[str]:
    """The registered code an exception instance carries, or None if it is not part of the
    taxonomy. Consumers CITE THE CODE (§7.74), so this is the supported read."""
    code = getattr(exc, "code", None)
    return code if isinstance(code, str) and code in _REGISTRY else None


# ---- the META-LEVEL rung: malformed input, declined ----------------------------------------------

class AtlasRefusal(ValueError):
    """Base of every INPUT-VALIDATION refusal in the atlas drawers (§7.72's meta-level rung). The
    caller's presentation was not complete/valid finite data; the drawer computed nothing and claims
    nothing. A ValueError, because declining malformed input is a caller-facing condition.

    Carries a machine-readable `code` (the `AffineSeamRefusal` shape, generalized) and an open
    `detail` mapping of PUBLIC FIELDS naming exactly what was wrong — never a bare message a consumer
    would have to parse."""
    code = "ATLAS_REFUSAL"
    level = LEVEL_META
    vocabulary = False               # a family base, not a raised vocabulary entry

    def __init__(self, message: str, **detail: Any) -> None:
        _check_public_fields(type(self), detail, "detail")
        super().__init__(f"[{self.code}] {message}")
        self.message = message
        self.detail: Dict[str, Any] = dict(detail)
        for name, value in detail.items():
            setattr(self, name, value)

    def __init_subclass__(cls, **kwargs: Any) -> None:
        super().__init_subclass__(**kwargs)
        if "code" in cls.__dict__:
            _register(cls)


class EmptyPresentationRefusal(AtlasRefusal):
    """Base of the empty-input guards (§4 ruling 1's DECLAREDNESS dimension; napkin 20c). An empty
    carrier / stage list / diagram is not a small instance of the problem — it is the ABSENCE of a
    presentation, and every invariant these drawers report is vacuously satisfied on it. Vacuous
    satisfaction printed as a positive verdict is the failure this family exists to prevent: a
    consumer reading `BIJECTIVE`, `bound_met=True`, or `reconstructs=True` off nothing at all."""
    code = "EMPTY_PRESENTATION"
    vocabulary = False               # a family base; each drawer registers its own leaf


# ---- the INTEGRITY rung: the module's own certified identity, failing at runtime -------------------

class AtlasIntegrityError(RuntimeError):
    """Base of the INTEGRITY halts (§7.75). A theorem invariant the drawer asserts ABOUT ITS OWN
    OUTPUT did not hold on well-formed input: κ injectivity, the P = im κ ⊔ Ω split, the fiber
    identity, the descent chain, the two-route `agree`. The residual is the verification, so a breach
    is the instrument reading wrong — not a disposition of the input and not a mathematical no-go.

    A RuntimeError BY DESIGN, outside the ValueError tree the refusals live in: `except ValueError`
    around a drawer call must not swallow an integrity halt (§7.72's separation preserved at the new
    rung). Public fields: `invariant` (the law, with its source citation) and `witness` (the objects
    that disagreed)."""
    code = "ATLAS_INTEGRITY"
    level = LEVEL_INTEGRITY
    vocabulary = False

    def __init__(self, invariant: str, message: str = "", **witness: Any) -> None:
        _check_public_fields(type(self), witness, "witness")
        text = f"[{self.code}] integrity: {invariant}"
        if message:
            text = f"{text} -- {message}"
        super().__init__(text)
        self.invariant = invariant
        self.message = message
        self.witness: Dict[str, Any] = dict(witness)
        for name, value in witness.items():
            setattr(self, name, value)

    def __init_subclass__(cls, **kwargs: Any) -> None:
        super().__init_subclass__(**kwargs)
        if "code" in cls.__dict__:
            _register(cls)


def require(condition: Any, exc_class: type, invariant: str, message: str = "", **witness: Any) -> None:
    """The assert→raise replacement (§4 ruling 5): state a theorem invariant on a public path as an
    EXPLICIT raise of a typed integrity class. Identical under `python -O`, which a bare `assert` is
    not — a certificate resting on an assert rests on a flag."""
    if not condition:
        raise exc_class(invariant, message, **witness)


# the two roots register explicitly (`__init_subclass__` fires for subclasses, never for the class
# that defines it); every leaf below them registers itself the moment it declares its own code.
_register(AtlasRefusal)
_register(AtlasIntegrityError)

VerificationRefusal = AtlasRefusal
