import VerificationKernel.Mechanics.Descent.MarkedGrothendieckDescent
import VerificationKernel.Mechanics.Descent.NormalizedTransportProjectionConcreteCech

/-!
# Formed selector, marked, and packet cover rows

This module packages the proof-free formation data for the first three rows
of the Unit 10 descent ladder over one selected finite effective cover.

The marked row is the category-of-elements transport of one coherent
type-valued marking.  Its projection to the selector row is therefore the
canonical `categoryOfElementsProjection`.

The packet row is deliberately more general.  Its normalized transport and
its normalized projection to the marked transport are authored data.  In
particular, the packet projection is not inferred from a Unit 7
`IndexedPacketFamily.asPacket`, whose direction is candidate-to-packet and
which supplies no inverse or forgetful packet-to-marked functor.

The two normalized projections induce the global and concrete Cech
dependency functors.  Their canonical
`concreteCechRestrictionProjectionIso`s are exactly the marked and packet
dependency squares needed later by `FiveRowComparisonData`.

No row equivalence, marking Fubini theorem, packet cross-law, carrier-cover
Beck--Chevalley certificate, incidence, witness lifting, coverage,
realization/admission extension layer, readiness theorem, or control is
asserted here.
-/

noncomputable section

open CategoryTheory

universe u uSelector vSelector uPacket vPacket uMark

namespace VerificationKernel.Mechanics.Descent

variable
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    (q : U ⥤ B)

set_option linter.checkUnivs false in
/-- Proof-free formation of the selector, marked, and packet rows over one
selected finite effective cover.

The packet-to-marked projection is an authored normalized projection.  Its
presence is a formation requirement for this three-row tower, not a
successful descent gate and not a consequence of the standalone Unit 7
packet interface. -/
structure ThreeRowCoverFormation where
  cover :
    SelectedFiniteEffectiveCover q
  selectorTransport :
    NormalizedGroupoidTransport.{
      u, u, uSelector, vSelector} B
  marking :
    CoherentTypeValuedMarking.{
      u, u, uSelector, vSelector, uMark}
      selectorTransport
  packetTransport :
    NormalizedGroupoidTransport.{
      u, u, uPacket, vPacket} B
  packetToMarked :
    NormalizedTransportProjection
      packetTransport
      (marking.categoryOfElementsTransport
        (E := selectorTransport))

namespace ThreeRowCoverFormation

variable
    {q : U ⥤ B}
    (D :
      ThreeRowCoverFormation.{
        u, uSelector, vSelector, uPacket, vPacket, uMark} q)

/-! ## The three normalized transports and their projections -/

/-- The category-of-elements transport forming the marked row. -/
abbrev markedTransport :
    NormalizedGroupoidTransport.{
      u, u, max uSelector uMark, vSelector} B :=
  D.marking.categoryOfElementsTransport
    (E := D.selectorTransport)

/-- The canonical marked-to-selector normalized projection. -/
abbrev markedToSelector :
    NormalizedTransportProjection
      D.markedTransport D.selectorTransport :=
  categoryOfElementsProjection D.marking

/-- The authored packet-to-marked normalized projection. -/
abbrev packetToMarkedProjection :
    NormalizedTransportProjection
      D.packetTransport D.markedTransport :=
  D.packetToMarked

/-! ## Global row groupoids -/

/-- Global selector row. -/
abbrev GlobalSelector :=
  CartesianSectionGroupoid D.selectorTransport

/-- Global coherently marked selector row. -/
abbrev GlobalMarked :=
  CartesianSectionGroupoid D.markedTransport

/-- Global packet row. -/
abbrev GlobalPacket :=
  CartesianSectionGroupoid D.packetTransport

/-! ## Concrete Cech row groupoids -/

/-- Concrete Cech selector row. -/
abbrev DescendedSelector :=
  ConcreteCechDescentGroupoid q D.selectorTransport

/-- Concrete Cech coherently marked selector row. -/
abbrev DescendedMarked :=
  ConcreteCechDescentGroupoid q D.markedTransport

/-- Concrete Cech packet row. -/
abbrev DescendedPacket :=
  ConcreteCechDescentGroupoid q D.packetTransport

/-! ## Dependency functors inside the two towers -/

/-- Forget marks from a global marked selector. -/
abbrev globalMarkedToSelector :
    D.GlobalMarked ⥤ D.GlobalSelector :=
  D.markedToSelector.mapCartesianSections

/-- Apply the authored packet-to-marked projection to global packet
sections. -/
abbrev globalPacketToMarked :
    D.GlobalPacket ⥤ D.GlobalMarked :=
  D.packetToMarkedProjection.mapCartesianSections

/-- Forget marks from concrete Cech marked descent data. -/
abbrev descendedMarkedToSelector :
    D.DescendedMarked ⥤ D.DescendedSelector :=
  D.markedToSelector.mapConcreteCechDescent q

/-- Apply the authored packet-to-marked projection to concrete Cech packet
descent data. -/
abbrev descendedPacketToMarked :
    D.DescendedPacket ⥤ D.DescendedMarked :=
  D.packetToMarkedProjection.mapConcreteCechDescent q

/-! ## The three canonical restriction comparison functors -/

/-- Canonical selector restriction across the selected cover. -/
abbrev selectorComparison :
    D.GlobalSelector ⥤ D.DescendedSelector :=
  concreteCechRestrictionFunctor
    (q := q) (E := D.selectorTransport)

/-- Canonical marked restriction across the same selected cover. -/
abbrev markedComparison :
    D.GlobalMarked ⥤ D.DescendedMarked :=
  concreteCechRestrictionFunctor
    (q := q) (E := D.markedTransport)

/-- Canonical packet restriction across the same selected cover. -/
abbrev packetComparison :
    D.GlobalPacket ⥤ D.DescendedPacket :=
  concreteCechRestrictionFunctor
    (q := q) (E := D.packetTransport)

/-! ## Canonical dependency squares -/

/-- Canonical marked/selector dependency square.

Its orientation is exactly

`markedComparison ⋙ descendedMarkedToSelector ≅
  globalMarkedToSelector ⋙ selectorComparison`.
-/
def markedDependencySquare :
    D.markedComparison ⋙ D.descendedMarkedToSelector ≅
      D.globalMarkedToSelector ⋙ D.selectorComparison :=
  D.markedToSelector.concreteCechRestrictionProjectionIso q

/-- Canonical packet/marked dependency square.

Its orientation is exactly

`packetComparison ⋙ descendedPacketToMarked ≅
  globalPacketToMarked ⋙ markedComparison`.
-/
def packetDependencySquare :
    D.packetComparison ⋙ D.descendedPacketToMarked ≅
      D.globalPacketToMarked ⋙ D.markedComparison :=
  D.packetToMarkedProjection.concreteCechRestrictionProjectionIso q

/-! ## Exact formation equations -/

@[simp]
theorem markedToSelector_fiberFunctor
    (b : B) :
    (D.markedToSelector.fiberFunctor b) =
      CategoryOfElements.π (D.marking.fiberMarking b) :=
  rfl

@[simp]
theorem globalMarkedToSelector_obj_obj
    (marked : D.GlobalMarked)
    (b : B) :
    ((D.globalMarkedToSelector.obj marked).obj b) =
      (marked.obj b).fst :=
  rfl

@[simp]
theorem descendedMarkedToSelector_obj_upstairs_obj
    (marked : D.DescendedMarked)
    (x : ConcreteDegreeZero q) :
    ((D.descendedMarkedToSelector.obj marked).upstairs.obj x) =
      (marked.upstairs.obj x).fst :=
  rfl

@[simp]
theorem markedDependencySquare_hom_app
    (marked : D.GlobalMarked) :
    D.markedDependencySquare.hom.app marked =
      D.markedToSelector.concreteCechRestrictionProjectionComparison
        q marked :=
  rfl

@[simp]
theorem packetDependencySquare_hom_app
    (packet : D.GlobalPacket) :
    D.packetDependencySquare.hom.app packet =
      D.packetToMarkedProjection.concreteCechRestrictionProjectionComparison
        q packet :=
  rfl

/-!
## Scope boundary

`cover` is retained only as the one selected cover shared by all three
rows.  This module does not consume its effectivity theorem and therefore
does not assert that any comparison functor is an equivalence.

The packet-to-marked projection is retained exactly as authored.  Nothing
here constructs it from Unit 7 packet data or certifies that its components
decode to complete-packet equivalences.  Those are later semantic
obligations.
-/

end ThreeRowCoverFormation

end VerificationKernel.Mechanics.Descent
