import VerificationKernel.Mechanics.Descent.CompletePacketContravariantAdapter
import VerificationKernel.Mechanics.Descent.FiniteCechEffectiveDescent

/-!
# Selected finite Čech return for complete-packet fields

F4 Unit 10, complete-packet row return.  A Unit 7 coherent flat packet
field first enters Unit 8 through the verified inverse/op adapter.  For an
actual `SelectedFiniteEffectiveCover q`, Unit 8's canonical concrete Čech
effectivity theorem then gives an equivalence between global cartesian
packet sections and concrete Čech packet descent.

The fibers remain the literal Unit 7 `SelectedCompletePacketGroupoid`
values.  Their arrows therefore retain the selected typed `CompleteArrow`
presentations, while `field.denotation.decode` interprets those abstract
presentations as actual complete-packet equivalences.  This file does not
reconstruct packet cells or reprove any cross-law.

No marked return, realization or admission return, carrier-changing packet
Beck--Chevalley statement, row assembly, or capstone readiness theorem is
claimed here.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

universe
  u vCandidate vPacket
  uCandidate uPacket uCompleteArrow
  uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Descent.CompletePacketFiniteCechReturn

open VerificationKernel.Mechanics.Indexed
open VerificationKernel.Mechanics.Descent.CompletePacketContravariantAdapter

variable
    {U P : Type u}
    [Groupoid.{u} U] [Groupoid.{u} P]
    {q : U ⥤ P}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} P}
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (field :
      FlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k)

/-- The Unit 8 transport used by the packet row.  Pullback along a base
arrow is definitionally the verified inverse/op adapter, not a new packet
transport construction. -/
abbrev packetTransport :
    NormalizedGroupoidTransport.{u, u, uPacket, vPacket} P :=
  toNormalizedGroupoidTransport field

/-- Every adapted fiber is literally the selected complete-packet
groupoid already supplied by Unit 7. -/
@[simp]
theorem fiber_eq_selectedCompletePacketGroupoid
    (p : P) :
    (packetTransport field).Fiber p = F.packet p :=
  VerificationKernel.Mechanics.Descent.CompletePacketContravariantAdapter.fiber_eq_selectedCompletePacketGroupoid
    field p

/-- Lift one fiber morphism to its existing typed Unit 7 complete-arrow
presentation.  `CompleteArrow` is the faithful abstract presentation of a
fiber arrow; the next declaration applies the field's selected semantic
decoder to obtain the corresponding complete-packet equivalence. -/
def fiberCompleteArrow
    (p : P)
    {source target : (packetTransport field).Fiber p}
    (arrow : source ⟶ target) :
    (F.packet p).CompleteArrow source target :=
  (F.packet p).completeArrow arrow

/-- The retained typed complete-arrow presentation denotes the original
fiber morphism exactly. -/
@[simp]
theorem denote_fiberCompleteArrow
    (p : P)
    {source target : (packetTransport field).Fiber p}
    (arrow : source ⟶ target) :
    (F.packet p).denote (fiberCompleteArrow field p arrow) = arrow :=
  (F.packet p).denote_completeArrow arrow

/-- Decode a fiber morphism all the way to the actual Unit 7 equivalence
between its selected complete-packet presentations.  All four packet cells
and their cross-laws are supplied by `field.denotation`; none are rebuilt
by the finite-Čech return. -/
def fiberCompletePacketEquivalence
    (p : P)
    {source target : (packetTransport field).Fiber p}
    (arrow : source ⟶ target) :
    (field.denotation.presentation p source).Equivalence
      (field.denotation.presentation p target) :=
  field.denotation.decode p
    (fiberCompleteArrow field p arrow)

/-- The canonical selected finite-Čech equivalence for complete-packet
sections.  This is exactly Unit 8's concrete restriction equivalence
instantiated at the inverse/op packet transport. -/
noncomputable def completePacketFiniteCechEquivalence
    (cover : SelectedFiniteEffectiveCover q) :
    CartesianSectionGroupoid (packetTransport field) ≌
      ConcreteCechDescentGroupoid q (packetTransport field) :=
  cover.concreteCechRestrictionEquivalence (packetTransport field)

/-- The forward functor is literally canonical concrete Čech restriction,
not a separately chosen equivalent functor. -/
@[simp]
theorem completePacketFiniteCechEquivalence_functor
    (cover : SelectedFiniteEffectiveCover q) :
    (completePacketFiniteCechEquivalence field cover).functor =
      concreteCechRestrictionFunctor
        (q := q) (E := packetTransport field) :=
  cover.concreteCechRestrictionEquivalence_functor
    (packetTransport field)

/-- Exact packet-row return effectivity: canonical concrete restriction is
an equivalence for the selected effective cover. -/
theorem completePacketConcreteRestriction_isEquivalence
    (cover : SelectedFiniteEffectiveCover q) :
    (concreteCechRestrictionFunctor
      (q := q) (E := packetTransport field)).IsEquivalence :=
  cover.concreteCechRestriction_isEquivalence

/-!
## Scope boundary

The result is only the complete-packet row's selected finite-cover return.
It reuses Unit 7 packet arrows, their selected semantic decoding, and Unit
8 effectivity verbatim.  It does not prove packet Beck--Chevalley for a
carrier-changing proarrow, marking Fubini or marked return, realization or
admission effectivity, incidence, witness lifting, row coverage, or the
Unit 10 capstone.
-/

end VerificationKernel.Mechanics.Descent.CompletePacketFiniteCechReturn
