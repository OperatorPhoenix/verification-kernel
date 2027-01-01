import VerificationKernel.Mechanics.Packet.SharedPacketCoverBoundary

/-!
# Vertical complete-packet cross-law certificate

This module isolates the packet-cross-law gate from the carrier-cover
Beck--Chevalley gate.

For a formed three-row cover, a raw vertical boundary fixes actual source and
target components and an actual arrow in each selected packet fiber.  A raw
boundary records only:

* the exact identification of the formed packet transport with the Unit 7
  inverse/op transport;
* those actual degree-zero components, arrows, and literal presentations; and
* an independently supplied cellwise comparison under test.

The successful certificate upgrades that fixed cellwise comparison with all
packet cross-laws and the complete attachment equivalence, then requires a
direct complete-packet rectangle relating the result to the decoded canonical
selected fiber arrow.  No cover route, cover proarrow, carrier Cartesianity, or
Beck--Chevalley datum occurs here.

All semantic obligations are indexed by actual global-packet/degree-zero
components.  No component is selected by formation, so an empty component
type leaves the pointwise obligations vacuous.

Canonical concrete Cech restriction is exposed as a GREEN specialization: at
degree zero it does not change the selected global packet object, so its
vertical arrow is the literal identity.  Keeping the raw boundary more general
is essential for the permanent guard-to-local cellwise/no-cross-laws RED,
whose two packet presentations are genuinely different.
-/

noncomputable section

open CategoryTheory

universe
  u vCandidate vPacket
  uCandidate uPacket uCompleteArrow
  uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Descent
open VerificationKernel.Mechanics.Indexed
open VerificationKernel.Mechanics.Descent.CompletePacketContravariantAdapter

/-! ## Raw Unit 7 inverse/op transport -/

/-- The inverse/op packet pseudofunctor needs only the raw Unit 7 transport
skeleton.  Semantic triangle and pentagon data play no role in forming the
canonical degree-zero vertical arrow. -/
def rawContravariantPacketPseudofunctor
    {B : Type u} [Groupoid.{u} B]
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (field :
      RawFlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k) :
    Pseudofunctor
      (LocallyDiscrete Bᵒᵖ)
      CategoryTheory.Cat :=
  (inverseBasePseudofunctor (P := B)).comp
    field.packetPseudofunctor

/-- Unit 8's contravariant transport interface formed from raw Unit 7 data.
The fibers remain the literal selected complete-packet groupoids. -/
def rawPacketTransport
    {B : Type u} [Groupoid.{u} B]
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (field :
      RawFlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k) :
    NormalizedGroupoidTransport.{u, u, uPacket, vPacket} B where
  pseudofunctor := rawContravariantPacketPseudofunctor field
  fiberIsGroupoid := by
    intro b
    change IsGroupoid (F.packet b)
    infer_instance

@[simp]
theorem rawPacketTransport_fiber
    {B : Type u} [Groupoid.{u} B]
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (field :
      RawFlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k)
    (b : B) :
    (rawPacketTransport field).Fiber b = F.packet b :=
  rfl

/-- Right identity in the selected complete-arrow language.  This follows
from faithful denotation and the strict preservation laws; it does not add a
composition operation on semantic complete-packet equivalences. -/
theorem selectedCompleteArrow_comp_identity
    (packet :
      SelectedCompletePacketGroupoid.{
        vPacket, uPacket, uCompleteArrow})
    {source target : packet}
    (arrow : packet.CompleteArrow source target) :
    packet.compose arrow (packet.identity target) = arrow := by
  calc
    packet.compose arrow (packet.identity target) =
        packet.completeArrow (packet.denote arrow ≫ 𝟙 target) := by
      rw [packet.completeArrow_comp]
      rw [packet.completeArrow_denote]
      rw [packet.completeArrow_id]
    _ = packet.completeArrow (packet.denote arrow) := by
      simp
    _ = arrow :=
      packet.completeArrow_denote arrow

/-! ## Exact transport alignment and canonical restriction -/

section Alignment

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q)
    (field :
      RawFlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k)

/-- Reindex one formed packet fiber along its exact identification with the
raw Unit 7 inverse/op transport. -/
def rawPacketFiberIdentificationFunctor
    (transportIdentification :
      formation.packetTransport = rawPacketTransport field)
    (b : B) :
    formation.packetTransport.Fiber b ⥤ F.packet b := by
  change
    formation.packetTransport.Fiber b ⥤
      (rawPacketTransport field).Fiber b
  exact
    (eqToHom
        (congrArg
          (fun transport :
              NormalizedGroupoidTransport.{u, u, uPacket, vPacket} B =>
            transport.pseudofunctor.obj
              (LocallyDiscrete.mk (Opposite.op b)))
          transportIdentification)).toFunctor

/-- One formed packet object, reinterpreted as the literally selected Unit 7
packet object. -/
def rawPacketObjectOfTransportIdentification
    (transportIdentification :
      formation.packetTransport = rawPacketTransport field)
    (b : B)
    (selected : formation.packetTransport.Fiber b) :
    F.packet b :=
  (rawPacketFiberIdentificationFunctor
    formation field transportIdentification b).obj selected

/-- One formed packet arrow, reinterpreted in the literally selected Unit 7
packet groupoid. -/
def rawPacketArrowOfTransportIdentification
    (transportIdentification :
      formation.packetTransport = rawPacketTransport field)
    {b : B}
    {source target : formation.packetTransport.Fiber b}
    (arrow : source ⟶ target) :
    rawPacketObjectOfTransportIdentification
        formation field transportIdentification b source ⟶
      rawPacketObjectOfTransportIdentification
        formation field transportIdentification b target :=
  (rawPacketFiberIdentificationFunctor
    formation field transportIdentification b).map arrow

/-- The source selected packet at one actual global-packet/degree-zero
component. -/
def canonicalVerticalSourceSelected
    (transportIdentification :
      formation.packetTransport = rawPacketTransport field)
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    F.packet i.2.base :=
  rawPacketObjectOfTransportIdentification
    formation field transportIdentification i.2.base
    (i.1.obj i.2.base)

/-- The target selected packet is the degree-zero component of canonical Cech
restriction, reinterpreted in the same Unit 7 fiber. -/
def canonicalVerticalTargetSelected
    (transportIdentification :
      formation.packetTransport = rawPacketTransport field)
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    F.packet i.2.base :=
  rawPacketObjectOfTransportIdentification
    formation field transportIdentification i.2.base
    ((formation.packetComparison.obj i.1).upstairs.obj i.2)

/-- Canonical restriction does not alter the selected packet at degree zero.
This is the literal identity arrow in the formed packet fiber. -/
def canonicalVerticalTransportArrow
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    i.1.obj i.2.base ⟶
      (formation.packetComparison.obj i.1).upstairs.obj i.2 := by
  change i.1.obj i.2.base ⟶ i.1.obj i.2.base
  exact 𝟙 _

/-- The same canonical identity arrow, now in the actual Unit 7 selected
packet groupoid. -/
def canonicalVerticalSelectedArrow
    (transportIdentification :
      formation.packetTransport = rawPacketTransport field)
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    canonicalVerticalSourceSelected
        formation field transportIdentification i ⟶
      canonicalVerticalTargetSelected
        formation field transportIdentification i :=
  rawPacketArrowOfTransportIdentification
    formation field transportIdentification
    (canonicalVerticalTransportArrow formation i)

/-- Decode the canonical degree-zero selected arrow through the raw Unit 7
semantic field. -/
def canonicalDecodedVerticalPacketEquivalence
    (transportIdentification :
      formation.packetTransport = rawPacketTransport field)
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    (field.denotation.presentation i.2.base
        (canonicalVerticalSourceSelected
          formation field transportIdentification i)).Equivalence
      (field.denotation.presentation i.2.base
        (canonicalVerticalTargetSelected
          formation field transportIdentification i)) :=
  field.denotation.decode i.2.base
    ((F.packet i.2.base).completeArrow
      (canonicalVerticalSelectedArrow
        formation field transportIdentification i))

end Alignment

/-! ## Raw vertical comparison boundary -/

set_option linter.checkUnivs false in
/-- Raw semantic boundary for one fixed vertical packet comparison.

The source, target, and arrow are actual values in the formed packet fiber and
are carried into the selected Unit 7 groupoid by one exact transport
identification.  `verticalCellwise` is an independently fixed comparison
between their literal presentations.  In particular, the boundary does not
assume the cross-laws or attachment equivalence whose absence the gate must be
able to detect. -/
structure VerticalPacketComparisonBoundary
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q)
    (field :
      RawFlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k) where
  packetTransportIdentification :
    formation.packetTransport = rawPacketTransport field
  sourceComponent :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      formation.packetTransport.Fiber i.2.base
  targetComponent :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      formation.packetTransport.Fiber i.2.base
  verticalArrow :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      sourceComponent i ⟶ targetComponent i
  verticalCellwise :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      PresentationCellwiseEquivalence
        (field.denotation.presentation i.2.base
          (rawPacketObjectOfTransportIdentification
            formation field packetTransportIdentification i.2.base
            (sourceComponent i)))
        (field.denotation.presentation i.2.base
          (rawPacketObjectOfTransportIdentification
            formation field packetTransportIdentification i.2.base
            (targetComponent i)))

namespace VerticalPacketComparisonBoundary

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q}
    {field :
      RawFlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k}
    (boundary :
      VerticalPacketComparisonBoundary formation field)

/-- The actual semantic component type. -/
abbrev Component
    (_boundary :
      VerticalPacketComparisonBoundary formation field) :=
  formation.GlobalPacket × ConcreteDegreeZero q

/-- Literal source selected packet. -/
abbrev sourceSelected (i : boundary.Component) :
    F.packet i.2.base :=
  rawPacketObjectOfTransportIdentification
    formation field boundary.packetTransportIdentification i.2.base
    (boundary.sourceComponent i)

/-- Literal target selected packet. -/
abbrev targetSelected (i : boundary.Component) :
    F.packet i.2.base :=
  rawPacketObjectOfTransportIdentification
    formation field boundary.packetTransportIdentification i.2.base
    (boundary.targetComponent i)

/-- Literal Unit 7 presentation at the source endpoint. -/
abbrev sourcePresentation (i : boundary.Component) :=
  field.denotation.presentation i.2.base
    (boundary.sourceSelected i)

/-- Literal Unit 7 presentation at the target endpoint. -/
abbrev targetPresentation (i : boundary.Component) :=
  field.denotation.presentation i.2.base
    (boundary.targetSelected i)

/-- The fixed actual vertical arrow, reinterpreted in the selected Unit 7
packet groupoid. -/
def selectedVerticalArrow (i : boundary.Component) :
    boundary.sourceSelected i ⟶ boundary.targetSelected i :=
  rawPacketArrowOfTransportIdentification
    formation field boundary.packetTransportIdentification
    (boundary.verticalArrow i)

/-- The faithful selected complete-arrow presentation of the fixed vertical
fiber arrow. -/
def selectedVerticalCompleteArrow
    (i : boundary.Component) :
    (F.packet i.2.base).CompleteArrow
      (boundary.sourceSelected i) (boundary.targetSelected i) :=
  (F.packet i.2.base).completeArrow
    (boundary.selectedVerticalArrow i)

/-- The selected complete-arrow presentation denotes the fixed Unit 7 fiber
arrow exactly. -/
@[simp]
theorem denote_selectedVerticalCompleteArrow
    (i : boundary.Component) :
    (F.packet i.2.base).denote
        (boundary.selectedVerticalCompleteArrow i) =
      boundary.selectedVerticalArrow i :=
  (F.packet i.2.base).denote_completeArrow
    (boundary.selectedVerticalArrow i)

/-- Decode the fixed selected arrow into its actual Unit 7 complete-packet
equivalence. -/
def decodedVerticalPacketEquivalence
    (i : boundary.Component) :
    (boundary.sourcePresentation i).Equivalence
      (boundary.targetPresentation i) :=
  field.denotation.decode i.2.base
    (boundary.selectedVerticalCompleteArrow i)

/-- The target identity as decoded from the selected complete-arrow language.
It is kept distinct from the separately authored semantic identity. -/
def decodedTargetIdentity
    (i : boundary.Component) :
    (boundary.targetPresentation i).Equivalence
      (boundary.targetPresentation i) :=
  field.denotation.decode i.2.base
    ((F.packet i.2.base).identity
      (boundary.targetSelected i))

/-- Cross-law data for the fixed raw vertical cellwise comparison. -/
abbrev CrossLaw (i : boundary.Component) : Prop :=
  let source := boundary.sourcePresentation i
  let target := boundary.targetPresentation i
  letI := source.openDistribLattice
  letI := source.openBoundedOrder
  letI := target.openDistribLattice
  letI := target.openBoundedOrder
  PacketCrossLawData
    source.system target.system c k source.Open target.Open
    source.packet target.packet (boundary.verticalCellwise i)

/-- Complete attachment comparison for the same fixed raw cellwise
comparison. -/
abbrev AttachmentEquivalence (i : boundary.Component) : Type _ :=
  PacketAttachmentDiagramEquivalence
    (boundary.sourcePresentation i).attachment
    (boundary.targetPresentation i).attachment
    (boundary.verticalCellwise i).state
    (boundary.verticalCellwise i).literalPaths
    (boundary.verticalCellwise i).dispositions
    (boundary.verticalCellwise i).provenances

/-- Upgrade the fixed raw cellwise comparison to an actual complete-packet
equivalence. -/
def packetEquivalence
    (i : boundary.Component)
    (cross : boundary.CrossLaw i)
    (attachment : boundary.AttachmentEquivalence i) :
    (boundary.sourcePresentation i).Equivalence
      (boundary.targetPresentation i) where
  cellwise := boundary.verticalCellwise i
  cross := cross
  attachment := attachment

/-- The canonical raw boundary uses the cellwise layer of the actual decoded
degree-zero vertical arrow.  Arbitrary boundaries remain available so a
cellwise comparison lacking cross-laws can still form the RED input. -/
def canonical
    (transportIdentification :
      formation.packetTransport = rawPacketTransport field) :
    VerticalPacketComparisonBoundary formation field where
  packetTransportIdentification := transportIdentification
  sourceComponent := fun i =>
    i.1.obj i.2.base
  targetComponent := fun i =>
    (formation.packetComparison.obj i.1).upstairs.obj i.2
  verticalArrow := fun i =>
    canonicalVerticalTransportArrow formation i
  verticalCellwise := fun i =>
    (canonicalDecodedVerticalPacketEquivalence
      formation field transportIdentification i).cellwise

end VerticalPacketComparisonBoundary

/-! ## Successful exact upgrade -/

set_option linter.checkUnivs false in
/-- Successful vertical packet-cross-law certification.

`decodeAgreement` is deliberately a complete-packet rectangle rather than an
equality of presentation-sensitive records.  It says that the CPE assembled
from the independently tested cellwise comparison is the same semantic
vertical as the decoded selected arrow.  Its right edge is the selected
complete-arrow identity decoded by Unit 7, while its left edge is Unit 7's
separately authored semantic identity; this is exactly the orientation of the
existing `decode_compose` law. -/
structure VerticalPacketCrossLawCertificate
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q}
    {field :
      RawFlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k}
    (boundary :
      VerticalPacketComparisonBoundary formation field) where
  cross :
    ∀ i : boundary.Component,
      boundary.CrossLaw i
  attachment :
    ∀ i : boundary.Component,
      boundary.AttachmentEquivalence i
  decodeAgreement :
    ∀ i : boundary.Component,
      CompletePacketRectangle
        (boundary.decodedVerticalPacketEquivalence i)
        (boundary.decodedTargetIdentity i)
        (field.denotation.identity i.2.base
          (boundary.sourceSelected i))
        (boundary.packetEquivalence i
          (cross i) (attachment i))

namespace VerticalPacketCrossLawCertificate

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q}
    {field :
      RawFlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k}
    {boundary :
      VerticalPacketComparisonBoundary formation field}
    (certificate :
      VerticalPacketCrossLawCertificate boundary)

/-- The certified complete-packet equivalence at one actual component. -/
abbrev completePacketEquivalence (i : boundary.Component) :=
  boundary.packetEquivalence i
    (certificate.cross i) (certificate.attachment i)

/-- Failure of the cross-laws at one exhibited actual component refutes the
whole vertical certificate.  This is the direct hook used by a
cellwise/no-cross-laws RED; no cover comparison is implicated. -/
theorem not_nonempty_of_noCross
    (i : boundary.Component)
    (fails : ¬ boundary.CrossLaw i) :
    ¬ Nonempty (VerticalPacketCrossLawCertificate boundary) := by
  rintro ⟨candidate⟩
  exact fails (candidate.cross i)

/-- Empty actual-component domains are certified pointwise without selecting a
phantom global packet or Cech vertex. -/
def ofEmptyComponents
    (empty : IsEmpty boundary.Component) :
    VerticalPacketCrossLawCertificate boundary where
  cross := fun i => isEmptyElim i
  attachment := fun i => isEmptyElim i
  decodeAgreement := fun i => isEmptyElim i

/-- Canonical GREEN certificate from the raw Unit 7 semantic field.

The direct agreement square is the field's existing composition rectangle
for the canonical vertical complete arrow followed by the selected target
identity.  Faithful complete-arrow denotation reduces that composite back to
the same vertical arrow. -/
def canonicalRaw
    (transportIdentification :
      formation.packetTransport = rawPacketTransport field) :
    VerticalPacketCrossLawCertificate
      (VerticalPacketComparisonBoundary.canonical
        (formation := formation) (field := field)
        transportIdentification) where
  cross := fun i =>
    (canonicalDecodedVerticalPacketEquivalence
      formation field transportIdentification i).cross
  attachment := fun i =>
    (canonicalDecodedVerticalPacketEquivalence
      formation field transportIdentification i).attachment
  decodeAgreement := by
    intro i
    let arrow :=
      (F.packet i.2.base).completeArrow
        (canonicalVerticalSelectedArrow
          formation field transportIdentification i)
    have composition :=
      field.denotation.decode_compose
        i.2.base arrow
        ((F.packet i.2.base).identity
          (canonicalVerticalTargetSelected
            formation field transportIdentification i))
    rw [selectedCompleteArrow_comp_identity] at composition
    exact composition.rectangle

/-- Coherent Unit 7 fields enter the same canonical GREEN constructor through
their retained raw semantic field.  Higher triangle and pentagon coherence is
preserved by the field but is not consumed by this isolated vertical gate. -/
def canonicalOfFlatPacketField
    (coherentField :
      FlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k)
    (transportIdentification :
      formation.packetTransport =
        VerificationKernel.Mechanics.Descent.CompletePacketFiniteCechReturn.packetTransport
          coherentField) :
    VerticalPacketCrossLawCertificate
      (VerticalPacketComparisonBoundary.canonical
        (formation := formation) (field := coherentField.raw)
        transportIdentification) :=
  canonicalRaw
    (formation := formation) (field := coherentField.raw)
    transportIdentification

end VerticalPacketCrossLawCertificate

end VerificationKernel.Mechanics.Packet
