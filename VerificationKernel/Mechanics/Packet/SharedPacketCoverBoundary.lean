import VerificationKernel.Mechanics.Descent.ThreeRowCoverFormation
import VerificationKernel.Mechanics.Descent.CompletePacketFiniteCechReturn
import VerificationKernel.Mechanics.Packet.CarrierChangingCoverReturn

/-!
# Shared packet-cover semantic boundary

This module links the canonical packet/marked restriction square of a formed
three-row cover to actual Unit 7 complete-packet semantics.

The categorical square remains
`ThreeRowCoverFormation.packetDependencySquare`.  Two separately authored
packet routes lift its two marked sides.  A successful certificate selects a
natural isomorphism between those packet routes, requires its projection to be
the canonical square exactly, and decodes every actual local component through
the Unit 7 packet field.

Carrier-cover proarrows are indexed by the actual component type.  There is no
chosen global packet or chosen Cech vertex, so an empty component type leaves
all pointwise obligations vacuous.

No realization/admission extension square, admission-incidence doctrine,
coverage exhaustiveness, readiness theorem, or control is asserted here.
-/

noncomputable section

open CategoryTheory

universe
  u vCandidate vPacket
  uCandidate uPacket uCompleteArrow
  uDoctrine uState uScalar uOpen uData uAttach
  uRowLeft uRowRight

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Descent
open VerificationKernel.Mechanics.Indexed
open VerificationKernel.Mechanics.Descent.CompletePacketFiniteCechReturn

/-! ## Literal presentation endpoints -/

/-- A carrier-cover proarrow whose attachment diagram is definitionally the
attachment diagram of one Unit 7 complete-packet presentation. -/
structure LiteralPresentationCoverProarrow
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (presentation :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k)
    (RowIndex : Type uRowLeft) where
  Tag : Type uAttach
  preservedTag :
    presentation.attachment.carrier.thread.PreservedTag (Tag := Tag)
  graphSourceTotal :
    presentation.attachment.receiptGraph.graph.SourceTotal
  graphSemanticDeterministic :
    presentation.attachment.receiptGraph.graph.SemanticDeterministic
  rowCoverage :
    RowIndex → CoverageLedger.{uAttach}

namespace LiteralPresentationCoverProarrow

/-- Forget only the literal-presentation wrapper.  The resulting proarrow's
diagram is definitionally `presentation.attachment`. -/
def toCarrierChangingCoverProarrow
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {presentation :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    {RowIndex : Type uRowLeft}
    (route : LiteralPresentationCoverProarrow presentation RowIndex) :
    CarrierChangingCoverProarrow.{
      uState, uData, uAttach, uRowLeft}
      RowIndex
      (presentation.packet.state.quotient.target.State c)
      presentation.packet.pathRecovery.LiteralName
      presentation.packet.pathRecovery.Disposition
      presentation.packet.pathRecovery.Provenance
      presentation.packet.pathRecovery.realize where
  diagram := presentation.attachment
  Tag := route.Tag
  preservedTag := route.preservedTag
  graphSourceTotal := route.graphSourceTotal
  graphSemanticDeterministic := route.graphSemanticDeterministic
  rowCoverage := route.rowCoverage

@[simp]
theorem toCarrierChangingCoverProarrow_diagram
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {presentation :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    {RowIndex : Type uRowLeft}
    (route : LiteralPresentationCoverProarrow presentation RowIndex) :
    route.toCarrierChangingCoverProarrow.diagram =
      presentation.attachment :=
  rfl

end LiteralPresentationCoverProarrow

/-! ## Presentation-level comparison abbreviations -/

/-- The cellwise packet comparison between two literal Unit 7
presentations. -/
abbrev PresentationCellwiseEquivalence
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (source target :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k) : Type _ :=
  letI := source.openDistribLattice
  letI := source.openBoundedOrder
  letI := target.openDistribLattice
  letI := target.openBoundedOrder
  CellwisePacketEquivalence
    source.system target.system c k source.Open target.Open
    source.packet target.packet

/-! ## Transport alignment helpers -/

section Alignment

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D₀ : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D₀}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D₀}
    {c : D₀.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q)
    (field :
      FlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k)

/-- The fiber functor induced by the exact identification of the formed
packet transport with the Unit 7 inverse/op transport. -/
def packetFiberIdentificationFunctor
    (transportIdentification :
      formation.packetTransport = packetTransport field)
    (b : B) :
    formation.packetTransport.Fiber b ⥤ F.packet b := by
  change
    formation.packetTransport.Fiber b ⥤
      (packetTransport field).Fiber b
  exact
    (eqToHom
        (congrArg
          (fun transport :
              NormalizedGroupoidTransport.{u, u, uPacket, vPacket} B =>
            transport.pseudofunctor.obj
              (CategoryTheory.LocallyDiscrete.mk (Opposite.op b)))
          transportIdentification)).toFunctor

/-- Reinterpret one formed packet-fiber object in the literally selected
Unit 7 packet groupoid after the authored transport identification. -/
def packetObjectOfTransportIdentification
    (transportIdentification :
      formation.packetTransport = packetTransport field)
    (b : B)
    (selected : formation.packetTransport.Fiber b) :
    F.packet b :=
  (packetFiberIdentificationFunctor
    formation field transportIdentification b).obj selected

/-- Reinterpret one formed packet-fiber arrow in the literally selected
Unit 7 packet groupoid after the same transport identification. -/
def packetArrowOfTransportIdentification
    (transportIdentification :
      formation.packetTransport = packetTransport field)
    {b : B}
    {source target : formation.packetTransport.Fiber b}
    (arrow : source ⟶ target) :
    packetObjectOfTransportIdentification
        formation field transportIdentification b source ⟶
      packetObjectOfTransportIdentification
        formation field transportIdentification b target :=
  (packetFiberIdentificationFunctor
    formation field transportIdentification b).map arrow

end Alignment

/-! ## Raw shared boundary -/

set_option linter.checkUnivs false in
/-- Raw semantic anchoring of two packet cover routes over the canonical
packet/marked dependency square.

`verticalCellwise` is intentionally distinct from `coverCellwise`: endpoint
coincidence does not identify the packet comparison used by the vertical
cross-law gate with the one used by carrier-cover Beck--Chevalley. -/
structure SharedPacketCoverAnchor
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D₀ : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D₀}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D₀}
    {c : D₀.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q)
    (field :
      FlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k)
    (LeftRowIndex : Type uRowLeft)
    (RightRowIndex : Type uRowRight) where
  packetTransportIdentification :
    formation.packetTransport = packetTransport field
  coverLeft :
    formation.GlobalPacket ⥤ formation.DescendedPacket
  coverRight :
    formation.GlobalPacket ⥤ formation.DescendedPacket
  leftProjection :
    formation.packetComparison ⋙ formation.descendedPacketToMarked ≅
      coverLeft ⋙ formation.descendedPacketToMarked
  rightProjection :
    coverRight ⋙ formation.descendedPacketToMarked ≅
      formation.globalPacketToMarked ⋙ formation.markedComparison
  leftRoute :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      LiteralPresentationCoverProarrow
        (field.denotation.presentation i.2.base
          (packetObjectOfTransportIdentification
            formation field packetTransportIdentification i.2.base
            ((coverLeft.obj i.1).upstairs.obj i.2)))
        LeftRowIndex
  rightRoute :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      LiteralPresentationCoverProarrow
        (field.denotation.presentation i.2.base
          (packetObjectOfTransportIdentification
            formation field packetTransportIdentification i.2.base
            ((coverRight.obj i.1).upstairs.obj i.2)))
        RightRowIndex
  coverCellwise :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      PresentationCellwiseEquivalence
        (field.denotation.presentation i.2.base
          (packetObjectOfTransportIdentification
            formation field packetTransportIdentification i.2.base
            ((coverLeft.obj i.1).upstairs.obj i.2)))
        (field.denotation.presentation i.2.base
          (packetObjectOfTransportIdentification
            formation field packetTransportIdentification i.2.base
            ((coverRight.obj i.1).upstairs.obj i.2)))
  verticalCellwise :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      PresentationCellwiseEquivalence
        (field.denotation.presentation i.2.base
          (packetObjectOfTransportIdentification
            formation field packetTransportIdentification i.2.base
            ((coverLeft.obj i.1).upstairs.obj i.2)))
        (field.denotation.presentation i.2.base
          (packetObjectOfTransportIdentification
            formation field packetTransportIdentification i.2.base
            ((coverRight.obj i.1).upstairs.obj i.2)))
  shadow :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      PacketAttachmentShadowEquivalence
        (leftRoute i).toCarrierChangingCoverProarrow.diagram.shadow
        (rightRoute i).toCarrierChangingCoverProarrow.diagram.shadow
        (coverCellwise i).state
        (coverCellwise i).literalPaths
        (coverCellwise i).dispositions
        (coverCellwise i).provenances

namespace SharedPacketCoverAnchor

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D₀ : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D₀}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D₀}
    {c : D₀.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q}
    {field :
      FlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k}
    {LeftRowIndex : Type uRowLeft}
    {RightRowIndex : Type uRowRight}
    (anchor :
      SharedPacketCoverAnchor
        formation field LeftRowIndex RightRowIndex)

/-- The actual component index.  This is a product type, not a selected
component stored in the boundary. -/
abbrev Component :=
  formation.GlobalPacket × ConcreteDegreeZero q

/-- Literal left Unit 7 packet object at one actual component. -/
def leftSelected
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    F.packet i.2.base :=
  packetObjectOfTransportIdentification
    formation field anchor.packetTransportIdentification i.2.base
    ((anchor.coverLeft.obj i.1).upstairs.obj i.2)

/-- Literal right Unit 7 packet object at one actual component. -/
def rightSelected
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    F.packet i.2.base :=
  packetObjectOfTransportIdentification
    formation field anchor.packetTransportIdentification i.2.base
    ((anchor.coverRight.obj i.1).upstairs.obj i.2)

/-- Literal left endpoint presentation. -/
abbrev leftPresentation
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :=
  field.denotation.presentation i.2.base (anchor.leftSelected i)

/-- Literal right endpoint presentation. -/
abbrev rightPresentation
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :=
  field.denotation.presentation i.2.base (anchor.rightSelected i)

/-- The exact left raw carrier-cover proarrow. -/
abbrev leftProarrow
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :=
  (anchor.leftRoute i).toCarrierChangingCoverProarrow

/-- The exact right raw carrier-cover proarrow. -/
abbrev rightProarrow
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :=
  (anchor.rightRoute i).toCarrierChangingCoverProarrow

/-! ## Actual packet arrows and Unit 7 decoding -/

/-- The actual local packet-groupoid arrow selected by one cover-route
natural isomorphism. -/
def selectedFiberArrow
    (routeIso : anchor.coverLeft ≅ anchor.coverRight)
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    anchor.leftSelected i ⟶ anchor.rightSelected i :=
  packetArrowOfTransportIdentification
    formation field anchor.packetTransportIdentification
    (((routeIso.hom.app i.1).upstairs.hom.app i.2).hom)

/-- Decode the actual selected fiber arrow through the existing Unit 7
complete-packet denotation. -/
def decodedPacketEquivalence
    (routeIso : anchor.coverLeft ≅ anchor.coverRight)
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    (anchor.leftPresentation i).Equivalence
      (anchor.rightPresentation i) :=
  fiberCompletePacketEquivalence field i.2.base
    (anchor.selectedFiberArrow routeIso i)

/-! ## Fixed cover-comparison witness types -/

/-- Cross-law data for the cover-route comparison fixed by the raw anchor. -/
abbrev CoverCrossLaw
    (i : formation.GlobalPacket × ConcreteDegreeZero q) : Prop :=
  let source := anchor.leftPresentation i
  let target := anchor.rightPresentation i
  letI := source.openDistribLattice
  letI := source.openBoundedOrder
  letI := target.openDistribLattice
  letI := target.openBoundedOrder
  PacketCrossLawData
    source.system target.system c k source.Open target.Open
    source.packet target.packet (anchor.coverCellwise i)

/-- Attachment comparison for the same fixed cover-route cellwise
comparison. -/
abbrev CoverAttachmentEquivalence
    (i : formation.GlobalPacket × ConcreteDegreeZero q) : Type _ :=
  PacketAttachmentDiagramEquivalence
    (anchor.leftPresentation i).attachment
    (anchor.rightPresentation i).attachment
    (anchor.coverCellwise i).state
    (anchor.coverCellwise i).literalPaths
    (anchor.coverCellwise i).dispositions
    (anchor.coverCellwise i).provenances

/-- Assemble the strong complete-packet equivalence from the fixed raw
cellwise comparison and successful cross-law/attachment witnesses. -/
def coverPacketEquivalence
    (i : formation.GlobalPacket × ConcreteDegreeZero q)
    (cross : anchor.CoverCrossLaw i)
    (attachment : anchor.CoverAttachmentEquivalence i) :
    (anchor.leftPresentation i).Equivalence
      (anchor.rightPresentation i) where
  cellwise := anchor.coverCellwise i
  cross := cross
  attachment := attachment

/-- Assemble the existing strong carrier-cover Beck--Chevalley certificate
on the two literal proarrows fixed at one actual component. -/
def carrierCoverBeckChevalley
    (i : formation.GlobalPacket × ConcreteDegreeZero q)
    (cross : anchor.CoverCrossLaw i)
    (attachment : anchor.CoverAttachmentEquivalence i)
    (leftCartesian :
      (anchor.leftProarrow i).diagram.carrier.thread.Cartesian)
    (rightCartesian :
      (anchor.rightProarrow i).diagram.carrier.thread.Cartesian) :
    CarrierCoverPacketBeckChevalley
      (anchor.leftPresentation i).system
      (anchor.rightPresentation i).system
      c k
      (anchor.leftPresentation i).Open
      (anchor.rightPresentation i).Open
      (anchor.leftPresentation i).packet
      (anchor.rightPresentation i).packet
      (anchor.leftProarrow i)
      (anchor.rightProarrow i) :=
  CarrierCoverPacketBeckChevalley.ofCompletePacketEquivalence
    (anchor.leftPresentation i).system
    (anchor.rightPresentation i).system
    c k
    (anchor.leftPresentation i).Open
    (anchor.rightPresentation i).Open
    (anchor.leftPresentation i).packet
    (anchor.rightPresentation i).packet
    (anchor.leftProarrow i)
    (anchor.rightProarrow i)
    (anchor.coverPacketEquivalence i cross attachment)
    leftCartesian rightCartesian

end SharedPacketCoverAnchor

/-! ## Successful shared boundary -/

set_option linter.checkUnivs false in
/-- Successful semantic certification of the canonical packet dependency
square.

The pointwise fields are products over the actual component type.  In
particular, no global packet component is chosen merely to form this record.
The exact shadow equality prevents later incidence and witness gates from
silently using a different attachment comparison. -/
structure SharedPacketCoverBeckChevalley
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D₀ : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D₀}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D₀}
    {c : D₀.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q}
    {field :
      FlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k}
    {LeftRowIndex : Type uRowLeft}
    {RightRowIndex : Type uRowRight}
    (anchor :
      SharedPacketCoverAnchor
        formation field LeftRowIndex RightRowIndex) where
  routeIso :
    anchor.coverLeft ≅ anchor.coverRight
  projectedPasting :
    anchor.leftProjection ≪≫
          Functor.isoWhiskerRight
            routeIso formation.descendedPacketToMarked ≪≫
        anchor.rightProjection =
      formation.packetDependencySquare
  cross :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      anchor.CoverCrossLaw i
  attachment :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      anchor.CoverAttachmentEquivalence i
  shadow_exact :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      (attachment i).shadow = anchor.shadow i
  leftCartesian :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      (anchor.leftProarrow i).diagram.carrier.thread.Cartesian
  rightCartesian :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      (anchor.rightProarrow i).diagram.carrier.thread.Cartesian
  decodeAgreement :
    ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
      CompletePacketRectangle
        (anchor.decodedPacketEquivalence routeIso i)
        (field.denotation.identity i.2.base
          (anchor.rightSelected i))
        (field.denotation.identity i.2.base
          (anchor.leftSelected i))
        (anchor.coverPacketEquivalence i
          (cross i) (attachment i))

namespace SharedPacketCoverBeckChevalley

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D₀ : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D₀}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D₀}
    {c : D₀.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q}
    {field :
      FlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k}
    {LeftRowIndex : Type uRowLeft}
    {RightRowIndex : Type uRowRight}
    {anchor :
      SharedPacketCoverAnchor
        formation field LeftRowIndex RightRowIndex}
    (certificate : SharedPacketCoverBeckChevalley anchor)

/-- The strong complete-packet comparison selected at one actual
component. -/
abbrev packetEquivalence
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :=
  anchor.coverPacketEquivalence i
    (certificate.cross i) (certificate.attachment i)

/-- The existing carrier-cover Beck--Chevalley certificate, now forced to
use the exact literal routes selected by the shared boundary. -/
def carrierCoverCertificate
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :=
  anchor.carrierCoverBeckChevalley i
    (certificate.cross i)
    (certificate.attachment i)
    (certificate.leftCartesian i)
    (certificate.rightCartesian i)

@[simp]
theorem carrierCoverCertificate_packetEquivalence
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    (certificate.carrierCoverCertificate i).packetEquivalence =
      certificate.packetEquivalence i :=
  rfl

@[simp]
theorem packetEquivalence_cellwise
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    (certificate.packetEquivalence i).cellwise =
      anchor.coverCellwise i :=
  rfl

@[simp]
theorem carrierCoverCertificate_shadow
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    (((certificate.carrierCoverCertificate i).packetEquivalence).attachment.shadow) =
      (certificate.attachment i).shadow :=
  rfl

theorem carrierCoverCertificate_shadow_exact
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    (((certificate.carrierCoverCertificate i).packetEquivalence).attachment.shadow) =
      anchor.shadow i :=
  certificate.shadow_exact i

/-! ## Derived exact attachment consequences -/

/-- Realization-incidence preservation follows from the attachment
comparison already carried by strong packet Beck--Chevalley. -/
def toRealizationIncidence
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    CarrierCoverRealizationIncidence
      (anchor.leftProarrow i)
      (anchor.rightProarrow i)
      (anchor.coverCellwise i).state
      (anchor.coverCellwise i).literalPaths
      (anchor.coverCellwise i).dispositions
      (anchor.coverCellwise i).provenances
      (anchor.shadow i) := by
  rw [← certificate.shadow_exact i]
  exact
    PacketAttachmentDiagramEquivalence.toCarrierCoverRealizationIncidence
      (anchor.leftProarrow i)
      (anchor.rightProarrow i)
      (anchor.coverCellwise i).state
      (anchor.coverCellwise i).literalPaths
      (anchor.coverCellwise i).dispositions
      (anchor.coverCellwise i).provenances
      (certificate.attachment i)

/-- Witness, receipt, provenance, and seam lifting follow from that same
exact attachment comparison. -/
def toWitnessLifting
    (i : formation.GlobalPacket × ConcreteDegreeZero q) :
    CarrierCoverWitnessLifting
      (anchor.leftProarrow i)
      (anchor.rightProarrow i)
      (anchor.coverCellwise i).state
      (anchor.coverCellwise i).literalPaths
      (anchor.coverCellwise i).dispositions
      (anchor.coverCellwise i).provenances
      (anchor.shadow i) := by
  rw [← certificate.shadow_exact i]
  exact
    PacketAttachmentDiagramEquivalence.toCarrierCoverWitnessLifting
      (anchor.leftProarrow i)
      (anchor.rightProarrow i)
      (anchor.coverCellwise i).state
      (anchor.coverCellwise i).literalPaths
      (anchor.coverCellwise i).dispositions
      (anchor.coverCellwise i).provenances
      (certificate.attachment i)

end SharedPacketCoverBeckChevalley

/-! ## Logical dependence of the diagnostic witnesses -/

/-- Pointwise realization-incidence witness family on the exact shared
boundary. -/
abbrev SharedPacketCoverRealizationIncidence
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D₀ : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D₀}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D₀}
    {c : D₀.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q}
    {field :
      FlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k}
    {LeftRowIndex : Type uRowLeft}
    {RightRowIndex : Type uRowRight}
    (anchor :
      SharedPacketCoverAnchor
        formation field LeftRowIndex RightRowIndex) :=
  ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
    CarrierCoverRealizationIncidence
      (anchor.leftProarrow i)
      (anchor.rightProarrow i)
      (anchor.coverCellwise i).state
      (anchor.coverCellwise i).literalPaths
      (anchor.coverCellwise i).dispositions
      (anchor.coverCellwise i).provenances
      (anchor.shadow i)

/-- Pointwise witness-lifting family on the exact shared boundary. -/
abbrev SharedPacketCoverWitnessLifting
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D₀ : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D₀}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D₀}
    {c : D₀.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q}
    {field :
      FlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k}
    {LeftRowIndex : Type uRowLeft}
    {RightRowIndex : Type uRowRight}
    (anchor :
      SharedPacketCoverAnchor
        formation field LeftRowIndex RightRowIndex) :=
  ∀ i : formation.GlobalPacket × ConcreteDegreeZero q,
    CarrierCoverWitnessLifting
      (anchor.leftProarrow i)
      (anchor.rightProarrow i)
      (anchor.coverCellwise i).state
      (anchor.coverCellwise i).literalPaths
      (anchor.coverCellwise i).dispositions
      (anchor.coverCellwise i).provenances
      (anchor.shadow i)

/-- On one exact shared boundary, strong packet Beck--Chevalley forces both
realization incidence and witness lifting.  The products remain inhabited
vacuously when there are no actual components. -/
theorem packetBeckChevalley_implies_incidence_and_witness
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow} B}
    {D₀ : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D₀}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D₀}
    {c : D₀.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {formation :
      ThreeRowCoverFormation.{
        u, u, u, uPacket, vPacket, u} q}
    {field :
      FlatPacketField.{
        u, vCandidate, vPacket,
        u, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k}
    {LeftRowIndex : Type uRowLeft}
    {RightRowIndex : Type uRowRight}
    {anchor :
      SharedPacketCoverAnchor
        formation field LeftRowIndex RightRowIndex} :
    Nonempty (SharedPacketCoverBeckChevalley anchor) →
      Nonempty (SharedPacketCoverRealizationIncidence anchor) ∧
        Nonempty (SharedPacketCoverWitnessLifting anchor) := by
  rintro ⟨certificate⟩
  exact
    ⟨⟨fun i => certificate.toRealizationIncidence i⟩,
      ⟨fun i => certificate.toWitnessLifting i⟩⟩

end VerificationKernel.Mechanics.Packet
