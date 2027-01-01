import VerificationKernel.Mechanics.Packet.CompletePacketPasting.CellwisePasting

/-!
# Complete-packet pasting: seam pasting boundaries

Dependent formed-apex (`FormedApexPastingBoundary`) and undefined-seam
(`UndefinedSeamPastingBoundary`) boundary data exposing literal seam maps
across four-edge complete-packet squares.
-/

noncomputable section

universe uDoctrine uRawState uClosedState uScalar uRawOpen uClosedOpen uData uRawAttach uClosedAttach

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core

variable
  {D : OutcomeDoctrine.{uDoctrine}} {G : GeneratorRoster D} {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
  {rawSystem : DeterministicSystem.{uDoctrine, uRawState, uDoctrine} D G O}
  {closedSystem : DeterministicSystem.{uDoctrine, uClosedState, uDoctrine} D G O}
  {c : D.Color} {k : Type uScalar} [CommSemiring k]
  {RawOpen : Type uRawOpen} [DistribLattice RawOpen] [BoundedOrder RawOpen]
  {ClosedOpen : Type uClosedOpen} [DistribLattice ClosedOpen] [BoundedOrder ClosedOpen]
  {rawPacket : CompletePacket.{uDoctrine, uRawState, uScalar, uRawOpen, uData} rawSystem c k RawOpen}
  {closedPacket : CompletePacket.{uDoctrine, uClosedState, uScalar, uClosedOpen, uData} closedSystem c k ClosedOpen}
  {rawAttachment : PacketAttachmentDiagram.{uRawState, uData, uRawAttach}
    (rawPacket.state.quotient.target.State c) rawPacket.pathRecovery.LiteralName
    rawPacket.pathRecovery.Disposition rawPacket.pathRecovery.Provenance rawPacket.pathRecovery.realize}
  {closedAttachment : PacketAttachmentDiagram.{uClosedState, uData, uClosedAttach}
    (closedPacket.state.quotient.target.State c) closedPacket.pathRecovery.LiteralName
    closedPacket.pathRecovery.Disposition closedPacket.pathRecovery.Provenance closedPacket.pathRecovery.realize}

/-! ## Primitive attachment maps -/

/-- A formed-seam boundary exposing the four literal provenance-apex
equivalences carried by the four complete-packet edges.

The endpoint equalities record that the two supplied seam formations really
are the displayed formed constructors.  The subsequent `HEq` fields do not
manufacture a formed seam; they only expose the four apex maps already
carried by the supplied formation comparisons.

The explicit endpoint equalities are indispensable dependent indices:
heterogeneous equality of presentation or formation-comparison values alone
does not recover equality of their indices. -/
structure FormedApexPastingBoundary
    (rawVertical :
      CompletePacketEquivalence
        rawSystem rawSystem c k RawOpen RawOpen
        rawPacket rawPacket rawAttachment rawAttachment)
    (closureTarget :
      CompletePacketEquivalence
        rawSystem closedSystem c k RawOpen ClosedOpen
        rawPacket closedPacket rawAttachment closedAttachment)
    (closureSource :
      CompletePacketEquivalence
        rawSystem closedSystem c k RawOpen ClosedOpen
        rawPacket closedPacket rawAttachment closedAttachment)
    (closedVertical :
      CompletePacketEquivalence
        closedSystem closedSystem c k ClosedOpen ClosedOpen
        closedPacket closedPacket closedAttachment closedAttachment) where
  rawApex :
    VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
      uRawAttach, uRawAttach, uRawAttach, uRawAttach,
      uRawAttach, uRawAttach, uRawAttach, uRawAttach}
      rawAttachment.seam.comparison
  closedApex :
    VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
      uClosedAttach, uClosedAttach, uClosedAttach, uClosedAttach,
      uClosedAttach, uClosedAttach, uClosedAttach, uClosedAttach}
      closedAttachment.seam.comparison
  rawFormation_index :
    rawAttachment.seam.formation = .formed rawApex
  closedFormation_index :
    closedAttachment.seam.formation = .formed closedApex
  rawPresentation :
    FormedSeamShadowPresentation
      rawAttachment.shadow rawAttachment.seam rawApex
  closedPresentation :
    FormedSeamShadowPresentation
      closedAttachment.shadow closedAttachment.seam closedApex
  rawPresentation_agrees :
    HEq rawAttachment.seamPresentation
      (SeamFormationPresentation.formed rawApex rawPresentation)
  closedPresentation_agrees :
    HEq closedAttachment.seamPresentation
      (SeamFormationPresentation.formed closedApex closedPresentation)
  rawEdge :
    ProvenanceApexEquivalence
      rawAttachment.seam rawAttachment.seam rawApex rawApex
      rawVertical.attachment.seam.requests
      rawVertical.attachment.seam.oldResults
      rawVertical.attachment.seam.newResults
  targetEdge :
    ProvenanceApexEquivalence
      rawAttachment.seam closedAttachment.seam rawApex closedApex
      closureTarget.attachment.seam.requests
      closureTarget.attachment.seam.oldResults
      closureTarget.attachment.seam.newResults
  sourceEdge :
    ProvenanceApexEquivalence
      rawAttachment.seam closedAttachment.seam rawApex closedApex
      closureSource.attachment.seam.requests
      closureSource.attachment.seam.oldResults
      closureSource.attachment.seam.newResults
  closedEdge :
    ProvenanceApexEquivalence
      closedAttachment.seam closedAttachment.seam closedApex closedApex
      closedVertical.attachment.seam.requests
      closedVertical.attachment.seam.oldResults
      closedVertical.attachment.seam.newResults
  rawFormation :
    HEq rawVertical.attachment.seam.formation
      (SeamFormationEquivalence.formed
        (reasons := rawVertical.attachment.seam.reasons)
        rawApex rawApex rawEdge)
  targetFormation :
    HEq closureTarget.attachment.seam.formation
      (SeamFormationEquivalence.formed
        (reasons := closureTarget.attachment.seam.reasons)
        rawApex closedApex targetEdge)
  sourceFormation :
    HEq closureSource.attachment.seam.formation
      (SeamFormationEquivalence.formed
        (reasons := closureSource.attachment.seam.reasons)
        rawApex closedApex sourceEdge)
  closedFormation :
    HEq closedVertical.attachment.seam.formation
      (SeamFormationEquivalence.formed
        (reasons := closedVertical.attachment.seam.reasons)
        closedApex closedApex closedEdge)

/-- The corresponding explicit boundary for an undefined seam.

The endpoint presentation constructors and their emptiness witnesses are
retained.  The four edge formation comparisons are also identified with
their literal `undefined` constructors; the reason route itself is checked
by `AttachmentPastingLaw.seamReasons`. -/
structure UndefinedSeamPastingBoundary
    (rawVertical :
      CompletePacketEquivalence
        rawSystem rawSystem c k RawOpen RawOpen
        rawPacket rawPacket rawAttachment rawAttachment)
    (closureTarget :
      CompletePacketEquivalence
        rawSystem closedSystem c k RawOpen ClosedOpen
        rawPacket closedPacket rawAttachment closedAttachment)
    (closureSource :
      CompletePacketEquivalence
        rawSystem closedSystem c k RawOpen ClosedOpen
        rawPacket closedPacket rawAttachment closedAttachment)
    (closedVertical :
      CompletePacketEquivalence
        closedSystem closedSystem c k ClosedOpen ClosedOpen
        closedPacket closedPacket closedAttachment closedAttachment) where
  rawReason : rawAttachment.seam.Reason
  closedReason : closedAttachment.seam.Reason
  rawEmpty : IsEmpty rawAttachment.shadow.SeamRow
  closedEmpty : IsEmpty closedAttachment.shadow.SeamRow
  rawPresentation_agrees :
    HEq rawAttachment.seamPresentation
      (SeamFormationPresentation.undefined rawReason rawEmpty)
  closedPresentation_agrees :
    HEq closedAttachment.seamPresentation
      (SeamFormationPresentation.undefined closedReason closedEmpty)
  rawFormation :
    HEq rawVertical.attachment.seam.formation
      (SeamFormationEquivalence.undefined
        (requests := rawVertical.attachment.seam.requests)
        (oldResults := rawVertical.attachment.seam.oldResults)
        (newResults := rawVertical.attachment.seam.newResults)
        (reasons := rawVertical.attachment.seam.reasons)
        rawReason)
  targetFormation :
    HEq closureTarget.attachment.seam.formation
      (SeamFormationEquivalence.undefined
        (requests := closureTarget.attachment.seam.requests)
        (oldResults := closureTarget.attachment.seam.oldResults)
        (newResults := closureTarget.attachment.seam.newResults)
        (reasons := closureTarget.attachment.seam.reasons)
        rawReason)
  sourceFormation :
    HEq closureSource.attachment.seam.formation
      (SeamFormationEquivalence.undefined
        (requests := closureSource.attachment.seam.requests)
        (oldResults := closureSource.attachment.seam.oldResults)
        (newResults := closureSource.attachment.seam.newResults)
        (reasons := closureSource.attachment.seam.reasons)
        rawReason)
  closedFormation :
    HEq closedVertical.attachment.seam.formation
      (SeamFormationEquivalence.undefined
        (requests := closedVertical.attachment.seam.requests)
        (oldResults := closedVertical.attachment.seam.oldResults)
        (newResults := closedVertical.attachment.seam.newResults)
        (reasons := closedVertical.attachment.seam.reasons)
        closedReason)

end VerificationKernel.Mechanics.Packet
