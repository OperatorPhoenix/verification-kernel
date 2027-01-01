import VerificationKernel.Mechanics.Packet.CompletePacketPasting.SeamPastingBoundaries

/-!
# Complete-packet pasting: attachment pasting law and four-edge square

Full attachment-diagram route agreement (`AttachmentPastingLaw`) and the
combined strict four-edge `CompletePacketPastingSquare`.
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

/-- Direct agreement of the four-edge routes on every primitive equivalence
map retained by `PacketAttachmentDiagramEquivalence`.

The equations for dependent receipt, payload, carrier, and provenance
families use `HEq`.  Incidence, realization, formation, and packet-facing
commuting fields are already propositions on each complete edge.  In the
formed seam branch the only additional primitive maps are the apex row and
old/new provenance-family equivalences; `formedApex` compares those maps
conditionally on the four literal formation constructors. -/
structure AttachmentPastingLaw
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
        closedPacket closedPacket closedAttachment closedAttachment) : Prop where
  shadowExternalCarriers :
    rawVertical.attachment.shadow.externalCarriers.trans
        closureTarget.attachment.shadow.externalCarriers =
      closureSource.attachment.shadow.externalCarriers.trans
        closedVertical.attachment.shadow.externalCarriers
  shadowIncidences :
    rawVertical.attachment.shadow.incidences.trans
        closureTarget.attachment.shadow.incidences =
      closureSource.attachment.shadow.incidences.trans
        closedVertical.attachment.shadow.incidences
  shadowWitnesses :
    rawVertical.attachment.shadow.witnesses.trans
        closureTarget.attachment.shadow.witnesses =
      closureSource.attachment.shadow.witnesses.trans
        closedVertical.attachment.shadow.witnesses
  shadowReceipts :
    ∀ w : rawAttachment.shadow.Witness,
      HEq
        ((rawVertical.attachment.shadow.receipts w).trans
          (closureTarget.attachment.shadow.receipts
            (rawVertical.attachment.shadow.witnesses w)))
        ((closureSource.attachment.shadow.receipts w).trans
          (closedVertical.attachment.shadow.receipts
            (closureSource.attachment.shadow.witnesses w)))
  shadowSeamRows :
    rawVertical.attachment.shadow.seamRows.trans
        closureTarget.attachment.shadow.seamRows =
      closureSource.attachment.shadow.seamRows.trans
        closedVertical.attachment.shadow.seamRows
  xiRows :
    rawVertical.attachment.shadow.xi.rows.trans
        closureTarget.attachment.shadow.xi.rows =
      closureSource.attachment.shadow.xi.rows.trans
        closedVertical.attachment.shadow.xi.rows
  xiEntries :
    rawVertical.attachment.shadow.xi.entries.trans
        closureTarget.attachment.shadow.xi.entries =
      closureSource.attachment.shadow.xi.entries.trans
        closedVertical.attachment.shadow.xi.entries
  sigmaRows :
    rawVertical.attachment.shadow.sigma.rows.trans
        closureTarget.attachment.shadow.sigma.rows =
      closureSource.attachment.shadow.sigma.rows.trans
        closedVertical.attachment.shadow.sigma.rows
  sigmaEntries :
    rawVertical.attachment.shadow.sigma.entries.trans
        closureTarget.attachment.shadow.sigma.entries =
      closureSource.attachment.shadow.sigma.entries.trans
        closedVertical.attachment.shadow.sigma.entries
  omegaCarrierRows :
    rawVertical.attachment.shadow.omegaCarrier.rows.trans
        closureTarget.attachment.shadow.omegaCarrier.rows =
      closureSource.attachment.shadow.omegaCarrier.rows.trans
        closedVertical.attachment.shadow.omegaCarrier.rows
  omegaCarrierEntries :
    rawVertical.attachment.shadow.omegaCarrier.entries.trans
        closureTarget.attachment.shadow.omegaCarrier.entries =
      closureSource.attachment.shadow.omegaCarrier.entries.trans
        closedVertical.attachment.shadow.omegaCarrier.entries
  omegaFaceRows :
    rawVertical.attachment.shadow.omegaFace.rows.trans
        closureTarget.attachment.shadow.omegaFace.rows =
      closureSource.attachment.shadow.omegaFace.rows.trans
        closedVertical.attachment.shadow.omegaFace.rows
  omegaFaceEntries :
    rawVertical.attachment.shadow.omegaFace.entries.trans
        closureTarget.attachment.shadow.omegaFace.entries =
      closureSource.attachment.shadow.omegaFace.entries.trans
        closedVertical.attachment.shadow.omegaFace.entries
  carrierOldCarriers :
    rawVertical.attachment.carrier.oldCarriers.trans
        closureTarget.attachment.carrier.oldCarriers =
      closureSource.attachment.carrier.oldCarriers.trans
        closedVertical.attachment.carrier.oldCarriers
  carrierNewCarriers :
    rawVertical.attachment.carrier.newCarriers.trans
        closureTarget.attachment.carrier.newCarriers =
      closureSource.attachment.carrier.newCarriers.trans
        closedVertical.attachment.carrier.newCarriers
  carrierOldQuotients :
    rawVertical.attachment.carrier.oldQuotients.trans
        closureTarget.attachment.carrier.oldQuotients =
      closureSource.attachment.carrier.oldQuotients.trans
        closedVertical.attachment.carrier.oldQuotients
  carrierNewQuotients :
    rawVertical.attachment.carrier.newQuotients.trans
        closureTarget.attachment.carrier.newQuotients =
      closureSource.attachment.carrier.newQuotients.trans
        closedVertical.attachment.carrier.newQuotients
  carrierSelectedApices :
    rawVertical.attachment.carrier.selectedApices.trans
        closureTarget.attachment.carrier.selectedApices =
      closureSource.attachment.carrier.selectedApices.trans
        closedVertical.attachment.carrier.selectedApices
  carrierThreadSources :
    rawVertical.attachment.carrier.threadSources.trans
        closureTarget.attachment.carrier.threadSources =
      closureSource.attachment.carrier.threadSources.trans
        closedVertical.attachment.carrier.threadSources
  carrierThreadTargets :
    rawVertical.attachment.carrier.threadTargets.trans
        closureTarget.attachment.carrier.threadTargets =
      closureSource.attachment.carrier.threadTargets.trans
        closedVertical.attachment.carrier.threadTargets
  carrierThreadUpperApices :
    rawVertical.attachment.carrier.threadUpperApices.trans
        closureTarget.attachment.carrier.threadUpperApices =
      closureSource.attachment.carrier.threadUpperApices.trans
        closedVertical.attachment.carrier.threadUpperApices
  carrierThreadLowerApices :
    rawVertical.attachment.carrier.threadLowerApices.trans
        closureTarget.attachment.carrier.threadLowerApices =
      closureSource.attachment.carrier.threadLowerApices.trans
        closedVertical.attachment.carrier.threadLowerApices
  carrierThreadMiddleQuotients :
    rawVertical.attachment.carrier.threadMiddleQuotients.trans
        closureTarget.attachment.carrier.threadMiddleQuotients =
      closureSource.attachment.carrier.threadMiddleQuotients.trans
        closedVertical.attachment.carrier.threadMiddleQuotients
  carrierThreadDirectApices :
    rawVertical.attachment.carrier.threadDirectApices.trans
        closureTarget.attachment.carrier.threadDirectApices =
      closureSource.attachment.carrier.threadDirectApices.trans
        closedVertical.attachment.carrier.threadDirectApices
  carrierThreadPullbackApices :
    rawVertical.attachment.carrier.threadPullbackApices.trans
        closureTarget.attachment.carrier.threadPullbackApices =
      closureSource.attachment.carrier.threadPullbackApices.trans
        closedVertical.attachment.carrier.threadPullbackApices
  receiptTags :
    rawVertical.attachment.receiptGraph.tags.trans
        closureTarget.attachment.receiptGraph.tags =
      closureSource.attachment.receiptGraph.tags.trans
        closedVertical.attachment.receiptGraph.tags
  receiptPayloads :
    ∀ tag : rawAttachment.receiptGraph.nonlive.Tag,
      HEq
        ((rawVertical.attachment.receiptGraph.payloads tag).trans
          (closureTarget.attachment.receiptGraph.payloads
            (rawVertical.attachment.receiptGraph.tags tag)))
        ((closureSource.attachment.receiptGraph.payloads tag).trans
          (closedVertical.attachment.receiptGraph.payloads
            (closureSource.attachment.receiptGraph.tags tag)))
  receiptColors :
    rawVertical.attachment.receiptGraph.colors.trans
        closureTarget.attachment.receiptGraph.colors =
      closureSource.attachment.receiptGraph.colors.trans
        closedVertical.attachment.receiptGraph.colors
  receiptCarriers :
    ∀ color : rawAttachment.receiptGraph.Color,
      HEq
        ((rawVertical.attachment.receiptGraph.carriers color).trans
          (closureTarget.attachment.receiptGraph.carriers
            (rawVertical.attachment.receiptGraph.colors color)))
        ((closureSource.attachment.receiptGraph.carriers color).trans
          (closedVertical.attachment.receiptGraph.carriers
            (closureSource.attachment.receiptGraph.colors color)))
  receiptSourceCarriers :
    rawVertical.attachment.receiptGraph.sourceCarriers.trans
        closureTarget.attachment.receiptGraph.sourceCarriers =
      closureSource.attachment.receiptGraph.sourceCarriers.trans
        closedVertical.attachment.receiptGraph.sourceCarriers
  receiptTargetCarriers :
    rawVertical.attachment.receiptGraph.targetCarriers.trans
        closureTarget.attachment.receiptGraph.targetCarriers =
      closureSource.attachment.receiptGraph.targetCarriers.trans
        closedVertical.attachment.receiptGraph.targetCarriers
  receiptEndpoints :
    rawVertical.attachment.receiptGraph.endpoints.trans
        closureTarget.attachment.receiptGraph.endpoints =
      closureSource.attachment.receiptGraph.endpoints.trans
        closedVertical.attachment.receiptGraph.endpoints
  receiptFibers :
    ∀ (source : rawAttachment.receiptGraph.Color)
      (endpoint :
        VerificationKernel.Mechanics.Transport.Endpoint
          rawAttachment.receiptGraph.nonlive
          rawAttachment.receiptGraph.Color),
      HEq
        ((rawVertical.attachment.receiptGraph.receiptFibers
            source endpoint).trans
          (closureTarget.attachment.receiptGraph.receiptFibers
            (rawVertical.attachment.receiptGraph.colors source)
            (rawVertical.attachment.receiptGraph.endpoints endpoint)))
        ((closureSource.attachment.receiptGraph.receiptFibers
            source endpoint).trans
          (closedVertical.attachment.receiptGraph.receiptFibers
            (closureSource.attachment.receiptGraph.colors source)
            (closureSource.attachment.receiptGraph.endpoints endpoint)))
  receiptLiveFibers :
    ∀ source target : rawAttachment.receiptGraph.Color,
      HEq
        ((rawVertical.attachment.receiptGraph.liveReceiptFibers
            source target).trans
          (closureTarget.attachment.receiptGraph.liveReceiptFibers
            (rawVertical.attachment.receiptGraph.colors source)
            (rawVertical.attachment.receiptGraph.colors target)))
        ((closureSource.attachment.receiptGraph.liveReceiptFibers
            source target).trans
          (closedVertical.attachment.receiptGraph.liveReceiptFibers
            (closureSource.attachment.receiptGraph.colors source)
            (closureSource.attachment.receiptGraph.colors target)))
  receiptWitnesses :
    rawVertical.attachment.receiptGraph.witnesses.trans
        closureTarget.attachment.receiptGraph.witnesses =
      closureSource.attachment.receiptGraph.witnesses.trans
        closedVertical.attachment.receiptGraph.witnesses
  receiptLiveWitnesses :
    rawVertical.attachment.receiptGraph.liveWitnesses.trans
        closureTarget.attachment.receiptGraph.liveWitnesses =
      closureSource.attachment.receiptGraph.liveWitnesses.trans
        closedVertical.attachment.receiptGraph.liveWitnesses
  receiptNonliveWitnesses :
    rawVertical.attachment.receiptGraph.nonliveWitnesses.trans
        closureTarget.attachment.receiptGraph.nonliveWitnesses =
      closureSource.attachment.receiptGraph.nonliveWitnesses.trans
        closedVertical.attachment.receiptGraph.nonliveWitnesses
  receiptWitnessFibers :
    ∀ w : rawAttachment.receiptGraph.graph.Witness,
      HEq
        ((rawVertical.attachment.receiptGraph.receipts w).trans
          (closureTarget.attachment.receiptGraph.receipts
            (rawVertical.attachment.receiptGraph.witnesses w)))
        ((closureSource.attachment.receiptGraph.receipts w).trans
          (closedVertical.attachment.receiptGraph.receipts
            (closureSource.attachment.receiptGraph.witnesses w)))
  receiptSourceIdentities :
    rawVertical.attachment.receiptGraph.sourceIdentities.trans
        closureTarget.attachment.receiptGraph.sourceIdentities =
      closureSource.attachment.receiptGraph.sourceIdentities.trans
        closedVertical.attachment.receiptGraph.sourceIdentities
  receiptLiveReceipts :
    ∀ w : rawAttachment.receiptGraph.graph.LiveWitness,
      HEq
        ((rawVertical.attachment.receiptGraph.liveReceipts w).trans
          (closureTarget.attachment.receiptGraph.liveReceipts
            (rawVertical.attachment.receiptGraph.liveWitnesses w)))
        ((closureSource.attachment.receiptGraph.liveReceipts w).trans
          (closedVertical.attachment.receiptGraph.liveReceipts
            (closureSource.attachment.receiptGraph.liveWitnesses w)))
  receiptTargetIdentities :
    rawVertical.attachment.receiptGraph.targetIdentities.trans
        closureTarget.attachment.receiptGraph.targetIdentities =
      closureSource.attachment.receiptGraph.targetIdentities.trans
        closedVertical.attachment.receiptGraph.targetIdentities
  seamTags :
    rawVertical.attachment.seam.tags.trans
        closureTarget.attachment.seam.tags =
      closureSource.attachment.seam.tags.trans
        closedVertical.attachment.seam.tags
  seamPayloads :
    ∀ tag : rawAttachment.seam.nonlive.Tag,
      HEq
        ((rawVertical.attachment.seam.payloads tag).trans
          (closureTarget.attachment.seam.payloads
            (rawVertical.attachment.seam.tags tag)))
        ((closureSource.attachment.seam.payloads tag).trans
          (closedVertical.attachment.seam.payloads
            (closureSource.attachment.seam.tags tag)))
  seamRequests :
    rawVertical.attachment.seam.requests.trans
        closureTarget.attachment.seam.requests =
      closureSource.attachment.seam.requests.trans
        closedVertical.attachment.seam.requests
  seamOldLive :
    rawVertical.attachment.seam.oldLive.trans
        closureTarget.attachment.seam.oldLive =
      closureSource.attachment.seam.oldLive.trans
        closedVertical.attachment.seam.oldLive
  seamNewLive :
    rawVertical.attachment.seam.newLive.trans
        closureTarget.attachment.seam.newLive =
      closureSource.attachment.seam.newLive.trans
        closedVertical.attachment.seam.newLive
  seamOldResults :
    rawVertical.attachment.seam.oldResults.trans
        closureTarget.attachment.seam.oldResults =
      closureSource.attachment.seam.oldResults.trans
        closedVertical.attachment.seam.oldResults
  seamNewResults :
    rawVertical.attachment.seam.newResults.trans
        closureTarget.attachment.seam.newResults =
      closureSource.attachment.seam.newResults.trans
        closedVertical.attachment.seam.newResults
  seamReasons :
    rawVertical.attachment.seam.reasons.trans
        closureTarget.attachment.seam.reasons =
      closureSource.attachment.seam.reasons.trans
        closedVertical.attachment.seam.reasons
  undefinedReason :
    ∀ boundary :
      UndefinedSeamPastingBoundary
        rawVertical closureTarget closureSource closedVertical,
      closureTarget.attachment.seam.reasons
          (rawVertical.attachment.seam.reasons boundary.rawReason) =
        closedVertical.attachment.seam.reasons
          (closureSource.attachment.seam.reasons boundary.rawReason)
  formedBoundaryAvailable :
    ∀
      (rawApex :
        VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
          uRawAttach, uRawAttach, uRawAttach, uRawAttach,
          uRawAttach, uRawAttach, uRawAttach, uRawAttach}
          rawAttachment.seam.comparison)
      (closedApex :
        VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
          uClosedAttach, uClosedAttach, uClosedAttach, uClosedAttach,
          uClosedAttach, uClosedAttach, uClosedAttach, uClosedAttach}
          closedAttachment.seam.comparison),
      rawAttachment.seam.formation = .formed rawApex →
      closedAttachment.seam.formation = .formed closedApex →
      Nonempty
        (FormedApexPastingBoundary
          rawVertical closureTarget closureSource closedVertical)
  formedApexRows :
    ∀ boundary :
      FormedApexPastingBoundary
        rawVertical closureTarget closureSource closedVertical,
      boundary.rawEdge.rows.trans boundary.targetEdge.rows =
        boundary.sourceEdge.rows.trans boundary.closedEdge.rows
  formedApexOldProvenances :
    ∀ (boundary :
      FormedApexPastingBoundary
        rawVertical closureTarget closureSource closedVertical)
      (row : boundary.rawApex.Row),
      HEq
        ((boundary.rawEdge.oldProvenances row).trans
          (boundary.targetEdge.oldProvenances
            (boundary.rawEdge.rows row)))
        ((boundary.sourceEdge.oldProvenances row).trans
          (boundary.closedEdge.oldProvenances
            (boundary.sourceEdge.rows row)))
  formedApexNewProvenances :
    ∀ (boundary :
      FormedApexPastingBoundary
        rawVertical closureTarget closureSource closedVertical)
      (row : boundary.rawApex.Row),
      HEq
        ((boundary.rawEdge.newProvenances row).trans
          (boundary.targetEdge.newProvenances
            (boundary.rawEdge.rows row)))
        ((boundary.sourceEdge.newProvenances row).trans
          (boundary.closedEdge.newProvenances
            (boundary.sourceEdge.rows row)))

/-! ## Complete four-edge square -/

/-- A strict four-edge square of actual complete-packet equivalences.

There is no free-standing composition operation hidden in this structure.
The two route laws are the literal componentwise equations above. -/
structure CompletePacketPastingSquare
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
        closedPacket closedPacket closedAttachment closedAttachment) : Prop where
  cellwise :
    CellwisePastingLaw
      rawVertical closureTarget closureSource closedVertical
  attachment :
    AttachmentPastingLaw
      rawVertical closureTarget closureSource closedVertical

end VerificationKernel.Mechanics.Packet
