import VerificationKernel.Mechanics.Packet.CompletePacketPasting.AttachmentAndSquarePasting

/-!
# Complete-packet pasting: literal identity, agreement, and corrected squares

Cellwise and attachment identity laws (`CellwiseIdentityLaw`,
`AttachmentIdentityLaw`, `CompletePacketIdentityLaw`), map agreement,
certified composition, and five-edge corrected pasting squares.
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

/-! ## Literal identities and certified composition -/

/-- One actual complete-packet endomorphism acts literally as the identity
on every primitive packet cell. -/
structure CellwiseIdentityLaw
    (identity :
      CompletePacketEquivalence
        rawSystem rawSystem c k RawOpen RawOpen
        rawPacket rawPacket rawAttachment rawAttachment) : Prop where
  rawState :
    ∀ x, identity.cellwise.rawState x = x
  state :
    ∀ y, identity.cellwise.state y = y
  currentValues :
    ∀ value, identity.cellwise.currentValues value = value
  behavioral :
    ∀ f, identity.cellwise.behavioral f = f
  formula :
    ∀ f, identity.cellwise.formula f = f
  base :
    ∀ f, identity.cellwise.base f = f
  behavioralMarks :
    ∀ mark, identity.cellwise.behavioralMarks mark = mark
  formulaMarks :
    ∀ mark, identity.cellwise.formulaMarks mark = mark
  baseMarks :
    ∀ mark, identity.cellwise.baseMarks mark = mark
  observation :
    ∀ f, identity.cellwise.observation f = f
  selected :
    ∀ f, identity.cellwise.selected f = f
  future :
    ∀ f, identity.cellwise.future f = f
  seeds :
    ∀ seed, identity.cellwise.seeds seed = seed
  actions :
    ∀ action, identity.cellwise.actions action = action
  operationalOpens :
    ∀ U, identity.cellwise.operationalOpens U = U
  outcomeStrata :
    ∀ outcome, identity.cellwise.outcomeStrata outcome = outcome
  observationState :
    ∀ y, identity.cellwise.observationState.toEquiv y = y
  observationBasics :
    ∀ U, identity.cellwise.observationBasics U = U
  literalPaths :
    ∀ path, identity.cellwise.literalPaths path = path
  dispositions :
    ∀ disposition, identity.cellwise.dispositions disposition = disposition
  histories :
    ∀ (p : rawPacket.pathRecovery.LiteralName)
      (y : rawPacket.state.quotient.target.State c)
      (history : rawPacket.pathRecovery.History p y),
      HEq (identity.cellwise.histories p y history) history
  provenances :
    ∀ provenance, identity.cellwise.provenances provenance = provenance
  recoveries :
    ∀ recovery, identity.cellwise.recoveries recovery = recovery

/-- One actual complete-packet endomorphism acts literally as the identity
on every primitive F3 attachment map. -/
structure AttachmentIdentityLaw
    (identity :
      CompletePacketEquivalence
        rawSystem rawSystem c k RawOpen RawOpen
        rawPacket rawPacket rawAttachment rawAttachment) : Prop where
  shadowExternalCarriers :
    ∀ x, identity.attachment.shadow.externalCarriers x = x
  shadowIncidences :
    ∀ x, identity.attachment.shadow.incidences x = x
  shadowWitnesses :
    ∀ x, identity.attachment.shadow.witnesses x = x
  shadowReceipts :
    ∀ (w : rawAttachment.shadow.Witness)
      (receipt : rawAttachment.shadow.Receipt w),
      HEq (identity.attachment.shadow.receipts w receipt) receipt
  shadowSeamRows :
    ∀ row, identity.attachment.shadow.seamRows row = row
  xiRows :
    ∀ row, identity.attachment.shadow.xi.rows row = row
  xiEntries :
    ∀ entry, identity.attachment.shadow.xi.entries entry = entry
  sigmaRows :
    ∀ row, identity.attachment.shadow.sigma.rows row = row
  sigmaEntries :
    ∀ entry, identity.attachment.shadow.sigma.entries entry = entry
  omegaCarrierRows :
    ∀ row, identity.attachment.shadow.omegaCarrier.rows row = row
  omegaCarrierEntries :
    ∀ entry, identity.attachment.shadow.omegaCarrier.entries entry = entry
  omegaFaceRows :
    ∀ row, identity.attachment.shadow.omegaFace.rows row = row
  omegaFaceEntries :
    ∀ entry, identity.attachment.shadow.omegaFace.entries entry = entry
  carrierOldCarriers :
    ∀ x, identity.attachment.carrier.oldCarriers x = x
  carrierNewCarriers :
    ∀ x, identity.attachment.carrier.newCarriers x = x
  carrierOldQuotients :
    ∀ x, identity.attachment.carrier.oldQuotients x = x
  carrierNewQuotients :
    ∀ x, identity.attachment.carrier.newQuotients x = x
  carrierSelectedApices :
    ∀ x, identity.attachment.carrier.selectedApices x = x
  carrierThreadSources :
    ∀ x, identity.attachment.carrier.threadSources x = x
  carrierThreadTargets :
    ∀ x, identity.attachment.carrier.threadTargets x = x
  carrierThreadUpperApices :
    ∀ x, identity.attachment.carrier.threadUpperApices x = x
  carrierThreadLowerApices :
    ∀ x, identity.attachment.carrier.threadLowerApices x = x
  carrierThreadMiddleQuotients :
    ∀ x, identity.attachment.carrier.threadMiddleQuotients x = x
  carrierThreadDirectApices :
    ∀ x, identity.attachment.carrier.threadDirectApices x = x
  carrierThreadPullbackApices :
    ∀ x, identity.attachment.carrier.threadPullbackApices x = x
  receiptTags :
    ∀ tag, identity.attachment.receiptGraph.tags tag = tag
  receiptPayloads :
    ∀ (tag : rawAttachment.receiptGraph.nonlive.Tag)
      (payload : rawAttachment.receiptGraph.nonlive.Payload tag),
      HEq (identity.attachment.receiptGraph.payloads tag payload) payload
  receiptColors :
    ∀ color, identity.attachment.receiptGraph.colors color = color
  receiptCarriers :
    ∀ (color : rawAttachment.receiptGraph.Color)
      (x : rawAttachment.receiptGraph.Carrier color),
      HEq (identity.attachment.receiptGraph.carriers color x) x
  receiptSourceCarriers :
    ∀ x, identity.attachment.receiptGraph.sourceCarriers x = x
  receiptTargetCarriers :
    ∀ x, identity.attachment.receiptGraph.targetCarriers x = x
  receiptEndpoints :
    ∀ endpoint, identity.attachment.receiptGraph.endpoints endpoint = endpoint
  receiptFibers :
    ∀ (source : rawAttachment.receiptGraph.Color)
      (endpoint :
        VerificationKernel.Mechanics.Transport.Endpoint
          rawAttachment.receiptGraph.nonlive
          rawAttachment.receiptGraph.Color)
      (receipt :
        rawAttachment.receiptGraph.receiptAlgebra.Receipt
          source endpoint),
      HEq
        (identity.attachment.receiptGraph.receiptFibers
          source endpoint receipt)
        receipt
  receiptLiveFibers :
    ∀ (source target : rawAttachment.receiptGraph.Color)
      (receipt :
        rawAttachment.receiptGraph.receiptAlgebra.Receipt
          source (.live target)),
      HEq
        (identity.attachment.receiptGraph.liveReceiptFibers
          source target receipt)
        receipt
  receiptWitnesses :
    ∀ witness, identity.attachment.receiptGraph.witnesses witness = witness
  receiptLiveWitnesses :
    ∀ witness,
      identity.attachment.receiptGraph.liveWitnesses witness = witness
  receiptNonliveWitnesses :
    ∀ witness,
      identity.attachment.receiptGraph.nonliveWitnesses witness = witness
  receiptWitnessFibers :
    ∀ (w : rawAttachment.receiptGraph.graph.Witness)
      (receipt :
        rawAttachment.receiptGraph.receiptAlgebra.Receipt
          rawAttachment.receiptGraph.sourceColor
          (rawAttachment.receiptGraph.graph.endpoint w)),
      HEq (identity.attachment.receiptGraph.receipts w receipt) receipt
  receiptSourceIdentities :
    ∀ receipt,
      identity.attachment.receiptGraph.sourceIdentities receipt = receipt
  receiptLiveReceipts :
    ∀ (w : rawAttachment.receiptGraph.graph.LiveWitness)
      (receipt :
        rawAttachment.receiptGraph.receiptAlgebra.Receipt
          rawAttachment.receiptGraph.sourceColor
          (.live rawAttachment.receiptGraph.targetColor)),
      HEq (identity.attachment.receiptGraph.liveReceipts w receipt) receipt
  receiptTargetIdentities :
    ∀ receipt,
      identity.attachment.receiptGraph.targetIdentities receipt = receipt
  seamTags :
    ∀ tag, identity.attachment.seam.tags tag = tag
  seamPayloads :
    ∀ (tag : rawAttachment.seam.nonlive.Tag)
      (payload : rawAttachment.seam.nonlive.Payload tag),
      HEq (identity.attachment.seam.payloads tag payload) payload
  seamRequests :
    ∀ request, identity.attachment.seam.requests request = request
  seamOldLive :
    ∀ live, identity.attachment.seam.oldLive live = live
  seamNewLive :
    ∀ live, identity.attachment.seam.newLive live = live
  seamOldResults :
    ∀ result, identity.attachment.seam.oldResults result = result
  seamNewResults :
    ∀ result, identity.attachment.seam.newResults result = result
  seamReasons :
    ∀ reason, identity.attachment.seam.reasons reason = reason
  undefinedReason :
    ∀ (boundary :
      UndefinedSeamPastingBoundary
        (rawSystem := rawSystem)
        (closedSystem := rawSystem)
        (RawOpen := RawOpen)
        (ClosedOpen := RawOpen)
        (rawPacket := rawPacket)
        (closedPacket := rawPacket)
        (rawAttachment := rawAttachment)
        (closedAttachment := rawAttachment)
        identity identity identity identity),
      identity.attachment.seam.reasons boundary.rawReason =
        boundary.rawReason
  formedBoundaryAvailable :
    ∀
      (apex :
        VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
          uRawAttach, uRawAttach, uRawAttach, uRawAttach,
          uRawAttach, uRawAttach, uRawAttach, uRawAttach}
          rawAttachment.seam.comparison),
      rawAttachment.seam.formation = .formed apex →
      Nonempty
        (FormedApexPastingBoundary
          (rawSystem := rawSystem)
          (closedSystem := rawSystem)
          (RawOpen := RawOpen)
          (ClosedOpen := RawOpen)
          (rawPacket := rawPacket)
          (closedPacket := rawPacket)
          (rawAttachment := rawAttachment)
          (closedAttachment := rawAttachment)
          identity identity identity identity)
  formedApexRows :
    ∀ (boundary :
      FormedApexPastingBoundary
        (rawSystem := rawSystem)
        (closedSystem := rawSystem)
        (RawOpen := RawOpen)
        (ClosedOpen := RawOpen)
        (rawPacket := rawPacket)
        (closedPacket := rawPacket)
        (rawAttachment := rawAttachment)
        (closedAttachment := rawAttachment)
        identity identity identity identity)
      (row : boundary.rawApex.Row),
      boundary.rawEdge.rows row = row
  formedApexOldProvenances :
    ∀ (boundary :
      FormedApexPastingBoundary
        (rawSystem := rawSystem)
        (closedSystem := rawSystem)
        (RawOpen := RawOpen)
        (ClosedOpen := RawOpen)
        (rawPacket := rawPacket)
        (closedPacket := rawPacket)
        (rawAttachment := rawAttachment)
        (closedAttachment := rawAttachment)
        identity identity identity identity)
      (row : boundary.rawApex.Row)
      (provenance : boundary.rawApex.OldProvenance row),
      HEq (boundary.rawEdge.oldProvenances row provenance) provenance
  formedApexNewProvenances :
    ∀ (boundary :
      FormedApexPastingBoundary
        (rawSystem := rawSystem)
        (closedSystem := rawSystem)
        (RawOpen := RawOpen)
        (ClosedOpen := RawOpen)
        (rawPacket := rawPacket)
        (closedPacket := rawPacket)
        (rawAttachment := rawAttachment)
        (closedAttachment := rawAttachment)
        identity identity identity identity)
      (row : boundary.rawApex.Row)
      (provenance : boundary.rawApex.NewProvenance row),
      HEq (boundary.rawEdge.newProvenances row provenance) provenance

/-- An actual complete-packet endomorphism is a literal identity on both
the packet cells and every retained attachment map. -/
structure CompletePacketIdentityLaw
    (identity :
      CompletePacketEquivalence
        rawSystem rawSystem c k RawOpen RawOpen
        rawPacket rawPacket rawAttachment rawAttachment) : Prop where
  cellwise : CellwiseIdentityLaw identity
  attachment : AttachmentIdentityLaw identity

/-- Two actual complete-packet endomorphisms have the same primitive maps.

This avoids equality of the whole CPE records, which would compare
presentation-sensitive proof data.  The authored literal identity removes
the two harmless boundary identity edges from the direct square. -/
structure CompletePacketMapAgreement
    (identity first second :
      CompletePacketEquivalence
        rawSystem rawSystem c k RawOpen RawOpen
        rawPacket rawPacket rawAttachment rawAttachment) : Prop where
  identityLaw : CompletePacketIdentityLaw identity
  pasting :
    CompletePacketPastingSquare
      (rawSystem := rawSystem)
      (closedSystem := rawSystem)
      (RawOpen := RawOpen)
      (ClosedOpen := RawOpen)
      (rawPacket := rawPacket)
      (closedPacket := rawPacket)
      (rawAttachment := rawAttachment)
      (closedAttachment := rawAttachment)
      identity first second identity

/-- `composite` is the semantic two-edge composite of `first` followed by
`second`.

The certificate is a direct four-edge square against an authored literal
identity.  Consequently this declaration does not assume or define a
global composition operation on `CompletePacketEquivalence`. -/
structure CompletePacketCompositionLaw
    (identity first second composite :
      CompletePacketEquivalence
        rawSystem rawSystem c k RawOpen RawOpen
        rawPacket rawPacket rawAttachment rawAttachment) : Prop where
  identityLaw : CompletePacketIdentityLaw identity
  pasting :
    CompletePacketPastingSquare
      (rawSystem := rawSystem)
      (closedSystem := rawSystem)
      (RawOpen := RawOpen)
      (ClosedOpen := RawOpen)
      (rawPacket := rawPacket)
      (closedPacket := rawPacket)
      (rawAttachment := rawAttachment)
      (closedAttachment := rawAttachment)
      first second composite identity

/-- A five-edge corrected packet square.

`closedComposite` is not an unrelated packet value: `closedComposition`
certifies it componentwise as `closedVertical ; candidateCorrection`.
`pasting` then certifies the remaining four-edge equality.  The explicit
cellwise field prints the intended five-edge route without asking clients to
unfold that factorization. -/
structure CompletePacketCorrectedPastingSquare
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
    (closedVertical candidateCorrection closedIdentity closedComposite :
      CompletePacketEquivalence
        closedSystem closedSystem c k ClosedOpen ClosedOpen
        closedPacket closedPacket closedAttachment closedAttachment) : Prop where
  closedComposition :
    CompletePacketCompositionLaw
      (rawSystem := closedSystem)
      (RawOpen := ClosedOpen)
      (rawPacket := closedPacket)
      (rawAttachment := closedAttachment)
      closedIdentity closedVertical candidateCorrection closedComposite
  pasting :
    CompletePacketPastingSquare
      rawVertical closureTarget closureSource closedComposite
  cellwise :
    CellwiseCorrectedPastingLaw
      rawVertical closureTarget closureSource
      closedVertical candidateCorrection

end VerificationKernel.Mechanics.Packet
