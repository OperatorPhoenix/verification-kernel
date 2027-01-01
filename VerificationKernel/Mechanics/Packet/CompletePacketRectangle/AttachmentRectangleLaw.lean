import VerificationKernel.Mechanics.Packet.CompletePacketRectangle.SeamRectangleBoundaries

/-!
# Complete-packet rectangle: attachment rectangle law

Four-corner route agreement on every primitive map retained by the F3
attachment diagrams (`AttachmentPacketRectangleLaw`).
-/

noncomputable section

universe uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core

variable
  {D : OutcomeDoctrine.{uDoctrine}} {G : GeneratorRoster D} {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
  {c : D.Color} {k : Type uScalar} [CommSemiring k]
  {A B C D' : CompletePacketPresentation.{uDoctrine, uState, uScalar, uOpen, uData, uAttach} (G := G) (O := O) c k}

/-- Direct agreement of the two four-corner routes on every primitive map
retained by the F3 attachment diagrams.

Dependent receipt, payload, carrier, and provenance families use `HEq`.
Undefined and formed seam boundaries remain separate.  The availability
fields make both conditional branches nonvacuous whenever the four endpoint
formation constructors have actually been supplied.
-/
structure AttachmentPacketRectangleLaw
    (top : A.Equivalence B)
    (right : B.Equivalence D')
    (left : A.Equivalence C)
    (bottom : C.Equivalence D') : Prop where
  shadowExternalCarriers :
    top.attachment.shadow.externalCarriers.trans
        right.attachment.shadow.externalCarriers =
      left.attachment.shadow.externalCarriers.trans
        bottom.attachment.shadow.externalCarriers
  shadowIncidences :
    top.attachment.shadow.incidences.trans
        right.attachment.shadow.incidences =
      left.attachment.shadow.incidences.trans
        bottom.attachment.shadow.incidences
  shadowWitnesses :
    top.attachment.shadow.witnesses.trans
        right.attachment.shadow.witnesses =
      left.attachment.shadow.witnesses.trans
        bottom.attachment.shadow.witnesses
  shadowReceipts :
    ∀ w : A.attachment.shadow.Witness,
      HEq
        ((top.attachment.shadow.receipts w).trans
          (right.attachment.shadow.receipts
            (top.attachment.shadow.witnesses w)))
        ((left.attachment.shadow.receipts w).trans
          (bottom.attachment.shadow.receipts
            (left.attachment.shadow.witnesses w)))
  shadowSeamRows :
    top.attachment.shadow.seamRows.trans
        right.attachment.shadow.seamRows =
      left.attachment.shadow.seamRows.trans
        bottom.attachment.shadow.seamRows
  xiRows :
    top.attachment.shadow.xi.rows.trans
        right.attachment.shadow.xi.rows =
      left.attachment.shadow.xi.rows.trans
        bottom.attachment.shadow.xi.rows
  xiEntries :
    top.attachment.shadow.xi.entries.trans
        right.attachment.shadow.xi.entries =
      left.attachment.shadow.xi.entries.trans
        bottom.attachment.shadow.xi.entries
  sigmaRows :
    top.attachment.shadow.sigma.rows.trans
        right.attachment.shadow.sigma.rows =
      left.attachment.shadow.sigma.rows.trans
        bottom.attachment.shadow.sigma.rows
  sigmaEntries :
    top.attachment.shadow.sigma.entries.trans
        right.attachment.shadow.sigma.entries =
      left.attachment.shadow.sigma.entries.trans
        bottom.attachment.shadow.sigma.entries
  omegaCarrierRows :
    top.attachment.shadow.omegaCarrier.rows.trans
        right.attachment.shadow.omegaCarrier.rows =
      left.attachment.shadow.omegaCarrier.rows.trans
        bottom.attachment.shadow.omegaCarrier.rows
  omegaCarrierEntries :
    top.attachment.shadow.omegaCarrier.entries.trans
        right.attachment.shadow.omegaCarrier.entries =
      left.attachment.shadow.omegaCarrier.entries.trans
        bottom.attachment.shadow.omegaCarrier.entries
  omegaFaceRows :
    top.attachment.shadow.omegaFace.rows.trans
        right.attachment.shadow.omegaFace.rows =
      left.attachment.shadow.omegaFace.rows.trans
        bottom.attachment.shadow.omegaFace.rows
  omegaFaceEntries :
    top.attachment.shadow.omegaFace.entries.trans
        right.attachment.shadow.omegaFace.entries =
      left.attachment.shadow.omegaFace.entries.trans
        bottom.attachment.shadow.omegaFace.entries
  carrierOldCarriers :
    top.attachment.carrier.oldCarriers.trans
        right.attachment.carrier.oldCarriers =
      left.attachment.carrier.oldCarriers.trans
        bottom.attachment.carrier.oldCarriers
  carrierNewCarriers :
    top.attachment.carrier.newCarriers.trans
        right.attachment.carrier.newCarriers =
      left.attachment.carrier.newCarriers.trans
        bottom.attachment.carrier.newCarriers
  carrierOldQuotients :
    top.attachment.carrier.oldQuotients.trans
        right.attachment.carrier.oldQuotients =
      left.attachment.carrier.oldQuotients.trans
        bottom.attachment.carrier.oldQuotients
  carrierNewQuotients :
    top.attachment.carrier.newQuotients.trans
        right.attachment.carrier.newQuotients =
      left.attachment.carrier.newQuotients.trans
        bottom.attachment.carrier.newQuotients
  carrierSelectedApices :
    top.attachment.carrier.selectedApices.trans
        right.attachment.carrier.selectedApices =
      left.attachment.carrier.selectedApices.trans
        bottom.attachment.carrier.selectedApices
  carrierThreadSources :
    top.attachment.carrier.threadSources.trans
        right.attachment.carrier.threadSources =
      left.attachment.carrier.threadSources.trans
        bottom.attachment.carrier.threadSources
  carrierThreadTargets :
    top.attachment.carrier.threadTargets.trans
        right.attachment.carrier.threadTargets =
      left.attachment.carrier.threadTargets.trans
        bottom.attachment.carrier.threadTargets
  carrierThreadUpperApices :
    top.attachment.carrier.threadUpperApices.trans
        right.attachment.carrier.threadUpperApices =
      left.attachment.carrier.threadUpperApices.trans
        bottom.attachment.carrier.threadUpperApices
  carrierThreadLowerApices :
    top.attachment.carrier.threadLowerApices.trans
        right.attachment.carrier.threadLowerApices =
      left.attachment.carrier.threadLowerApices.trans
        bottom.attachment.carrier.threadLowerApices
  carrierThreadMiddleQuotients :
    top.attachment.carrier.threadMiddleQuotients.trans
        right.attachment.carrier.threadMiddleQuotients =
      left.attachment.carrier.threadMiddleQuotients.trans
        bottom.attachment.carrier.threadMiddleQuotients
  carrierThreadDirectApices :
    top.attachment.carrier.threadDirectApices.trans
        right.attachment.carrier.threadDirectApices =
      left.attachment.carrier.threadDirectApices.trans
        bottom.attachment.carrier.threadDirectApices
  carrierThreadPullbackApices :
    top.attachment.carrier.threadPullbackApices.trans
        right.attachment.carrier.threadPullbackApices =
      left.attachment.carrier.threadPullbackApices.trans
        bottom.attachment.carrier.threadPullbackApices
  receiptTags :
    top.attachment.receiptGraph.tags.trans
        right.attachment.receiptGraph.tags =
      left.attachment.receiptGraph.tags.trans
        bottom.attachment.receiptGraph.tags
  receiptPayloads :
    ∀ tag : A.attachment.receiptGraph.nonlive.Tag,
      HEq
        ((top.attachment.receiptGraph.payloads tag).trans
          (right.attachment.receiptGraph.payloads
            (top.attachment.receiptGraph.tags tag)))
        ((left.attachment.receiptGraph.payloads tag).trans
          (bottom.attachment.receiptGraph.payloads
            (left.attachment.receiptGraph.tags tag)))
  receiptColors :
    top.attachment.receiptGraph.colors.trans
        right.attachment.receiptGraph.colors =
      left.attachment.receiptGraph.colors.trans
        bottom.attachment.receiptGraph.colors
  receiptCarriers :
    ∀ color : A.attachment.receiptGraph.Color,
      HEq
        ((top.attachment.receiptGraph.carriers color).trans
          (right.attachment.receiptGraph.carriers
            (top.attachment.receiptGraph.colors color)))
        ((left.attachment.receiptGraph.carriers color).trans
          (bottom.attachment.receiptGraph.carriers
            (left.attachment.receiptGraph.colors color)))
  receiptSourceCarriers :
    top.attachment.receiptGraph.sourceCarriers.trans
        right.attachment.receiptGraph.sourceCarriers =
      left.attachment.receiptGraph.sourceCarriers.trans
        bottom.attachment.receiptGraph.sourceCarriers
  receiptTargetCarriers :
    top.attachment.receiptGraph.targetCarriers.trans
        right.attachment.receiptGraph.targetCarriers =
      left.attachment.receiptGraph.targetCarriers.trans
        bottom.attachment.receiptGraph.targetCarriers
  receiptEndpoints :
    top.attachment.receiptGraph.endpoints.trans
        right.attachment.receiptGraph.endpoints =
      left.attachment.receiptGraph.endpoints.trans
        bottom.attachment.receiptGraph.endpoints
  receiptFibers :
    ∀ (source : A.attachment.receiptGraph.Color)
      (endpoint :
        VerificationKernel.Mechanics.Transport.Endpoint
          A.attachment.receiptGraph.nonlive
          A.attachment.receiptGraph.Color),
      HEq
        ((top.attachment.receiptGraph.receiptFibers
            source endpoint).trans
          (right.attachment.receiptGraph.receiptFibers
            (top.attachment.receiptGraph.colors source)
            (top.attachment.receiptGraph.endpoints endpoint)))
        ((left.attachment.receiptGraph.receiptFibers
            source endpoint).trans
          (bottom.attachment.receiptGraph.receiptFibers
            (left.attachment.receiptGraph.colors source)
            (left.attachment.receiptGraph.endpoints endpoint)))
  receiptLiveFibers :
    ∀ source target : A.attachment.receiptGraph.Color,
      HEq
        ((top.attachment.receiptGraph.liveReceiptFibers
            source target).trans
          (right.attachment.receiptGraph.liveReceiptFibers
            (top.attachment.receiptGraph.colors source)
            (top.attachment.receiptGraph.colors target)))
        ((left.attachment.receiptGraph.liveReceiptFibers
            source target).trans
          (bottom.attachment.receiptGraph.liveReceiptFibers
            (left.attachment.receiptGraph.colors source)
            (left.attachment.receiptGraph.colors target)))
  receiptWitnesses :
    top.attachment.receiptGraph.witnesses.trans
        right.attachment.receiptGraph.witnesses =
      left.attachment.receiptGraph.witnesses.trans
        bottom.attachment.receiptGraph.witnesses
  receiptLiveWitnesses :
    top.attachment.receiptGraph.liveWitnesses.trans
        right.attachment.receiptGraph.liveWitnesses =
      left.attachment.receiptGraph.liveWitnesses.trans
        bottom.attachment.receiptGraph.liveWitnesses
  receiptNonliveWitnesses :
    top.attachment.receiptGraph.nonliveWitnesses.trans
        right.attachment.receiptGraph.nonliveWitnesses =
      left.attachment.receiptGraph.nonliveWitnesses.trans
        bottom.attachment.receiptGraph.nonliveWitnesses
  receiptWitnessFibers :
    ∀ w : A.attachment.receiptGraph.graph.Witness,
      HEq
        ((top.attachment.receiptGraph.receipts w).trans
          (right.attachment.receiptGraph.receipts
            (top.attachment.receiptGraph.witnesses w)))
        ((left.attachment.receiptGraph.receipts w).trans
          (bottom.attachment.receiptGraph.receipts
            (left.attachment.receiptGraph.witnesses w)))
  receiptSourceIdentities :
    top.attachment.receiptGraph.sourceIdentities.trans
        right.attachment.receiptGraph.sourceIdentities =
      left.attachment.receiptGraph.sourceIdentities.trans
        bottom.attachment.receiptGraph.sourceIdentities
  receiptLiveReceipts :
    ∀ w : A.attachment.receiptGraph.graph.LiveWitness,
      HEq
        ((top.attachment.receiptGraph.liveReceipts w).trans
          (right.attachment.receiptGraph.liveReceipts
            (top.attachment.receiptGraph.liveWitnesses w)))
        ((left.attachment.receiptGraph.liveReceipts w).trans
          (bottom.attachment.receiptGraph.liveReceipts
            (left.attachment.receiptGraph.liveWitnesses w)))
  receiptTargetIdentities :
    top.attachment.receiptGraph.targetIdentities.trans
        right.attachment.receiptGraph.targetIdentities =
      left.attachment.receiptGraph.targetIdentities.trans
        bottom.attachment.receiptGraph.targetIdentities
  seamTags :
    top.attachment.seam.tags.trans right.attachment.seam.tags =
      left.attachment.seam.tags.trans bottom.attachment.seam.tags
  seamPayloads :
    ∀ tag : A.attachment.seam.nonlive.Tag,
      HEq
        ((top.attachment.seam.payloads tag).trans
          (right.attachment.seam.payloads
            (top.attachment.seam.tags tag)))
        ((left.attachment.seam.payloads tag).trans
          (bottom.attachment.seam.payloads
            (left.attachment.seam.tags tag)))
  seamRequests :
    top.attachment.seam.requests.trans
        right.attachment.seam.requests =
      left.attachment.seam.requests.trans
        bottom.attachment.seam.requests
  seamOldLive :
    top.attachment.seam.oldLive.trans right.attachment.seam.oldLive =
      left.attachment.seam.oldLive.trans bottom.attachment.seam.oldLive
  seamNewLive :
    top.attachment.seam.newLive.trans right.attachment.seam.newLive =
      left.attachment.seam.newLive.trans bottom.attachment.seam.newLive
  seamOldResults :
    top.attachment.seam.oldResults.trans
        right.attachment.seam.oldResults =
      left.attachment.seam.oldResults.trans
        bottom.attachment.seam.oldResults
  seamNewResults :
    top.attachment.seam.newResults.trans
        right.attachment.seam.newResults =
      left.attachment.seam.newResults.trans
        bottom.attachment.seam.newResults
  seamReasons :
    top.attachment.seam.reasons.trans right.attachment.seam.reasons =
      left.attachment.seam.reasons.trans bottom.attachment.seam.reasons
  undefinedBoundaryAvailable :
    ∀
      (reasonA : A.attachment.seam.Reason)
      (reasonB : B.attachment.seam.Reason)
      (reasonC : C.attachment.seam.Reason)
      (reasonD : D'.attachment.seam.Reason),
      A.attachment.seam.formation = .undefined reasonA →
      B.attachment.seam.formation = .undefined reasonB →
      C.attachment.seam.formation = .undefined reasonC →
      D'.attachment.seam.formation = .undefined reasonD →
      Nonempty
        (UndefinedSeamPacketRectangleBoundary top right left bottom)
  undefinedReason :
    ∀ boundary :
      UndefinedSeamPacketRectangleBoundary top right left bottom,
      right.attachment.seam.reasons
          (top.attachment.seam.reasons boundary.reasonA) =
        bottom.attachment.seam.reasons
          (left.attachment.seam.reasons boundary.reasonA)
  formedBoundaryAvailable :
    ∀
      (apexA : A.SeamApex)
      (apexB : B.SeamApex)
      (apexC : C.SeamApex)
      (apexD : D'.SeamApex),
      A.attachment.seam.formation = .formed apexA →
      B.attachment.seam.formation = .formed apexB →
      C.attachment.seam.formation = .formed apexC →
      D'.attachment.seam.formation = .formed apexD →
      Nonempty
        (FormedApexPacketRectangleBoundary top right left bottom)
  formedApexRows :
    ∀ boundary :
      FormedApexPacketRectangleBoundary top right left bottom,
      boundary.topEdge.rows.trans boundary.rightEdge.rows =
        boundary.leftEdge.rows.trans boundary.bottomEdge.rows
  formedApexOldProvenances :
    ∀ (boundary :
      FormedApexPacketRectangleBoundary top right left bottom)
      (row : boundary.apexA.Row),
      HEq
        ((boundary.topEdge.oldProvenances row).trans
          (boundary.rightEdge.oldProvenances
            (boundary.topEdge.rows row)))
        ((boundary.leftEdge.oldProvenances row).trans
          (boundary.bottomEdge.oldProvenances
            (boundary.leftEdge.rows row)))
  formedApexNewProvenances :
    ∀ (boundary :
      FormedApexPacketRectangleBoundary top right left bottom)
      (row : boundary.apexA.Row),
      HEq
        ((boundary.topEdge.newProvenances row).trans
          (boundary.rightEdge.newProvenances
            (boundary.topEdge.rows row)))
        ((boundary.leftEdge.newProvenances row).trans
          (boundary.bottomEdge.newProvenances
            (boundary.leftEdge.rows row)))

end VerificationKernel.Mechanics.Packet
