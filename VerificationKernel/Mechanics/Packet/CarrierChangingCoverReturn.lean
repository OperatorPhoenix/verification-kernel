import VerificationKernel.Mechanics.Packet.CarrierChangingCoverProarrow

/-!
# Carrier-changing cover return certificates

This module separates three return obligations over the raw
`CarrierChangingCoverProarrow`.

* `CarrierCoverPacketBeckChevalley` retains an actual
  `CompletePacketEquivalence` between the two route packets.  Cartesianness of
  each route's thread comparison is separate evidence because the current
  packet-equivalence API does not derive it.
* `CarrierCoverRealizationIncidence` retains exactly the selected-carrier and
  direct/pullback thread incidence squares of an attachment comparison.
* `CarrierCoverWitnessLifting` retains the actual receipt-graph comparison,
  support-birth comparison, graph-to-shadow squares, provenance, receipts,
  and seam-presentation comparison.

The last two certificates are indexed by the existing exact shadow
equivalence.  This is load-bearing: the current
`SeamFormationPresentationEquivalence` is itself indexed by that complete
shadow comparison.  No coverage ledger is declared exhaustive here.

No admission incidence, extension-square base change, composition,
Cartesianity preservation, seam composition, readiness, or capstone claim is
made.
-/

universe
  uDoctrine uState₁ uState₂ uScalar uOpen₁ uOpen₂ uData
  uAttach₁ uAttach₂ uRow₁ uRow₂

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-! ## Complete-packet Beck--Chevalley certificate -/

section PacketBeckChevalley

variable
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    (X₁ :
      DeterministicSystem.{uDoctrine, uState₁, uDoctrine} D G O)
    (X₂ :
      DeterministicSystem.{uDoctrine, uState₂, uDoctrine} D G O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (Open₁ : Type uOpen₁)
    [DistribLattice Open₁]
    [BoundedOrder Open₁]
    (Open₂ : Type uOpen₂)
    [DistribLattice Open₂]
    [BoundedOrder Open₂]
    (packet₁ :
      CompletePacket.{uDoctrine, uState₁, uScalar, uOpen₁, uData}
        X₁ c k Open₁)
    (packet₂ :
      CompletePacket.{uDoctrine, uState₂, uScalar, uOpen₂, uData}
        X₂ c k Open₂)
    {RowIndex₁ : Type uRow₁}
    {RowIndex₂ : Type uRow₂}
    (route₁ :
      CarrierChangingCoverProarrow.{
        uState₁, uData, uAttach₁, uRow₁}
        RowIndex₁
        (packet₁.state.quotient.target.State c)
        packet₁.pathRecovery.LiteralName
        packet₁.pathRecovery.Disposition
        packet₁.pathRecovery.Provenance
        packet₁.pathRecovery.realize)
    (route₂ :
      CarrierChangingCoverProarrow.{
        uState₂, uData, uAttach₂, uRow₂}
        RowIndex₂
        (packet₂.state.quotient.target.State c)
        packet₂.pathRecovery.LiteralName
        packet₂.pathRecovery.Disposition
        packet₂.pathRecovery.Provenance
        packet₂.pathRecovery.realize)

/-- Packet Beck--Chevalley evidence for two carrier-changing routes.

The packet comparison is the actual mixed-variance complete-packet
equivalence, including every packet cross-law and its attachment comparison.
The two Cartesian fields are explicit because neither
`PacketAttachmentDiagramEquivalence` nor `CompletePacketEquivalence` proves
them. -/
structure CarrierCoverPacketBeckChevalley where
  packetEquivalence :
    CompletePacketEquivalence
      X₁ X₂ c k Open₁ Open₂ packet₁ packet₂
      route₁.diagram route₂.diagram
  route₁Cartesian :
    route₁.diagram.carrier.thread.Cartesian
  route₂Cartesian :
    route₂.diagram.carrier.thread.Cartesian

namespace CarrierCoverPacketBeckChevalley

/-- Package an existing complete-packet route equivalence together with the
two independently required Cartesian route proofs. -/
def ofCompletePacketEquivalence
    (packetEquivalence :
      CompletePacketEquivalence
        X₁ X₂ c k Open₁ Open₂ packet₁ packet₂
        route₁.diagram route₂.diagram)
    (route₁Cartesian :
      route₁.diagram.carrier.thread.Cartesian)
    (route₂Cartesian :
      route₂.diagram.carrier.thread.Cartesian) :
    CarrierCoverPacketBeckChevalley
      X₁ X₂ c k Open₁ Open₂ packet₁ packet₂ route₁ route₂ where
  packetEquivalence := packetEquivalence
  route₁Cartesian := route₁Cartesian
  route₂Cartesian := route₂Cartesian

end CarrierCoverPacketBeckChevalley

end PacketBeckChevalley

/-! ## Attachment-level incidence and witness certificates -/

section AttachmentCertificates

variable
    {RowIndex₁ : Type uRow₁}
    {RowIndex₂ : Type uRow₂}
    {Y₁ : Type uState₁}
    {Y₂ : Type uState₂}
    {LiteralPath₁ LiteralPath₂ : Type uData}
    {Disposition₁ Disposition₂ : Type uData}
    {Provenance₁ Provenance₂ : Type uData}
    {realize₁ :
      LiteralPath₁ → Y₁ → PathOutcome Y₁ Disposition₁}
    {realize₂ :
      LiteralPath₂ → Y₂ → PathOutcome Y₂ Disposition₂}
    (route₁ :
      CarrierChangingCoverProarrow.{
        uState₁, uData, uAttach₁, uRow₁}
        RowIndex₁ Y₁ LiteralPath₁ Disposition₁ Provenance₁ realize₁)
    (route₂ :
      CarrierChangingCoverProarrow.{
        uState₂, uData, uAttach₂, uRow₂}
        RowIndex₂ Y₂ LiteralPath₂ Disposition₂ Provenance₂ realize₂)
    (state : Y₁ ≃ Y₂)
    (literalPath : LiteralPath₁ ≃ LiteralPath₂)
    (disposition : Disposition₁ ≃ Disposition₂)
    (provenance : Provenance₁ ≃ Provenance₂)
    (shadow :
      PacketAttachmentShadowEquivalence
        route₁.diagram.shadow route₂.diagram.shadow
        state literalPath disposition provenance)

/-- Carrier and thread incidence squares across a returned realization.

The shadow equivalence is an index rather than a copied field.  It supplies
the common external-carrier and incidence maps.  This record then retains
only the literal carrier comparison and its selected/direct/pullback
incidence squares. -/
structure CarrierCoverRealizationIncidence where
  carrier :
    CarrierChangingAttachmentEquivalence
      route₁.diagram.carrier route₂.diagram.carrier state
  selected_external :
    ∀ q,
      shadow.externalCarriers
          (route₁.diagram.selectedExternal q) =
        route₂.diagram.selectedExternal
          (carrier.oldQuotients q)
  selected_incidence :
    ∀ q,
      shadow.incidences
          (route₁.diagram.selectedIncidences q) =
        route₂.diagram.selectedIncidences
          (carrier.selectedApices q)
  thread_direct_incidence :
    ∀ q,
      shadow.incidences
          (route₁.diagram.threadDirectIncidences q) =
        route₂.diagram.threadDirectIncidences
          (carrier.threadDirectApices q)
  thread_direct_state_incidence :
    ∀ q,
      state
          (route₁.diagram.shadow.incidenceState
            (route₁.diagram.threadDirectIncidences q)) =
        route₂.diagram.shadow.incidenceState
          (route₂.diagram.threadDirectIncidences
            (carrier.threadDirectApices q))
  thread_pullback_incidence :
    ∀ q,
      shadow.incidences
          (route₁.diagram.threadPullbackIncidence q) =
        route₂.diagram.threadPullbackIncidence
          (carrier.threadPullbackApices q)
  thread_pullback_state_incidence :
    ∀ q,
      state
          (route₁.diagram.shadow.incidenceState
            (route₁.diagram.threadPullbackIncidence q)) =
        route₂.diagram.shadow.incidenceState
          (route₂.diagram.threadPullbackIncidence
            (carrier.threadPullbackApices q))

/-- Exact lifting of witnesses, dependent receipts, provenance, and seam
presentation across a returned carrier-changing cover.

The receipt and seam comparisons are retained in their existing strongest
typed forms.  The remaining fields are precisely the graph-to-shadow and
seam-presentation compatibility fields of
`PacketAttachmentDiagramEquivalence`. -/
structure CarrierCoverWitnessLifting where
  receiptGraph :
    PacketReceiptAttachmentEquivalence
      route₁.diagram.receiptGraph route₂.diagram.receiptGraph
      state literalPath disposition provenance
  seam :
    SupportBirthAttachmentEquivalence
      route₁.diagram.seam route₂.diagram.seam state disposition
  graph_witness :
    ∀ w,
      shadow.witnesses
          (route₁.diagram.graphWitnesses w) =
        route₂.diagram.graphWitnesses
          (receiptGraph.witnesses w)
  graph_source_incidence :
    ∀ source,
      shadow.incidences
          (route₁.diagram.graphSourceIncidence source) =
        route₂.diagram.graphSourceIncidence
          (receiptGraph.sourceCarriers source)
  graph_source_state_incidence :
    ∀ source,
      state
          (route₁.diagram.shadow.incidenceState
            (route₁.diagram.graphSourceIncidence source)) =
        route₂.diagram.shadow.incidenceState
          (route₂.diagram.graphSourceIncidence
            (receiptGraph.sourceCarriers source))
  graph_path :
    ∀ w,
      literalPath
          (route₁.diagram.shadow.witnessPath
            (route₁.diagram.graphWitnesses w)) =
        route₂.diagram.shadow.witnessPath
          (route₂.diagram.graphWitnesses
            (receiptGraph.witnesses w))
  graph_outcome :
    ∀ w,
      (route₁.diagram.shadow.witnessOutcome
          (route₁.diagram.graphWitnesses w)).mapAcross
            state disposition =
        route₂.diagram.shadow.witnessOutcome
          (route₂.diagram.graphWitnesses
            (receiptGraph.witnesses w))
  graph_provenance :
    ∀ w,
      provenance
          (route₁.diagram.shadow.witnessProvenance
            (route₁.diagram.graphWitnesses w)) =
        route₂.diagram.shadow.witnessProvenance
          (route₂.diagram.graphWitnesses
            (receiptGraph.witnesses w))
  graph_receipt :
    ∀ w,
      receiptGraph.receipts w
          (route₁.diagram.graphReceipts w
            (route₁.diagram.shadow.receipt
              (route₁.diagram.graphWitnesses w))) =
        route₂.diagram.graphReceipts
          (receiptGraph.witnesses w)
          (route₂.diagram.shadow.receipt
            (route₂.diagram.graphWitnesses
              (receiptGraph.witnesses w)))
  seamPresentation :
    SeamFormationPresentationEquivalence
      route₁.diagram.shadow route₂.diagram.shadow
      state literalPath disposition provenance
      shadow
      route₁.diagram.seam route₂.diagram.seam seam
      route₁.diagram.seamPresentation
      route₂.diagram.seamPresentation

namespace PacketAttachmentDiagramEquivalence

variable
    (attachment :
      PacketAttachmentDiagramEquivalence
        route₁.diagram route₂.diagram
        state literalPath disposition provenance)

/-- Project the carrier/thread incidence certificate from a full attachment
comparison. -/
def toCarrierCoverRealizationIncidence :
    CarrierCoverRealizationIncidence
      route₁ route₂ state literalPath disposition provenance
      attachment.shadow where
  carrier := attachment.carrier
  selected_external := attachment.selected_external
  selected_incidence := attachment.selected_incidence
  thread_direct_incidence := attachment.thread_direct_incidence
  thread_direct_state_incidence :=
    attachment.thread_direct_state_incidence
  thread_pullback_incidence :=
    attachment.thread_pullback_incidence
  thread_pullback_state_incidence :=
    attachment.thread_pullback_state_incidence

/-- Project exact witness, receipt, provenance, and seam lifting from a full
attachment comparison. -/
def toCarrierCoverWitnessLifting :
    CarrierCoverWitnessLifting
      route₁ route₂ state literalPath disposition provenance
      attachment.shadow where
  receiptGraph := attachment.receiptGraph
  seam := attachment.seam
  graph_witness := attachment.graph_witness
  graph_source_incidence := attachment.graph_source_incidence
  graph_source_state_incidence :=
    attachment.graph_source_state_incidence
  graph_path := attachment.graph_path
  graph_outcome := attachment.graph_outcome
  graph_provenance := attachment.graph_provenance
  graph_receipt := attachment.graph_receipt
  seamPresentation := attachment.seamPresentation

end PacketAttachmentDiagramEquivalence

end AttachmentCertificates

end VerificationKernel.Mechanics.Packet
