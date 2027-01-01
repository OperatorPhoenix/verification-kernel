import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.AttachmentPackages

/-!
# Complete-packet equivalence: carrier and receipt equivalences

Exact comparisons of literal carrier-changing packages
(`CarrierChangingAttachmentEquivalence`) and receipt-bearing realized graphs
(`PacketReceiptAttachmentEquivalence`).
-/

noncomputable section

universe
  uDoctrine uState₁ uState₂ uScalar uOpen₁ uOpen₂ uData
  uAttach₁ uAttach₂
  uGlobalState uLocalState uI uK

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-- Exact comparison of the literal carrier-changing packages.

Raw carriers and both setoids are preserved before quotienting.  The
selected-embedding legs and the three-stage direct/pullback comparator are
then preserved on their actual quotient apices. -/
structure CarrierChangingAttachmentEquivalence
    {Y₁ : Type uState₁}
    {Y₂ : Type uState₂}
    (C₁ :
      CarrierChangingAttachment.{uState₁, uAttach₁} Y₁)
    (C₂ :
      CarrierChangingAttachment.{uState₂, uAttach₂} Y₂)
    (state : Y₁ ≃ Y₂) where
  oldCarriers : C₁.OldCarrier ≃ C₂.OldCarrier
  newCarriers : C₁.NewCarrier ≃ C₂.NewCarrier
  old_setoid :
    ∀ x y,
      C₁.oldSetoid.r x y ↔
        C₂.oldSetoid.r (oldCarriers x) (oldCarriers y)
  new_setoid :
    ∀ x y,
      C₁.newSetoid.r x y ↔
        C₂.newSetoid.r (newCarriers x) (newCarriers y)
  selected_embedding :
    ∀ x,
      newCarriers (C₁.selected.embedding x) =
        C₂.selected.embedding (oldCarriers x)
  oldQuotients :
    Quotient C₁.oldSetoid ≃ Quotient C₂.oldSetoid
  newQuotients :
    Quotient C₁.newSetoid ≃ Quotient C₂.newSetoid
  selectedApices :
    C₁.selected.Apex ≃ C₂.selected.Apex
  old_quotient_mk :
    ∀ x,
      oldQuotients (Quotient.mk C₁.oldSetoid x) =
        Quotient.mk C₂.oldSetoid (oldCarriers x)
  new_quotient_mk :
    ∀ x,
      newQuotients (Quotient.mk C₁.newSetoid x) =
        Quotient.mk C₂.newSetoid (newCarriers x)
  selected_coarse_leg :
    ∀ q,
      oldQuotients (C₁.selected.coarseLeg q) =
        C₂.selected.coarseLeg (selectedApices q)
  selected_fine_leg :
    ∀ q,
      newQuotients (C₁.selected.fineLeg q) =
        C₂.selected.fineLeg (selectedApices q)
  old_state :
    ∀ q,
      state (C₁.oldState q) =
        C₂.oldState (oldQuotients q)
  new_state :
    ∀ q,
      state (C₁.newState q) =
        C₂.newState (newQuotients q)
  threadSources : C₁.ThreadSource ≃ C₂.ThreadSource
  threadTargets : C₁.ThreadTarget ≃ C₂.ThreadTarget
  thread_map :
    ∀ x,
      threadTargets (C₁.thread.map x) =
        C₂.thread.map (threadSources x)
  thread_fine :
    ∀ x y,
      C₁.thread.fine.r x y ↔
        C₂.thread.fine.r
          (threadTargets x) (threadTargets y)
  thread_coarse :
    ∀ x y,
      C₁.thread.coarse.r x y ↔
        C₂.thread.coarse.r
          (threadTargets x) (threadTargets y)
  threadUpperApices :
    C₁.thread.UpperApex ≃ C₂.thread.UpperApex
  threadLowerApices :
    C₁.thread.LowerApex ≃ C₂.thread.LowerApex
  threadMiddleQuotients :
    C₁.thread.MiddleQuotient ≃ C₂.thread.MiddleQuotient
  thread_upper_mk :
    ∀ target,
      threadUpperApices
          (Quotient.mk C₁.thread.fine target) =
        Quotient.mk C₂.thread.fine (threadTargets target)
  thread_lower_mk :
    ∀ source,
      threadLowerApices
          (Quotient.mk C₁.thread.lowerSetoid source) =
        Quotient.mk C₂.thread.lowerSetoid
          (threadSources source)
  thread_middle_mk :
    ∀ target,
      threadMiddleQuotients
          (Quotient.mk C₁.thread.coarse target) =
        Quotient.mk C₂.thread.coarse (threadTargets target)
  threadDirectApices :
    C₁.thread.DirectApex ≃ C₂.thread.DirectApex
  threadPullbackApices :
    C₁.thread.PullbackApex ≃ C₂.thread.PullbackApex
  thread_upper_coarse_leg :
    ∀ q,
      threadMiddleQuotients
          (C₁.thread.upperCoarseLeg q) =
        C₂.thread.upperCoarseLeg (threadUpperApices q)
  thread_lower_fine_leg :
    ∀ q,
      threadMiddleQuotients
          (C₁.thread.lowerFineLeg q) =
        C₂.thread.lowerFineLeg (threadLowerApices q)
  thread_direct_mk :
    ∀ x,
      threadDirectApices
          (Quotient.mk C₁.thread.directSetoid x) =
        Quotient.mk C₂.thread.directSetoid (threadSources x)
  thread_pullback_upper :
    ∀ q,
      threadUpperApices q.1.1 =
        (threadPullbackApices q).1.1
  thread_pullback_lower :
    ∀ q,
      threadLowerApices q.1.2 =
        (threadPullbackApices q).1.2
  thread_kappa :
    ∀ q,
      threadPullbackApices (C₁.thread.kappa q) =
        C₂.thread.kappa (threadDirectApices q)
  thread_direct_state :
    ∀ q,
      state (C₁.threadDirectState q) =
        C₂.threadDirectState (threadDirectApices q)
  thread_pullback_state :
    ∀ q,
      state (C₁.threadPullbackState q) =
        C₂.threadPullbackState (threadPullbackApices q)

/-- Exact comparison of literal receipt graphs.

The total and LIVE witness maps are explicit.  Receipt equivalences retain
their dependent endpoint types, carry actual witness receipts, and commute
with both source and target identity compositions in the supplied
`ReceiptAlgebra`s. -/
structure PacketReceiptAttachmentEquivalence
    {Y₁ : Type uState₁}
    {Y₂ : Type uState₂}
    {LiteralPath₁ LiteralPath₂ : Type uData}
    {Disposition₁ Disposition₂ : Type uData}
    {Provenance₁ Provenance₂ : Type uData}
    {realize₁ :
      LiteralPath₁ → Y₁ → PathOutcome Y₁ Disposition₁}
    {realize₂ :
      LiteralPath₂ → Y₂ → PathOutcome Y₂ Disposition₂}
    (R₁ :
      PacketReceiptAttachment.{
        uState₁, uData, uAttach₁}
        Y₁ LiteralPath₁ Disposition₁ Provenance₁ realize₁)
    (R₂ :
      PacketReceiptAttachment.{
        uState₂, uData, uAttach₂}
        Y₂ LiteralPath₂ Disposition₂ Provenance₂ realize₂)
    (state : Y₁ ≃ Y₂)
    (literalPath : LiteralPath₁ ≃ LiteralPath₂)
    (disposition : Disposition₁ ≃ Disposition₂)
    (provenance : Provenance₁ ≃ Provenance₂) where
  tags : R₁.nonlive.Tag ≃ R₂.nonlive.Tag
  payloads :
    ∀ tag,
      R₁.nonlive.Payload tag ≃
        R₂.nonlive.Payload (tags tag)
  colors : R₁.Color ≃ R₂.Color
  source_color :
    colors R₁.sourceColor = R₂.sourceColor
  target_color :
    colors R₁.targetColor = R₂.targetColor
  carriers :
    ∀ color,
      R₁.Carrier color ≃ R₂.Carrier (colors color)
  sourceCarriers :
    R₁.Carrier R₁.sourceColor ≃
      R₂.Carrier R₂.sourceColor
  targetCarriers :
    R₁.Carrier R₁.targetColor ≃
      R₂.Carrier R₂.targetColor
  source_carrier_agrees :
    ∀ x,
      HEq (carriers R₁.sourceColor x) (sourceCarriers x)
  target_carrier_agrees :
    ∀ x,
      HEq (carriers R₁.targetColor x) (targetCarriers x)
  endpoints :
    VerificationKernel.Mechanics.Transport.Endpoint
        R₁.nonlive R₁.Color ≃
      VerificationKernel.Mechanics.Transport.Endpoint
        R₂.nonlive R₂.Color
  endpoint_live :
    ∀ color,
      endpoints (.live color) = .live (colors color)
  endpoint_nonlive :
    ∀ tag payload,
      endpoints (.nonlive tag payload) =
        .nonlive (tags tag) (payloads tag payload)
  receiptFibers :
    ∀ source endpoint,
      R₁.receiptAlgebra.Receipt source endpoint ≃
        R₂.receiptAlgebra.Receipt
          (colors source) (endpoints endpoint)
  liveReceiptFibers :
    ∀ source target,
      R₁.receiptAlgebra.Receipt
          source (.live target) ≃
        R₂.receiptAlgebra.Receipt
          (colors source) (.live (colors target))
  live_receipt_fiber_general_agrees :
    ∀ source target,
      HEq (liveReceiptFibers source target)
        (receiptFibers source (.live target))
  receipt_identity :
    ∀ color,
      liveReceiptFibers color color
          (R₁.receiptAlgebra.id color) =
        R₂.receiptAlgebra.id (colors color)
  receipt_composition :
    ∀ {source middle : R₁.Color}
      {endpoint :
        VerificationKernel.Mechanics.Transport.Endpoint
          R₁.nonlive R₁.Color}
      (first :
        R₁.receiptAlgebra.Receipt source (.live middle))
      (second :
        R₁.receiptAlgebra.Receipt middle endpoint),
      receiptFibers source endpoint
          (R₁.receiptAlgebra.comp first second) =
        R₂.receiptAlgebra.comp
          (liveReceiptFibers source middle first)
          (receiptFibers middle endpoint second)
  witnesses : R₁.graph.Witness ≃ R₂.graph.Witness
  liveWitnesses :
    R₁.graph.LiveWitness ≃ R₂.graph.LiveWitness
  nonliveWitnesses :
    R₁.graph.NonliveWitness ≃ R₂.graph.NonliveWitness
  live_as_total :
    ∀ w,
      witnesses (Sum.inl w) = Sum.inl (liveWitnesses w)
  nonlive_as_total :
    ∀ w,
      witnesses (Sum.inr w) = Sum.inr (nonliveWitnesses w)
  live_source :
    ∀ w,
      HEq
        (carriers R₁.sourceColor (R₁.graph.liveSource w))
        (R₂.graph.liveSource (liveWitnesses w))
  live_source_exact :
    ∀ w,
      sourceCarriers (R₁.graph.liveSource w) =
        R₂.graph.liveSource (liveWitnesses w)
  live_target :
    ∀ w,
      HEq
        (carriers R₁.targetColor (R₁.graph.liveTarget w))
        (R₂.graph.liveTarget (liveWitnesses w))
  live_target_exact :
    ∀ w,
      targetCarriers (R₁.graph.liveTarget w) =
        R₂.graph.liveTarget (liveWitnesses w)
  nonlive_source :
    ∀ w,
      HEq
        (carriers R₁.sourceColor (R₁.graph.nonliveSource w))
        (R₂.graph.nonliveSource (nonliveWitnesses w))
  nonlive_source_exact :
    ∀ w,
      sourceCarriers (R₁.graph.nonliveSource w) =
        R₂.graph.nonliveSource (nonliveWitnesses w)
  nonlive_tag :
    ∀ w,
      tags (R₁.graph.nonliveTag w) =
        R₂.graph.nonliveTag (nonliveWitnesses w)
  nonlive_payload :
    ∀ w,
      HEq
        (payloads (R₁.graph.nonliveTag w)
          (R₁.graph.nonlivePayload w))
        (R₂.graph.nonlivePayload (nonliveWitnesses w))
  source_state :
    ∀ w,
      state (R₁.sourceState (R₁.graph.source w)) =
        R₂.sourceState (R₂.graph.source (witnesses w))
  target_state :
    ∀ w,
      state (R₁.targetState (R₁.graph.liveTarget w)) =
        R₂.targetState
          (R₂.graph.liveTarget (liveWitnesses w))
  nonlive_disposition :
    ∀ w,
      disposition
          (R₁.nonliveDisposition
            (R₁.graph.nonliveTag w)
            (R₁.graph.nonlivePayload w)) =
        R₂.nonliveDisposition
          (R₂.graph.nonliveTag (nonliveWitnesses w))
          (R₂.graph.nonlivePayload (nonliveWitnesses w))
  witness_path :
    ∀ w,
      literalPath (R₁.witnessPath w) =
        R₂.witnessPath (witnesses w)
  witness_outcome :
    ∀ w,
      (R₁.witnessOutcome w).mapAcross state disposition =
        R₂.witnessOutcome (witnesses w)
  witness_provenance :
    ∀ w,
      provenance (R₁.witnessProvenance w) =
        R₂.witnessProvenance (witnesses w)
  graph_endpoint :
    ∀ w,
      endpoints (R₁.graph.endpoint w) =
        R₂.graph.endpoint (witnesses w)
  receipts :
    ∀ w,
      R₁.receiptAlgebra.Receipt
          R₁.sourceColor (R₁.graph.endpoint w) ≃
        R₂.receiptAlgebra.Receipt
          R₂.sourceColor (R₂.graph.endpoint (witnesses w))
  receipt_fiber_agrees :
    ∀ w,
      HEq (receipts w)
        (receiptFibers R₁.sourceColor
          (R₁.graph.endpoint w))
  receipt :
    ∀ w,
      receipts w (R₁.typedReceipt w) =
        R₂.typedReceipt (witnesses w)
  sourceIdentities :
    R₁.receiptAlgebra.Receipt
        R₁.sourceColor (.live R₁.sourceColor) ≃
      R₂.receiptAlgebra.Receipt
        R₂.sourceColor (.live R₂.sourceColor)
  source_identity_fiber_agrees :
    HEq sourceIdentities
      (liveReceiptFibers R₁.sourceColor R₁.sourceColor)
  source_identity :
    sourceIdentities
        (R₁.receiptAlgebra.id R₁.sourceColor) =
      R₂.receiptAlgebra.id R₂.sourceColor
  liveReceipts :
    ∀ _w : R₁.graph.LiveWitness,
      R₁.receiptAlgebra.Receipt
          R₁.sourceColor (.live R₁.targetColor) ≃
        R₂.receiptAlgebra.Receipt
          R₂.sourceColor (.live R₂.targetColor)
  live_receipt_fiber_agrees :
    ∀ w,
      HEq (liveReceipts w)
        (liveReceiptFibers R₁.sourceColor R₁.targetColor)
  live_receipt :
    ∀ w,
      liveReceipts w (R₁.graph.liveReceipt w) =
        R₂.graph.liveReceipt (liveWitnesses w)
  targetIdentities :
    R₁.receiptAlgebra.Receipt
        R₁.targetColor (.live R₁.targetColor) ≃
      R₂.receiptAlgebra.Receipt
        R₂.targetColor (.live R₂.targetColor)
  target_identity_fiber_agrees :
    HEq targetIdentities
      (liveReceiptFibers R₁.targetColor R₁.targetColor)
  target_identity :
    targetIdentities
        (R₁.receiptAlgebra.id R₁.targetColor) =
      R₂.receiptAlgebra.id R₂.targetColor
  left_identity_composition :
    ∀ w,
      receipts w
          (R₁.receiptAlgebra.comp
            (R₁.receiptAlgebra.id R₁.sourceColor)
            (R₁.typedReceipt w)) =
        R₂.receiptAlgebra.comp
          (R₂.receiptAlgebra.id R₂.sourceColor)
          (R₂.typedReceipt (witnesses w))
  right_identity_composition :
    ∀ w,
      liveReceipts w
          (R₁.receiptAlgebra.comp
            (R₁.graph.liveReceipt w)
            (R₁.receiptAlgebra.id R₁.targetColor)) =
        R₂.receiptAlgebra.comp
          (R₂.graph.liveReceipt (liveWitnesses w))
          (R₂.receiptAlgebra.id R₂.targetColor)

end VerificationKernel.Mechanics.Packet
