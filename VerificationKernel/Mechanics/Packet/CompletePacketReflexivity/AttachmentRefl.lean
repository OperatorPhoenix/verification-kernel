import VerificationKernel.Mechanics.Packet.CompletePacketRectangle

/-!
# Complete-packet reflexivity: attachment reflexivity

Literal reflexivity equivalences for coverage ledgers, packet-facing attachment
shadows, carrier-changing packages, and receipt-bearing realized graphs.
-/

noncomputable section

universe uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core

namespace CoverageLedgerEquivalence

/-- Literal reflexivity of a coverage ledger, including its incidence
relation. -/
def refl (L : CoverageLedger.{uAttach}) :
    CoverageLedgerEquivalence L L where
  rows := Equiv.refl _
  entries := Equiv.refl _
  records_iff := fun _ _ => Iff.rfl

end CoverageLedgerEquivalence

namespace PacketAttachmentShadowEquivalence

/-- Literal reflexivity of the packet-facing attachment shadow. -/
def refl
    {Y : Type uState}
    {LiteralPath Disposition Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}
    (A :
      PacketAttachmentShadow.{uState, uData, uAttach}
        Y LiteralPath Disposition Provenance realize) :
    PacketAttachmentShadowEquivalence
      A A (Equiv.refl Y) (Equiv.refl LiteralPath)
        (Equiv.refl Disposition) (Equiv.refl Provenance) where
  externalCarriers := Equiv.refl _
  incidences := Equiv.refl _
  witnesses := Equiv.refl _
  receipts := fun w => Equiv.refl (A.Receipt w)
  seamRows := Equiv.refl _
  incidence_external := fun _ => rfl
  incidence_state := fun _ => rfl
  witness_incidence := fun _ => rfl
  witness_path := fun _ => rfl
  witness_outcome := fun w => by
    change (A.witnessOutcome w).mapAcross (Equiv.refl Y) (Equiv.refl Disposition) = A.witnessOutcome w
    cases A.witnessOutcome w <;> rfl
  witness_provenance := fun _ => rfl
  receipt_preservation := fun _ => rfl
  seam_incidence := fun _ => rfl
  seam_witness := fun _ => rfl
  xi := CoverageLedgerEquivalence.refl A.Xi
  xi_incidence := fun _ => rfl
  sigma := CoverageLedgerEquivalence.refl A.Sigma
  sigma_incidence := fun _ => rfl
  omegaCarrier := CoverageLedgerEquivalence.refl A.OmegaCarrier
  omegaCarrier_incidence := fun _ => rfl
  omegaFace := CoverageLedgerEquivalence.refl A.OmegaFace
  omegaFace_seam := fun _ => rfl

end PacketAttachmentShadowEquivalence

namespace CarrierChangingAttachmentEquivalence

/-- Literal reflexivity of the selected carrier embedding and the complete
three-stage thread comparison. -/
def refl
    {Y : Type uState}
    (C : CarrierChangingAttachment.{uState, uAttach} Y) :
    CarrierChangingAttachmentEquivalence C C (Equiv.refl Y) where
  oldCarriers := Equiv.refl _
  newCarriers := Equiv.refl _
  old_setoid := fun _ _ => Iff.rfl
  new_setoid := fun _ _ => Iff.rfl
  selected_embedding := fun _ => rfl
  oldQuotients := Equiv.refl _
  newQuotients := Equiv.refl _
  selectedApices := Equiv.refl _
  old_quotient_mk := fun _ => rfl
  new_quotient_mk := fun _ => rfl
  selected_coarse_leg := fun _ => rfl
  selected_fine_leg := fun _ => rfl
  old_state := fun _ => rfl
  new_state := fun _ => rfl
  threadSources := Equiv.refl _
  threadTargets := Equiv.refl _
  thread_map := fun _ => rfl
  thread_fine := fun _ _ => Iff.rfl
  thread_coarse := fun _ _ => Iff.rfl
  threadUpperApices := Equiv.refl _
  threadLowerApices := Equiv.refl _
  threadMiddleQuotients := Equiv.refl _
  thread_upper_mk := fun _ => rfl
  thread_lower_mk := fun _ => rfl
  thread_middle_mk := fun _ => rfl
  threadDirectApices := Equiv.refl _
  threadPullbackApices := Equiv.refl _
  thread_upper_coarse_leg := fun _ => rfl
  thread_lower_fine_leg := fun _ => rfl
  thread_direct_mk := fun _ => rfl
  thread_pullback_upper := fun _ => rfl
  thread_pullback_lower := fun _ => rfl
  thread_kappa := fun _ => rfl
  thread_direct_state := fun _ => rfl
  thread_pullback_state := fun _ => rfl

end CarrierChangingAttachmentEquivalence

namespace PacketReceiptAttachmentEquivalence

/-- Literal reflexivity of a receipt-bearing realized graph, including all
dependent receipt fibers and both identity-composition laws. -/
def refl
    {Y : Type uState}
    {LiteralPath Disposition Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}
    (R :
      PacketReceiptAttachment.{uState, uData, uAttach}
        Y LiteralPath Disposition Provenance realize) :
    PacketReceiptAttachmentEquivalence
      R R (Equiv.refl Y) (Equiv.refl LiteralPath)
        (Equiv.refl Disposition) (Equiv.refl Provenance) where
  tags := Equiv.refl _
  payloads := fun tag => Equiv.refl (R.nonlive.Payload tag)
  colors := Equiv.refl _
  source_color := rfl
  target_color := rfl
  carriers := fun color => Equiv.refl (R.Carrier color)
  sourceCarriers := Equiv.refl _
  targetCarriers := Equiv.refl _
  source_carrier_agrees := fun _ => HEq.rfl
  target_carrier_agrees := fun _ => HEq.rfl
  endpoints := Equiv.refl _
  endpoint_live := fun _ => rfl
  endpoint_nonlive := fun _ _ => rfl
  receiptFibers := fun source endpoint =>
    Equiv.refl (R.receiptAlgebra.Receipt source endpoint)
  liveReceiptFibers := fun source target =>
    Equiv.refl (R.receiptAlgebra.Receipt source (.live target))
  live_receipt_fiber_general_agrees := fun _ _ => HEq.rfl
  receipt_identity := fun _ => rfl
  receipt_composition := fun _ _ => rfl
  witnesses := Equiv.refl _
  liveWitnesses := Equiv.refl _
  nonliveWitnesses := Equiv.refl _
  live_as_total := fun _ => rfl
  nonlive_as_total := fun _ => rfl
  live_source := fun _ => HEq.rfl
  live_source_exact := fun _ => rfl
  live_target := fun _ => HEq.rfl
  live_target_exact := fun _ => rfl
  nonlive_source := fun _ => HEq.rfl
  nonlive_source_exact := fun _ => rfl
  nonlive_tag := fun _ => rfl
  nonlive_payload := fun _ => HEq.rfl
  source_state := fun _ => rfl
  target_state := fun _ => rfl
  nonlive_disposition := fun _ => rfl
  witness_path := fun _ => rfl
  witness_outcome := fun w => by
    change (R.witnessOutcome w).mapAcross (Equiv.refl Y) (Equiv.refl Disposition) = R.witnessOutcome w
    cases R.witnessOutcome w <;> rfl
  witness_provenance := fun _ => rfl
  graph_endpoint := fun _ => rfl
  receipts := fun w =>
    Equiv.refl (R.receiptAlgebra.Receipt R.sourceColor (R.graph.endpoint w))
  receipt_fiber_agrees := fun _ => HEq.rfl
  receipt := fun _ => rfl
  sourceIdentities :=
    Equiv.refl (R.receiptAlgebra.Receipt R.sourceColor (.live R.sourceColor))
  source_identity_fiber_agrees := HEq.rfl
  source_identity := rfl
  liveReceipts := fun _ =>
    Equiv.refl (R.receiptAlgebra.Receipt R.sourceColor (.live R.targetColor))
  live_receipt_fiber_agrees := fun _ => HEq.rfl
  live_receipt := fun _ => rfl
  targetIdentities :=
    Equiv.refl (R.receiptAlgebra.Receipt R.targetColor (.live R.targetColor))
  target_identity_fiber_agrees := HEq.rfl
  target_identity := rfl
  left_identity_composition := fun _ => rfl
  right_identity_composition := fun _ => rfl

end PacketReceiptAttachmentEquivalence

end VerificationKernel.Mechanics.Packet
