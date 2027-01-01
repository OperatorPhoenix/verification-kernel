import VerificationKernel.Mechanics.Packet.CompletePacketReflexivity.AttachmentRefl

/-!
# Complete-packet reflexivity: seam and attachment-diagram reflexivity

Literal reflexivity equivalences for provenance apices, seam formation,
support-birth packages, faithful seam presentations, and full attachment
diagrams.
-/

noncomputable section

universe uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core

namespace ProvenanceApexEquivalence

/-- Literal reflexivity of a formed support-birth provenance apex. -/
def refl
    {Y : Type uState}
    {Disposition : Type uData}
    (B :
      SupportBirthAttachment.{uState, uData, uAttach}
        Y Disposition)
    (A :
      VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex
        B.comparison) :
    ProvenanceApexEquivalence
      B B A A (Equiv.refl B.Request)
        (Equiv.refl
          (VerificationKernel.Mechanics.Transport.TypedResult
            B.nonlive B.OldLive))
        (Equiv.refl
          (VerificationKernel.Mechanics.Transport.TypedResult
            B.nonlive B.NewLive)) where
  rows := Equiv.refl _
  key := fun _ => rfl
  old_projection := fun _ => rfl
  new_projection := fun _ => rfl
  change_row := fun _ => Iff.rfl
  oldProvenances := fun row => Equiv.refl (A.OldProvenance row)
  newProvenances := fun row => Equiv.refl (A.NewProvenance row)
  old_provenance := fun _ => rfl
  new_provenance := fun _ => rfl

end ProvenanceApexEquivalence

namespace SeamFormationEquivalence

/-- Literal reflexivity of support-birth formation.  Undefined reasons remain
undefined; formed values retain their actual provenance apex. -/
def refl
    {Y : Type uState}
    {Disposition : Type uData}
    (B :
      SupportBirthAttachment.{uState, uData, uAttach}
        Y Disposition) :
    (formation :
      VerificationKernel.Mechanics.Transport.WitnessedSeamFormation
        B.comparison B.Reason) →
      SeamFormationEquivalence
        B B (Equiv.refl B.Request)
          (Equiv.refl
            (VerificationKernel.Mechanics.Transport.TypedResult
              B.nonlive B.OldLive))
          (Equiv.refl
            (VerificationKernel.Mechanics.Transport.TypedResult
              B.nonlive B.NewLive))
          (Equiv.refl B.Reason)
          formation formation
  | .undefined reason => SeamFormationEquivalence.undefined reason
  | .formed A => SeamFormationEquivalence.formed A A (ProvenanceApexEquivalence.refl B A)

end SeamFormationEquivalence

namespace SupportBirthAttachmentEquivalence

/-- Literal reflexivity of the support-birth package and its exact formation
constructor. -/
def refl
    {Y : Type uState}
    {Disposition : Type uData}
    (B :
      SupportBirthAttachment.{uState, uData, uAttach}
        Y Disposition) :
    SupportBirthAttachmentEquivalence
      B B (Equiv.refl Y) (Equiv.refl Disposition) where
  tags := Equiv.refl _
  payloads := fun tag => Equiv.refl (B.nonlive.Payload tag)
  requests := Equiv.refl _
  oldLive := Equiv.refl _
  newLive := Equiv.refl _
  oldResults :=
    Equiv.refl
      (VerificationKernel.Mechanics.Transport.TypedResult
        B.nonlive B.OldLive)
  newResults :=
    Equiv.refl
      (VerificationKernel.Mechanics.Transport.TypedResult
        B.nonlive B.NewLive)
  old_endpoint := fun _ => rfl
  new_endpoint := fun _ => rfl
  old_live_result := fun _ => rfl
  new_live_result := fun _ => rfl
  old_nonlive_result := fun _ _ => rfl
  new_nonlive_result := fun _ _ => rfl
  nonlive_disposition := fun _ _ => rfl
  live_map := fun _ => rfl
  request_state := fun _ => rfl
  old_live_state := fun _ => rfl
  new_live_state := fun _ => rfl
  reasons := Equiv.refl _
  formation := SeamFormationEquivalence.refl B B.formation

end SupportBirthAttachmentEquivalence

namespace SeamFormationPresentationEquivalence

/-- Literal reflexivity of the faithful seam presentation. -/
def refl
    {Y : Type uState}
    {LiteralPath Disposition Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}
    (S :
      PacketAttachmentShadow.{uState, uData, uAttach}
        Y LiteralPath Disposition Provenance realize)
    (B :
      SupportBirthAttachment.{uState, uData, uAttach}
        Y Disposition)
    (presentation :
      SeamFormationPresentation S B B.formation) :
    SeamFormationPresentationEquivalence
        S S (Equiv.refl Y) (Equiv.refl LiteralPath)
        (Equiv.refl Disposition) (Equiv.refl Provenance)
        (PacketAttachmentShadowEquivalence.refl S)
        B B (SupportBirthAttachmentEquivalence.refl B)
        presentation presentation := by
  cases B with
  | mk nonlive Request OldLive NewLive comparison
      requestState oldLiveState newLiveState
      nonliveDisposition Reason formation =>
      revert presentation
      cases formation with
      | undefined reason =>
          intro presentation
          cases presentation with
          | undefined reason empty =>
              let B0 : SupportBirthAttachment.{uState, uData, uAttach} Y Disposition :=
                ⟨nonlive, Request, OldLive, NewLive, comparison,
                 requestState, oldLiveState, newLiveState, nonliveDisposition,
                 Reason, .undefined reason⟩
              exact SeamFormationPresentationEquivalence.undefined
                (S₁ := S) (S₂ := S) (state := Equiv.refl Y) (literalPath := Equiv.refl LiteralPath)
                (disposition := Equiv.refl Disposition) (provenance := Equiv.refl Provenance)
                (shadow := PacketAttachmentShadowEquivalence.refl S) (B₁ := B0) (B₂ := B0)
                (support := SupportBirthAttachmentEquivalence.refl B0) reason empty empty
      | formed A =>
          intro presentation
          cases presentation with
          | formed A presentation =>
              let B1 : SupportBirthAttachment.{uState, uData, uAttach} Y Disposition :=
                ⟨nonlive, Request, OldLive, NewLive, comparison,
                 requestState, oldLiveState, newLiveState, nonliveDisposition,
                 Reason, .formed A⟩
              exact SeamFormationPresentationEquivalence.formed
                (S₁ := S) (S₂ := S) (state := Equiv.refl Y) (literalPath := Equiv.refl LiteralPath)
                (disposition := Equiv.refl Disposition) (provenance := Equiv.refl Provenance)
                (shadow := PacketAttachmentShadowEquivalence.refl S) (B₁ := B1) (B₂ := B1)
                (support := SupportBirthAttachmentEquivalence.refl B1)
                A A presentation presentation (ProvenanceApexEquivalence.refl B1 A) HEq.rfl
                (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
                (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end SeamFormationPresentationEquivalence

namespace PacketAttachmentDiagramEquivalence

/-- Literal reflexivity of a complete attachment diagram. -/
def refl
    {Y : Type uState}
    {LiteralPath Disposition Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}
    (A :
      PacketAttachmentDiagram.{uState, uData, uAttach}
        Y LiteralPath Disposition Provenance realize) :
    PacketAttachmentDiagramEquivalence
      A A (Equiv.refl Y) (Equiv.refl LiteralPath)
        (Equiv.refl Disposition) (Equiv.refl Provenance) where
  shadow := PacketAttachmentShadowEquivalence.refl A.shadow
  carrier := CarrierChangingAttachmentEquivalence.refl A.carrier
  receiptGraph := PacketReceiptAttachmentEquivalence.refl A.receiptGraph
  seam := SupportBirthAttachmentEquivalence.refl A.seam
  selected_external := fun _ => rfl
  selected_incidence := fun _ => rfl
  thread_direct_incidence := fun _ => rfl
  thread_direct_state_incidence := fun _ => rfl
  thread_pullback_incidence := fun _ => rfl
  thread_pullback_state_incidence := fun _ => rfl
  graph_witness := fun _ => rfl
  graph_source_incidence := fun _ => rfl
  graph_source_state_incidence := fun _ => rfl
  graph_path := fun _ => rfl
  graph_outcome := fun w => by
    change
      (A.shadow.witnessOutcome (A.graphWitnesses w)).mapAcross
          (Equiv.refl Y) (Equiv.refl Disposition) =
        A.shadow.witnessOutcome (A.graphWitnesses w)
    cases A.shadow.witnessOutcome (A.graphWitnesses w) <;> rfl
  graph_provenance := fun _ => rfl
  graph_receipt := fun _ => rfl
  seamPresentation :=
    SeamFormationPresentationEquivalence.refl
      A.shadow A.seam A.seamPresentation

end PacketAttachmentDiagramEquivalence

end VerificationKernel.Mechanics.Packet
