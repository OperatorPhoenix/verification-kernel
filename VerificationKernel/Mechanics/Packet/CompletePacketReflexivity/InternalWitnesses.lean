import VerificationKernel.Mechanics.Packet.CompletePacketReflexivity.CellwiseAndCrossLawRefl

/-!
# Complete-packet reflexivity: internal seam-formation witnesses

Internal witness structures and extraction lemmas used by the identity-law and
diagonal-rectangle proofs to unpack dependent `SeamFormationPresentation` and
`SeamFormationEquivalence` indices cleanly without duplicating `eqRec_heq`
transport boilerplate.
-/

noncomputable section

universe uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.Internal

open VerificationKernel.Mechanics.Core

structure FormedPresentationWitness
    {Y : Type uState}
    {LiteralPath Disposition Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}
    (A :
      PacketAttachmentDiagram.{uState, uData, uAttach}
        Y LiteralPath Disposition Provenance realize)
    (apex :
      VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex
        A.seam.comparison) where
  presentation :
    FormedSeamShadowPresentation A.shadow A.seam apex
  agrees :
    HEq A.seamPresentation
      (SeamFormationPresentation.formed apex presentation)

noncomputable def formedPresentationWitness
    {Y : Type uState}
    {LiteralPath Disposition Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}
    (A :
      PacketAttachmentDiagram.{uState, uData, uAttach}
        Y LiteralPath Disposition Provenance realize)
    (apex :
      VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex
        A.seam.comparison)
    (h : A.seam.formation = .formed apex) :
    FormedPresentationWitness A apex := by
  have go :
      ∀ {f} (p : SeamFormationPresentation A.shadow A.seam f),
        f = .formed apex →
        Σ' pres : FormedSeamShadowPresentation A.shadow A.seam apex,
          HEq p (SeamFormationPresentation.formed apex pres) := by
    intro f p hf
    subst hf
    cases p with
    | formed _ pres => exact ⟨pres, HEq.rfl⟩
  obtain ⟨pres, hagrees⟩ := go A.seamPresentation h
  exact ⟨pres, hagrees⟩

structure UndefinedPresentationWitness
    {Y : Type uState}
    {LiteralPath Disposition Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}
    (A :
      PacketAttachmentDiagram.{uState, uData, uAttach}
        Y LiteralPath Disposition Provenance realize)
    (reason : A.seam.Reason) where
  empty : IsEmpty A.shadow.SeamRow
  agrees :
    HEq A.seamPresentation
      (SeamFormationPresentation.undefined reason empty)

theorem undefinedPresentationWitness
    {Y : Type uState}
    {LiteralPath Disposition Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}
    (A :
      PacketAttachmentDiagram.{uState, uData, uAttach}
        Y LiteralPath Disposition Provenance realize)
    (reason : A.seam.Reason)
    (h : A.seam.formation = .undefined reason) :
    UndefinedPresentationWitness A reason := by
  have go :
      ∀ {f} (p : SeamFormationPresentation A.shadow A.seam f),
        f = .undefined reason →
        Σ' empty : IsEmpty A.shadow.SeamRow,
          HEq p (SeamFormationPresentation.undefined reason empty) := by
    intro f p hf
    subst hf
    cases p with
    | undefined _ empty => exact ⟨empty, HEq.rfl⟩
  obtain ⟨empty, hagrees⟩ := go A.seamPresentation h
  exact ⟨empty, hagrees⟩

theorem seamFormationRefl_agrees
    {Y : Type uState}
    {Disposition : Type uData}
    (B : SupportBirthAttachment.{uState, uData, uAttach} Y Disposition)
    (apex :
      VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex
        B.comparison)
    (h : B.formation = .formed apex) :
    HEq (SupportBirthAttachmentEquivalence.refl B).formation
      (SeamFormationEquivalence.formed
        (reasons := Equiv.refl B.Reason)
        apex apex (ProvenanceApexEquivalence.refl B apex)) := by
  unfold SupportBirthAttachmentEquivalence.refl
  simp only
  rw [h]
  exact HEq.rfl

theorem formedReflEdge_eq
    {Y : Type uState}
    {Disposition : Type uData}
    (B : SupportBirthAttachment.{uState, uData, uAttach} Y Disposition)
    (target :
      VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex
        B.comparison)
    (edge :
      ProvenanceApexEquivalence
        B B target target
        (Equiv.refl B.Request)
        (Equiv.refl (VerificationKernel.Mechanics.Transport.TypedResult B.nonlive B.OldLive))
        (Equiv.refl (VerificationKernel.Mechanics.Transport.TypedResult B.nonlive B.NewLive)))
    (h :
      HEq
        (SeamFormationEquivalence.formed
          (reasons := Equiv.refl B.Reason)
          target target (ProvenanceApexEquivalence.refl B target))
        (SeamFormationEquivalence.formed
          (reasons := Equiv.refl B.Reason)
          target target edge)) :
    edge = ProvenanceApexEquivalence.refl B target := by
  cases eq_of_heq h
  rfl

structure FormedEdgeWitness
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {source target :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (edge : source.Equivalence target)
    (sourceApex : source.SeamApex)
    (targetApex : target.SeamApex) where
  apex :
    ProvenanceApexEquivalence
      source.attachment.seam target.attachment.seam
      sourceApex targetApex
      edge.attachment.seam.requests
      edge.attachment.seam.oldResults
      edge.attachment.seam.newResults
  agrees :
    HEq edge.attachment.seam.formation
      (SeamFormationEquivalence.formed
        (reasons := edge.attachment.seam.reasons)
        sourceApex targetApex apex)

def formedEdgeWitness
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {source target :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (edge : source.Equivalence target)
    (sourceApex : source.SeamApex)
    (targetApex : target.SeamApex)
    (sourceIndex : source.attachment.seam.formation = .formed sourceApex)
    (targetIndex : target.attachment.seam.formation = .formed targetApex) :
    FormedEdgeWitness edge sourceApex targetApex := by
  have go :
      ∀ {f₁ f₂}
        (e : SeamFormationEquivalence
          source.attachment.seam target.attachment.seam
          edge.attachment.seam.requests
          edge.attachment.seam.oldResults
          edge.attachment.seam.newResults
          edge.attachment.seam.reasons f₁ f₂),
        f₁ = .formed sourceApex → f₂ = .formed targetApex →
        Σ' apex :
          ProvenanceApexEquivalence
            source.attachment.seam target.attachment.seam
            sourceApex targetApex
            edge.attachment.seam.requests
            edge.attachment.seam.oldResults
            edge.attachment.seam.newResults,
          HEq e
            (SeamFormationEquivalence.formed
              (reasons := edge.attachment.seam.reasons)
              sourceApex targetApex apex) := by
    intro f₁ f₂ e h₁ h₂
    subst h₁
    subst h₂
    cases e with
    | formed _ _ apex => exact ⟨apex, HEq.rfl⟩
  obtain ⟨apex, hagrees⟩ := go edge.attachment.seam.formation sourceIndex targetIndex
  exact ⟨apex, hagrees⟩

structure UndefinedEdgeWitness
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {source target :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (edge : source.Equivalence target)
    (sourceReason : source.attachment.seam.Reason)
    (targetReason : target.attachment.seam.Reason) : Prop where
  reason_agrees :
    edge.attachment.seam.reasons sourceReason = targetReason
  formation_agrees :
    HEq edge.attachment.seam.formation
      (SeamFormationEquivalence.undefined
        (requests := edge.attachment.seam.requests)
        (oldResults := edge.attachment.seam.oldResults)
        (newResults := edge.attachment.seam.newResults)
        (reasons := edge.attachment.seam.reasons)
        sourceReason)

theorem undefinedEdgeWitness
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {source target :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (edge : source.Equivalence target)
    (sourceReason : source.attachment.seam.Reason)
    (targetReason : target.attachment.seam.Reason)
    (sourceIndex : source.attachment.seam.formation = .undefined sourceReason)
    (targetIndex : target.attachment.seam.formation = .undefined targetReason) :
    UndefinedEdgeWitness edge sourceReason targetReason := by
  have go :
      ∀ {f₁ f₂}
        (e : SeamFormationEquivalence
          source.attachment.seam target.attachment.seam
          edge.attachment.seam.requests
          edge.attachment.seam.oldResults
          edge.attachment.seam.newResults
          edge.attachment.seam.reasons f₁ f₂),
        f₁ = .undefined sourceReason → f₂ = .undefined targetReason →
        edge.attachment.seam.reasons sourceReason = targetReason ∧
        HEq e
          (SeamFormationEquivalence.undefined
            (requests := edge.attachment.seam.requests)
            (oldResults := edge.attachment.seam.oldResults)
            (newResults := edge.attachment.seam.newResults)
            (reasons := edge.attachment.seam.reasons)
            sourceReason) := by
    intro f₁ f₂ e h₁ h₂
    subst h₁
    subst h₂
    cases e with
    | undefined _ => exact ⟨rfl, HEq.rfl⟩
  obtain ⟨hr, hf⟩ := go edge.attachment.seam.formation sourceIndex targetIndex
  exact ⟨hr, hf⟩

end VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.Internal
