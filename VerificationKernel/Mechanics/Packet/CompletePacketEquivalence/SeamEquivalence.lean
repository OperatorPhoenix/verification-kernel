import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.AttachmentPackages

/-!
# Complete-packet equivalence: support-birth seam equivalences

Exact comparisons of provenance apices (`ProvenanceApexEquivalence`), seam
formation (`SeamFormationEquivalence`), support-birth packages
(`SupportBirthAttachmentEquivalence`), and faithful seam shadow presentations
(`SeamFormationPresentationEquivalence`).
-/

noncomputable section

universe
  uDoctrine uState₁ uState₂ uScalar uOpen₁ uOpen₂ uData
  uAttach₁ uAttach₂
  uGlobalState uLocalState uI uK

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-- Exact comparison of two actual provenance apices. -/
structure ProvenanceApexEquivalence
    {Y₁ : Type uState₁}
    {Y₂ : Type uState₂}
    {Disposition₁ Disposition₂ : Type uData}
    (B₁ :
      SupportBirthAttachment.{
        uState₁, uData, uAttach₁}
        Y₁ Disposition₁)
    (B₂ :
      SupportBirthAttachment.{
        uState₂, uData, uAttach₂}
        Y₂ Disposition₂)
    (A₁ :
      VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
        uAttach₁, uAttach₁, uAttach₁, uAttach₁,
        uAttach₁, uAttach₁, uAttach₁, uAttach₁}
        B₁.comparison)
    (A₂ :
      VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
        uAttach₂, uAttach₂, uAttach₂, uAttach₂,
        uAttach₂, uAttach₂, uAttach₂, uAttach₂}
        B₂.comparison)
    (requests : B₁.Request ≃ B₂.Request)
    (oldResults :
      VerificationKernel.Mechanics.Transport.TypedResult
          B₁.nonlive B₁.OldLive ≃
        VerificationKernel.Mechanics.Transport.TypedResult
          B₂.nonlive B₂.OldLive)
    (newResults :
      VerificationKernel.Mechanics.Transport.TypedResult
          B₁.nonlive B₁.NewLive ≃
        VerificationKernel.Mechanics.Transport.TypedResult
          B₂.nonlive B₂.NewLive) where
  rows : A₁.Row ≃ A₂.Row
  key :
    ∀ row,
      requests (A₁.key row) = A₂.key (rows row)
  old_projection :
    ∀ row,
      oldResults (A₁.oldProjection row) =
        A₂.oldProjection (rows row)
  new_projection :
    ∀ row,
      newResults (A₁.newProjection row) =
        A₂.newProjection (rows row)
  change_row :
    ∀ row,
      row ∈ A₁.ChangeRows ↔ rows row ∈ A₂.ChangeRows
  oldProvenances :
    ∀ row,
      A₁.OldProvenance row ≃ A₂.OldProvenance (rows row)
  newProvenances :
    ∀ row,
      A₁.NewProvenance row ≃ A₂.NewProvenance (rows row)
  old_provenance :
    ∀ row,
      oldProvenances row (A₁.oldProvenance row) =
        A₂.oldProvenance (rows row)
  new_provenance :
    ∀ row,
      newProvenances row (A₁.newProvenance row) =
        A₂.newProvenance (rows row)

/-- Exact formation comparison: undefined reasons remain undefined, while
formed values compare the actual provenance apices. -/
inductive SeamFormationEquivalence
    {Y₁ : Type uState₁}
    {Y₂ : Type uState₂}
    {Disposition₁ Disposition₂ : Type uData}
    (B₁ :
      SupportBirthAttachment.{
        uState₁, uData, uAttach₁}
        Y₁ Disposition₁)
    (B₂ :
      SupportBirthAttachment.{
        uState₂, uData, uAttach₂}
        Y₂ Disposition₂)
    (requests : B₁.Request ≃ B₂.Request)
    (oldResults :
      VerificationKernel.Mechanics.Transport.TypedResult
          B₁.nonlive B₁.OldLive ≃
        VerificationKernel.Mechanics.Transport.TypedResult
          B₂.nonlive B₂.OldLive)
    (newResults :
      VerificationKernel.Mechanics.Transport.TypedResult
          B₁.nonlive B₁.NewLive ≃
        VerificationKernel.Mechanics.Transport.TypedResult
          B₂.nonlive B₂.NewLive)
    (reasons : B₁.Reason ≃ B₂.Reason) :
    VerificationKernel.Mechanics.Transport.WitnessedSeamFormation
        B₁.comparison B₁.Reason →
      VerificationKernel.Mechanics.Transport.WitnessedSeamFormation
        B₂.comparison B₂.Reason →
      Type (max uState₁ uState₂ uData
        (uAttach₁ + 1) (uAttach₂ + 1)) where
  | undefined (reason : B₁.Reason) :
      SeamFormationEquivalence
        B₁ B₂ requests oldResults newResults reasons
        (.undefined reason) (.undefined (reasons reason))
  | formed
      (A₁ :
        VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
          uAttach₁, uAttach₁, uAttach₁, uAttach₁,
          uAttach₁, uAttach₁, uAttach₁, uAttach₁}
          B₁.comparison)
      (A₂ :
        VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
          uAttach₂, uAttach₂, uAttach₂, uAttach₂,
          uAttach₂, uAttach₂, uAttach₂, uAttach₂}
          B₂.comparison)
      (apex :
        ProvenanceApexEquivalence
          B₁ B₂ A₁ A₂ requests oldResults newResults) :
      SeamFormationEquivalence
        B₁ B₂ requests oldResults newResults reasons
        (.formed A₁) (.formed A₂)

/-- Exact comparison of the literal support-birth package and its formation
status. -/
structure SupportBirthAttachmentEquivalence
    {Y₁ : Type uState₁}
    {Y₂ : Type uState₂}
    {Disposition₁ Disposition₂ : Type uData}
    (B₁ :
      SupportBirthAttachment.{
        uState₁, uData, uAttach₁}
        Y₁ Disposition₁)
    (B₂ :
      SupportBirthAttachment.{
        uState₂, uData, uAttach₂}
        Y₂ Disposition₂)
    (state : Y₁ ≃ Y₂)
    (disposition : Disposition₁ ≃ Disposition₂) where
  tags : B₁.nonlive.Tag ≃ B₂.nonlive.Tag
  payloads :
    ∀ tag,
      B₁.nonlive.Payload tag ≃
        B₂.nonlive.Payload (tags tag)
  requests : B₁.Request ≃ B₂.Request
  oldLive : B₁.OldLive ≃ B₂.OldLive
  newLive : B₁.NewLive ≃ B₂.NewLive
  oldResults :
    VerificationKernel.Mechanics.Transport.TypedResult
        B₁.nonlive B₁.OldLive ≃
      VerificationKernel.Mechanics.Transport.TypedResult
        B₂.nonlive B₂.OldLive
  newResults :
    VerificationKernel.Mechanics.Transport.TypedResult
        B₁.nonlive B₁.NewLive ≃
      VerificationKernel.Mechanics.Transport.TypedResult
        B₂.nonlive B₂.NewLive
  old_endpoint :
    ∀ q,
      oldResults (B₁.comparison.oldEndpoint q) =
        B₂.comparison.oldEndpoint (requests q)
  new_endpoint :
    ∀ q,
      newResults (B₁.comparison.newEndpoint q) =
        B₂.comparison.newEndpoint (requests q)
  old_live_result :
    ∀ x,
      oldResults (.live x) = .live (oldLive x)
  new_live_result :
    ∀ x,
      newResults (.live x) = .live (newLive x)
  old_nonlive_result :
    ∀ tag payload,
      oldResults (.nonlive tag payload) =
        .nonlive (tags tag) (payloads tag payload)
  new_nonlive_result :
    ∀ tag payload,
      newResults (.nonlive tag payload) =
        .nonlive (tags tag) (payloads tag payload)
  nonlive_disposition :
    ∀ tag payload,
      disposition (B₁.nonliveDisposition tag payload) =
        B₂.nonliveDisposition
          (tags tag) (payloads tag payload)
  live_map :
    ∀ x,
      newLive (B₁.comparison.liveMap x) =
        B₂.comparison.liveMap (oldLive x)
  request_state :
    ∀ q,
      state (B₁.requestState q) =
        B₂.requestState (requests q)
  old_live_state :
    ∀ x,
      state (B₁.oldLiveState x) =
        B₂.oldLiveState (oldLive x)
  new_live_state :
    ∀ x,
      state (B₁.newLiveState x) =
        B₂.newLiveState (newLive x)
  reasons : B₁.Reason ≃ B₂.Reason
  formation :
    SeamFormationEquivalence
      B₁ B₂ requests oldResults newResults reasons
        B₁.formation B₂.formation

/-- Equivalence of the actual change-row subtypes selected by two provenance
apices. -/
noncomputable def ProvenanceApexEquivalence.changeRows
    {Y₁ : Type uState₁}
    {Y₂ : Type uState₂}
    {Disposition₁ Disposition₂ : Type uData}
    {B₁ :
      SupportBirthAttachment.{
        uState₁, uData, uAttach₁}
        Y₁ Disposition₁}
    {B₂ :
      SupportBirthAttachment.{
        uState₂, uData, uAttach₂}
        Y₂ Disposition₂}
    {A₁ :
      VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
        uAttach₁, uAttach₁, uAttach₁, uAttach₁,
        uAttach₁, uAttach₁, uAttach₁, uAttach₁}
        B₁.comparison}
    {A₂ :
      VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
        uAttach₂, uAttach₂, uAttach₂, uAttach₂,
        uAttach₂, uAttach₂, uAttach₂, uAttach₂}
        B₂.comparison}
    {requests : B₁.Request ≃ B₂.Request}
    {oldResults :
      VerificationKernel.Mechanics.Transport.TypedResult
          B₁.nonlive B₁.OldLive ≃
        VerificationKernel.Mechanics.Transport.TypedResult
          B₂.nonlive B₂.OldLive}
    {newResults :
      VerificationKernel.Mechanics.Transport.TypedResult
          B₁.nonlive B₁.NewLive ≃
        VerificationKernel.Mechanics.Transport.TypedResult
          B₂.nonlive B₂.NewLive}
    (E :
      ProvenanceApexEquivalence
        B₁ B₂ A₁ A₂ requests oldResults newResults) :
    {row : A₁.Row // row ∈ A₁.ChangeRows} ≃
      {row : A₂.Row // row ∈ A₂.ChangeRows} where
  toFun row :=
    ⟨E.rows row.1, (E.change_row row.1).mp row.2⟩
  invFun row := by
    refine ⟨E.rows.symm row.1, ?_⟩
    apply (E.change_row (E.rows.symm row.1)).mpr
    simpa only [E.rows.apply_symm_apply] using row.2
  left_inv row := by
    apply Subtype.ext
    simp
  right_inv row := by
    apply Subtype.ext
    simp

/-- Exact comparison of the shadow interpretations indexed by the actual
seam-formation constructors.

Undefined compares only to undefined and retains both explicit emptiness
witnesses.  Formed compares only to formed, transports the full provenance
apex, and makes every apex-to-shadow incidence, witness, and provenance map
commute. -/
inductive SeamFormationPresentationEquivalence
    {Y₁ : Type uState₁}
    {Y₂ : Type uState₂}
    {LiteralPath₁ LiteralPath₂ : Type uData}
    {Disposition₁ Disposition₂ : Type uData}
    {Provenance₁ Provenance₂ : Type uData}
    {realize₁ :
      LiteralPath₁ → Y₁ → PathOutcome Y₁ Disposition₁}
    {realize₂ :
      LiteralPath₂ → Y₂ → PathOutcome Y₂ Disposition₂}
    (S₁ :
      PacketAttachmentShadow.{
        uState₁, uData, uAttach₁}
        Y₁ LiteralPath₁ Disposition₁ Provenance₁ realize₁)
    (S₂ :
      PacketAttachmentShadow.{
        uState₂, uData, uAttach₂}
        Y₂ LiteralPath₂ Disposition₂ Provenance₂ realize₂)
    (state : Y₁ ≃ Y₂)
    (literalPath : LiteralPath₁ ≃ LiteralPath₂)
    (disposition : Disposition₁ ≃ Disposition₂)
    (provenance : Provenance₁ ≃ Provenance₂)
    (shadow :
      PacketAttachmentShadowEquivalence
        S₁ S₂ state literalPath disposition provenance)
    (B₁ :
      SupportBirthAttachment.{
        uState₁, uData, uAttach₁}
        Y₁ Disposition₁)
    (B₂ :
      SupportBirthAttachment.{
        uState₂, uData, uAttach₂}
        Y₂ Disposition₂)
    (support :
      SupportBirthAttachmentEquivalence
        B₁ B₂ state disposition) :
    {formation₁ :
      VerificationKernel.Mechanics.Transport.WitnessedSeamFormation
        B₁.comparison B₁.Reason} →
      SeamFormationPresentation S₁ B₁ formation₁ →
    {formation₂ :
      VerificationKernel.Mechanics.Transport.WitnessedSeamFormation
        B₂.comparison B₂.Reason} →
      SeamFormationPresentation S₂ B₂ formation₂ →
      Type (max uState₁ uState₂ uData
        (uAttach₁ + 1) (uAttach₂ + 1)) where
  | undefined
      (reason : B₁.Reason)
      (empty₁ : IsEmpty S₁.SeamRow)
      (empty₂ : IsEmpty S₂.SeamRow) :
      SeamFormationPresentationEquivalence
        S₁ S₂ state literalPath disposition provenance
        shadow B₁ B₂ support
        (.undefined reason empty₁)
        (.undefined (support.reasons reason) empty₂)
  | formed
      (A₁ :
        VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
          uAttach₁, uAttach₁, uAttach₁, uAttach₁,
          uAttach₁, uAttach₁, uAttach₁, uAttach₁}
          B₁.comparison)
      (A₂ :
        VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
          uAttach₂, uAttach₂, uAttach₂, uAttach₂,
          uAttach₂, uAttach₂, uAttach₂, uAttach₂}
          B₂.comparison)
      (presentation₁ :
        FormedSeamShadowPresentation S₁ B₁ A₁)
      (presentation₂ :
        FormedSeamShadowPresentation S₂ B₂ A₂)
      (apex :
        ProvenanceApexEquivalence
          B₁ B₂ A₁ A₂ support.requests
            support.oldResults support.newResults)
      (formation_agrees :
        HEq support.formation
          (SeamFormationEquivalence.formed
            (reasons := support.reasons) A₁ A₂ apex))
      (request_incidence :
        ∀ request,
          shadow.incidences
              (presentation₁.requestIncidence request) =
            presentation₂.requestIncidence
              (support.requests request))
      (request_state_incidence :
        ∀ request,
          state
              (S₁.incidenceState
                (presentation₁.requestIncidence request)) =
            S₂.incidenceState
              (presentation₂.requestIncidence
                (support.requests request)))
      (rows :
        ∀ row,
          shadow.seamRows (presentation₁.rows row) =
            presentation₂.rows (apex.changeRows row))
      (old_witness :
        ∀ row,
          shadow.witnesses (presentation₁.oldWitness row) =
            presentation₂.oldWitness (apex.changeRows row))
      (old_provenance :
        ∀ row value,
          provenance
              (presentation₁.oldProvenance row value) =
            presentation₂.oldProvenance
              (apex.rows row) (apex.oldProvenances row value))
      (new_provenance :
        ∀ row value,
          provenance
              (presentation₁.newProvenance row value) =
            presentation₂.newProvenance
              (apex.rows row) (apex.newProvenances row value)) :
      SeamFormationPresentationEquivalence
        S₁ S₂ state literalPath disposition provenance
        shadow B₁ B₂ support
        (.formed A₁ presentation₁)
        (.formed A₂ presentation₂)

end VerificationKernel.Mechanics.Packet
