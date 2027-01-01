import VerificationKernel.Mechanics.Packet.CompletePacketReflexivity.InternalWitnesses

/-!
# Complete-packet reflexivity: identity law and reflexive/diagonal rectangles

Proves `refl_identityLaw`, `diagonal_rectangle`, and derives `refl_rectangle`
directly as the reflexive specialization of `diagonal_rectangle`.
-/

noncomputable section

universe uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.Internal

namespace CompletePacketEquivalence

/-- The literal complete-packet reflexivity map satisfies the authored
identity law on every primitive packet and attachment map. -/
theorem refl_identityLaw
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    (X :
      DeterministicSystem.{uDoctrine, uState, uDoctrine} D G O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (Open : Type uOpen)
    [DistribLattice Open]
    [BoundedOrder Open]
    (P :
      CompletePacket.{uDoctrine, uState, uScalar, uOpen, uData}
        X c k Open)
    (A :
      PacketAttachmentDiagram.{uState, uData, uAttach}
        (P.state.quotient.target.State c)
        P.pathRecovery.LiteralName
        P.pathRecovery.Disposition
        P.pathRecovery.Provenance
        P.pathRecovery.realize) :
    CompletePacketIdentityLaw
      (CompletePacketEquivalence.refl X c k Open P A) := by
  refine { cellwise := ?_, attachment := ?_ }
  · constructor <;> intros <;> rfl
  · constructor
    all_goals try (intros; rfl)
    · intro apex h
      let witness := formedPresentationWitness A apex h
      exact ⟨{
        rawApex := apex
        closedApex := apex
        rawFormation_index := h
        closedFormation_index := h
        rawPresentation := witness.presentation
        closedPresentation := witness.presentation
        rawPresentation_agrees := witness.agrees
        closedPresentation_agrees := witness.agrees
        rawEdge := ProvenanceApexEquivalence.refl A.seam apex
        targetEdge := ProvenanceApexEquivalence.refl A.seam apex
        sourceEdge := ProvenanceApexEquivalence.refl A.seam apex
        closedEdge := ProvenanceApexEquivalence.refl A.seam apex
        rawFormation := seamFormationRefl_agrees A.seam apex h
        targetFormation := seamFormationRefl_agrees A.seam apex h
        sourceFormation := seamFormationRefl_agrees A.seam apex h
        closedFormation := seamFormationRefl_agrees A.seam apex h
      }⟩
    all_goals
      intro boundary
      have hEdge :=
        formedReflEdge_eq A.seam boundary.rawApex boundary.rawEdge
          ((seamFormationRefl_agrees A.seam boundary.rawApex boundary.rawFormation_index).symm.trans
            boundary.rawFormation)
      rw [hEdge]
      intros
      rfl

/-- Any two composable complete-packet equivalences give a direct rectangle
when the same two-edge route is placed on both sides.  This is reflexivity of
route comparison itself; it neither selects nor defines a composite CPE. -/
theorem diagonal_rectangle
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {source middle target :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (first : source.Equivalence middle)
    (second : middle.Equivalence target) :
    CompletePacketRectangle
      (A := source)
      (B := middle)
      (C := middle)
      (D' := target)
      first second first second := by
  refine { cellwise := ?_, attachment := ?_ }
  · constructor <;> intros <;> rfl
  · constructor
    all_goals try (intros; rfl)
    · intro reasonA reasonB reasonC reasonD hA hB hC hD
      cases (by injection hB.symm.trans hC : reasonB = reasonC)
      let pA := undefinedPresentationWitness source.attachment reasonA hA
      let pB := undefinedPresentationWitness middle.attachment reasonB hB
      let pD := undefinedPresentationWitness target.attachment reasonD hD
      let w1 := undefinedEdgeWitness first reasonA reasonB hA hB
      let w2 := undefinedEdgeWitness second reasonB reasonD hB hD
      exact ⟨{
        reasonA := reasonA, reasonB := reasonB, reasonC := reasonB, reasonD := reasonD
        emptyA := pA.empty, emptyB := pB.empty, emptyC := pB.empty, emptyD := pD.empty
        presentationA_agrees := pA.agrees, presentationB_agrees := pB.agrees
        presentationC_agrees := pB.agrees, presentationD_agrees := pD.agrees
        topReason := w1.reason_agrees, rightReason := w2.reason_agrees
        leftReason := w1.reason_agrees, bottomReason := w2.reason_agrees
        topFormation := w1.formation_agrees, rightFormation := w2.formation_agrees
        leftFormation := w1.formation_agrees, bottomFormation := w2.formation_agrees
      }⟩
    · intro apexA apexB apexC apexD hA hB hC hD
      cases (by injection hB.symm.trans hC : apexB = apexC)
      let pA := formedPresentationWitness source.attachment apexA hA
      let pB := formedPresentationWitness middle.attachment apexB hB
      let pD := formedPresentationWitness target.attachment apexD hD
      let w1 := formedEdgeWitness first apexA apexB hA hB
      let w2 := formedEdgeWitness second apexB apexD hB hD
      exact ⟨{
        apexA := apexA, apexB := apexB, apexC := apexB, apexD := apexD
        formationA_index := hA, formationB_index := hB
        formationC_index := hB, formationD_index := hD
        presentationA := pA.presentation, presentationB := pB.presentation
        presentationC := pB.presentation, presentationD := pD.presentation
        presentationA_agrees := pA.agrees, presentationB_agrees := pB.agrees
        presentationC_agrees := pB.agrees, presentationD_agrees := pD.agrees
        topEdge := w1.apex, rightEdge := w2.apex
        leftEdge := w1.apex, bottomEdge := w2.apex
        topFormation := w1.agrees, rightFormation := w2.agrees
        leftFormation := w1.agrees, bottomFormation := w2.agrees
      }⟩
    all_goals
      intro boundary
      rcases boundary with
        ⟨apexA, apexB, apexC, apexD, _, hB, hC, _, _, _, _, _, _, _, _, _,
         topEdge, rightEdge, leftEdge, bottomEdge, topF, rightF, leftF, bottomF⟩
      cases (by injection hB.symm.trans hC : apexB = apexC)
      cases eq_of_heq (topF.symm.trans leftF)
      cases eq_of_heq (rightF.symm.trans bottomF)
      intros
      rfl

/-- The four-edge rectangle whose every edge is literal complete-packet
reflexivity.  This is a direct primitive-map certificate, not a use of a
global composition operation on heterogeneous packet equivalences. -/
theorem refl_rectangle
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    (X :
      DeterministicSystem.{uDoctrine, uState, uDoctrine} D G O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (Open : Type uOpen)
    [DistribLattice Open]
    [BoundedOrder Open]
    (P :
      CompletePacket.{uDoctrine, uState, uScalar, uOpen, uData}
        X c k Open)
    (A :
      PacketAttachmentDiagram.{uState, uData, uAttach}
        (P.state.quotient.target.State c)
        P.pathRecovery.LiteralName
        P.pathRecovery.Disposition
        P.pathRecovery.Provenance
        P.pathRecovery.realize) :
    let presentation :=
      CompletePacketPresentation.ofData X c k Open P A
    CompletePacketRectangle
      (A := presentation)
      (B := presentation)
      (C := presentation)
      (D' := presentation)
      (CompletePacketEquivalence.refl X c k Open P A)
      (CompletePacketEquivalence.refl X c k Open P A)
      (CompletePacketEquivalence.refl X c k Open P A)
      (CompletePacketEquivalence.refl X c k Open P A) :=
  diagonal_rectangle
    (source := CompletePacketPresentation.ofData X c k Open P A)
    (middle := CompletePacketPresentation.ofData X c k Open P A)
    (target := CompletePacketPresentation.ofData X c k Open P A)
    (CompletePacketEquivalence.refl X c k Open P A)
    (CompletePacketEquivalence.refl X c k Open P A)

end CompletePacketEquivalence

end VerificationKernel.Mechanics.Packet
