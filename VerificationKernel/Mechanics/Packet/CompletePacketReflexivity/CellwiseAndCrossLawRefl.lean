import VerificationKernel.Mechanics.Packet.CompletePacketReflexivity.SeamAndDiagramRefl

/-!
# Complete-packet reflexivity: cellwise, cross-law, and presentation reflexivity

Literal reflexivity for `CellwisePacketEquivalence`, `PacketCrossLawData`,
`CompletePacketEquivalence`, and bundled `CompletePacketPresentation`.
-/

noncomputable section

universe uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core

namespace CellwisePacketEquivalence

/-- Literal identity on every primitive complete-packet cell. -/
def refl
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
        X c k Open) :
    CellwisePacketEquivalence
      X X c k Open Open P P where
  rawState := Equiv.refl _
  state := Equiv.refl _
  currentValues := Equiv.refl _
  behavioral := AlgEquiv.refl
  formula := AlgEquiv.refl
  base := AlgEquiv.refl
  behavioralMarks := Equiv.refl _
  formulaMarks := Equiv.refl _
  baseMarks := Equiv.refl _
  observation := LinearEquiv.refl k _
  selected := LinearEquiv.refl k _
  future := LinearEquiv.refl k _
  behavioral_pullback := fun _ _ => rfl
  formula_pullback := fun _ _ => rfl
  base_pullback := fun _ _ => rfl
  observation_pullback := fun _ _ => rfl
  selected_pullback := fun _ _ => rfl
  future_pullback := fun _ _ => rfl
  seeds := Equiv.refl _
  actions := Equiv.refl _
  operationalOpens := OrderIso.refl _
  operational_carrier := fun _ => rfl
  outcomeStrata := Equiv.refl _
  observationState := {
    toEquiv := Equiv.refl _
    continuous_toFun := @continuous_id _ P.observationTopology.topology
    continuous_invFun := @continuous_id _ P.observationTopology.topology
  }
  observation_state := rfl
  observationBasics := Equiv.refl _
  literalPaths := Equiv.refl _
  dispositions := Equiv.refl _
  histories := fun _ _ => Equiv.refl _
  provenances := Equiv.refl _
  recoveries := Equiv.refl _

end CellwisePacketEquivalence

namespace PacketCrossLawData

/-- Every cross-cell incidence commutes for the literal cellwise identity. -/
theorem refl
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
        X c k Open) :
    PacketCrossLawData
      X X c k Open Open P P
        (CellwisePacketEquivalence.refl X c k Open P) := by
  constructor
  all_goals try (intros; rfl)
  · intro a y
    change Option.map id (P.operationalFrame.stateAction a y) = P.operationalFrame.stateAction a y
    simp
  · intro p y
    change P.pathRecovery.realize p y =
      (P.pathRecovery.realize p y).mapAcross (Equiv.refl _) (Equiv.refl _)
    cases P.pathRecovery.realize p y <;> rfl
  · intro p y h
    change P.pathRecovery.historyOutcome h =
      (P.pathRecovery.historyOutcome h).mapAcross (Equiv.refl _) (Equiv.refl _)
    cases P.pathRecovery.historyOutcome h <;> rfl

end PacketCrossLawData

namespace CompletePacketEquivalence

/-- The actual complete-packet identity, including all packet cells,
cross-laws, and the separately supplied full attachment diagram. -/
def refl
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
    CompletePacketEquivalence
      X X c k Open Open P P A A where
  cellwise := CellwisePacketEquivalence.refl X c k Open P
  cross := PacketCrossLawData.refl X c k Open P
  attachment := PacketAttachmentDiagramEquivalence.refl A

end CompletePacketEquivalence

namespace CompletePacketPresentation

/-- Bundle already selected complete-packet data as one varying-transport
endpoint.  No data are recomputed or forgotten. -/
def ofData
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
    CompletePacketPresentation.{
      uDoctrine, uState, uScalar, uOpen, uData, uAttach}
      (G := G) (O := O) c k where
  system := X
  Open := Open
  openDistribLattice := inferInstance
  openBoundedOrder := inferInstance
  packet := P
  attachment := A

/-- Literal complete-packet reflexivity at one bundled presentation. -/
noncomputable def refl
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (presentation :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k) :
    presentation.Equivalence presentation :=
  CompletePacketEquivalence.refl
    presentation.system c k presentation.Open
    presentation.packet presentation.attachment

end CompletePacketPresentation

end VerificationKernel.Mechanics.Packet
