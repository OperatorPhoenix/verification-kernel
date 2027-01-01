import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.DiagramAndCellwiseEquivalence

/-!
# Complete-packet equivalence: cross-laws and complete comparison

Cross-cell incidence laws (`PacketCrossLawData`), the three-layer
`CompletePacketEquivalence`, and the cellwise projection from
`FiniteClopenInterchangeCandidate.ExactInterchange`.
-/

noncomputable section

universe
  uDoctrine uState₁ uState₂ uScalar uOpen₁ uOpen₂ uData
  uAttach₁ uAttach₂
  uGlobalState uLocalState uI uK

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-! ## Full packet cross-laws -/

/-- The commuting data which upgrades unrelated cellwise equivalences to one
complete-packet comparison.

Every equation is directional.  Algebra, module, and frame laws are written
as pullback equations, while names and realized paths move covariantly.
These fields include the cross-cell incidences retained by `CompletePacket`;
they are not consequences of the component equivalences alone. -/
structure PacketCrossLawData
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
    (P₁ :
      CompletePacket.{uDoctrine, uState₁, uScalar, uOpen₁, uData}
        X₁ c k Open₁)
    (P₂ :
      CompletePacket.{uDoctrine, uState₂, uScalar, uOpen₂, uData}
        X₂ c k Open₂)
    (E :
      CellwisePacketEquivalence
        X₁ X₂ c k Open₁ Open₂ P₁ P₂) : Prop where
  quotient_projection :
    ∀ x : X₁.State c,
      E.state (P₁.state.quotient.projection.toState c x) =
        P₂.state.quotient.projection.toState c (E.rawState x)
  current_output :
    ∀ x : X₁.State c,
      E.currentValues (P₁.currentOutput.read x) =
        P₂.currentOutput.read (E.rawState x)
  behavioral_mark :
    ∀ m : P₁.algebra.BehavioralMark,
      E.behavioral.symm (P₁.algebra.behavioralMark m) =
        P₂.algebra.behavioralMark (E.behavioralMarks m)
  formula_mark :
    ∀ m : P₁.algebra.FormulaMark,
      E.formula.symm (P₁.algebra.formulaMark m) =
        P₂.algebra.formulaMark (E.formulaMarks m)
  base_mark :
    ∀ m : P₁.algebra.BaseMark,
      E.base.symm (P₁.algebra.baseMark m) =
        P₂.algebra.baseMark (E.baseMarks m)
  behavioral_formula_incidence :
    ∀ f : P₂.algebra.behavioral,
      E.formula
          ⟨f.1, P₂.algebra.behavioral_le_formula f.property⟩ =
        ⟨(E.behavioral f).1,
          P₁.algebra.behavioral_le_formula
            (E.behavioral f).property⟩
  base_formula_incidence :
    ∀ f : P₂.algebra.base,
      E.formula
          ⟨f.1, P₂.algebra.base_le_formula f.property⟩ =
        ⟨(E.base f).1,
          P₁.algebra.base_le_formula (E.base f).property⟩
  observation_selected_incidence :
    ∀ f : P₂.moduleCell.observation,
      E.selected
          ⟨f.1, P₂.moduleCell.observation_le_selected f.property⟩ =
        ⟨(E.observation f).1,
          P₁.moduleCell.observation_le_selected
            (E.observation f).property⟩
  selected_future_incidence :
    ∀ f : P₂.moduleCell.selected,
      E.future
          ⟨f.1, P₂.moduleCell.selected_le_future f.property⟩ =
        ⟨(E.selected f).1,
          P₁.moduleCell.selected_le_future (E.selected f).property⟩
  future_formula_incidence :
    ∀ f : P₂.moduleCell.future,
      E.formula
          ⟨f.1, P₂.futureModule_le_formula f.property⟩ =
        ⟨(E.future f).1,
          P₁.futureModule_le_formula (E.future f).property⟩
  seed :
    ∀ s : P₁.moduleCell.SeedName,
      E.selected.symm (P₁.moduleCell.seed s) =
        P₂.moduleCell.seed (E.seeds s)
  action_on_functions :
    ∀ (a : P₁.moduleCell.Action)
      (f : P₂.state.quotient.target.State c → k)
      (y : P₁.state.quotient.target.State c),
      P₂.moduleCell.action (E.actions a) f (E.state y) =
        P₁.moduleCell.action a (fun z => f (E.state z)) y
  action_on_states :
    ∀ (a : P₁.moduleCell.Action)
      (y : P₁.state.quotient.target.State c),
      Option.map E.state
          (P₁.operationalFrame.stateAction a y) =
        P₂.operationalFrame.stateAction (E.actions a) (E.state y)
  operational_inverse_image :
    ∀ (a : P₁.moduleCell.Action) (U : Open₂),
      E.operationalOpens
          (P₂.operationalFrame.inverseImage (E.actions a) U) =
        P₁.operationalFrame.inverseImage a (E.operationalOpens U)
  outcome_open :
    ∀ s : P₁.operationalFrame.OutcomeStratum,
      E.operationalOpens
          (P₂.operationalFrame.outcomeOpen (E.outcomeStrata s)) =
        P₁.operationalFrame.outcomeOpen s
  frame_action :
    ∀ (U : Open₂)
      (f : P₂.state.quotient.target.State c → k)
      (y : P₁.state.quotient.target.State c),
      P₁.operationalFrame.frameAction
          (E.operationalOpens U)
          (fun z => f (E.state z)) y =
        P₂.operationalFrame.frameAction U f (E.state y)
  observation_basic :
    ∀ U : P₁.observationTopology.BasicObservationOpen,
      P₁.observationTopology.basicCarrier U =
        E.state ⁻¹'
          P₂.observationTopology.basicCarrier
            (E.observationBasics U)
  path_identity :
    E.literalPaths P₁.pathRecovery.identity =
      P₂.pathRecovery.identity
  path_compose :
    ∀ second first,
      E.literalPaths
          (P₁.pathRecovery.compose second first) =
        P₂.pathRecovery.compose
          (E.literalPaths second) (E.literalPaths first)
  typed_path :
    ∀ p,
      P₂.pathRecovery.typedPath (E.literalPaths p) =
        P₁.pathRecovery.typedPath p
  path_action :
    ∀ p,
      E.actions (P₁.pathAction p) =
        P₂.pathAction (E.literalPaths p)
  path_realization :
    ∀ (p : P₁.pathRecovery.LiteralName)
      (y : P₁.state.quotient.target.State c),
      P₂.pathRecovery.realize (E.literalPaths p) (E.state y) =
        (P₁.pathRecovery.realize p y).mapAcross
          E.state E.dispositions
  history_outcome :
    ∀ (p : P₁.pathRecovery.LiteralName)
      (y : P₁.state.quotient.target.State c)
      (h : P₁.pathRecovery.History p y),
      P₂.pathRecovery.historyOutcome (E.histories p y h) =
        (P₁.pathRecovery.historyOutcome h).mapAcross
          E.state E.dispositions
  provenance_identity :
    E.provenances P₁.pathRecovery.provenanceIdentity =
      P₂.pathRecovery.provenanceIdentity
  provenance_compose :
    ∀ second first,
      E.provenances
          (P₁.pathRecovery.provenanceComp second first) =
        P₂.pathRecovery.provenanceComp
          (E.provenances second) (E.provenances first)
  path_provenance :
    ∀ p,
      E.provenances (P₁.pathRecovery.provenance p) =
        P₂.pathRecovery.provenance (E.literalPaths p)
  recovery_forward :
    ∀ r,
      E.literalPaths (P₁.pathRecovery.recoveryForward r) =
        P₂.pathRecovery.recoveryForward (E.recoveries r)
  recovery_backward :
    ∀ r,
      E.literalPaths (P₁.pathRecovery.recoveryBackward r) =
        P₂.pathRecovery.recoveryBackward (E.recoveries r)
  recovery_domain :
    ∀ r,
      P₁.pathRecovery.recoveryDomain r =
        E.state ⁻¹'
          P₂.pathRecovery.recoveryDomain (E.recoveries r)
  behavioral_path :
    ∀ (p : P₁.pathRecovery.LiteralName)
      (f : P₂.algebra.behavioral),
      E.behavioral
          ⟨P₂.moduleCell.action
              (P₂.pathAction (E.literalPaths p)) f,
            P₂.path_preserves_behavioral
              (E.literalPaths p) f f.property⟩ =
        ⟨P₁.moduleCell.action
            (P₁.pathAction p) (E.behavioral f),
          P₁.path_preserves_behavioral
            p (E.behavioral f) (E.behavioral f).property⟩
  formula_path :
    ∀ (p : P₁.pathRecovery.LiteralName)
      (f : P₂.algebra.formula),
      E.formula
          ⟨P₂.moduleCell.action
              (P₂.pathAction (E.literalPaths p)) f,
            P₂.path_preserves_formula
              (E.literalPaths p) f f.property⟩ =
        ⟨P₁.moduleCell.action
            (P₁.pathAction p) (E.formula f),
          P₁.path_preserves_formula
            p (E.formula f) (E.formula f).property⟩
  base_path :
    ∀ (p : P₁.pathRecovery.LiteralName)
      (f : P₂.algebra.base),
      E.base
          ⟨P₂.moduleCell.action
              (P₂.pathAction (E.literalPaths p)) f,
            P₂.path_preserves_base
              (E.literalPaths p) f f.property⟩ =
        ⟨P₁.moduleCell.action
            (P₁.pathAction p) (E.base f),
          P₁.path_preserves_base
            p (E.base f) (E.base f).property⟩

/-! ## Complete equivalence -/

/-- A complete packet equivalence is cellwise invertible, preserves every
selected packet cross-law, and transports the separately supplied F3
attachment diagram.

The attachment diagrams are parameters rather than fields synthesized from
the packets.  This keeps formation failure distinct from an empty attachment
and prevents a state isomorphism from manufacturing witnesses or receipts. -/
structure CompletePacketEquivalence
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
    (P₁ :
      CompletePacket.{uDoctrine, uState₁, uScalar, uOpen₁, uData}
        X₁ c k Open₁)
    (P₂ :
      CompletePacket.{uDoctrine, uState₂, uScalar, uOpen₂, uData}
        X₂ c k Open₂)
    (A₁ :
      PacketAttachmentDiagram.{
        uState₁, uData, uAttach₁}
        (P₁.state.quotient.target.State c)
        P₁.pathRecovery.LiteralName
        P₁.pathRecovery.Disposition
        P₁.pathRecovery.Provenance
        P₁.pathRecovery.realize)
    (A₂ :
      PacketAttachmentDiagram.{
        uState₂, uData, uAttach₂}
        (P₂.state.quotient.target.State c)
        P₂.pathRecovery.LiteralName
        P₂.pathRecovery.Disposition
        P₂.pathRecovery.Provenance
        P₂.pathRecovery.realize) where
  cellwise :
    CellwisePacketEquivalence
      X₁ X₂ c k Open₁ Open₂ P₁ P₂
  cross :
    PacketCrossLawData
      X₁ X₂ c k Open₁ Open₂ P₁ P₂ cellwise
  attachment :
    PacketAttachmentDiagramEquivalence
      A₁ A₂ cellwise.state cellwise.literalPaths
        cellwise.dispositions cellwise.provenances

/-! ## Projection from the exact finite-clopen comparison -/

namespace FiniteClopenInterchangeCandidate.ExactInterchange

variable
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {globalSystem :
      DeterministicSystem.{uDoctrine, uGlobalState, uDoctrine} D G O}
    {localSystem :
      DeterministicSystem.{uDoctrine, uLocalState, uDoctrine} D G O}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {K : Type uK}
    [TopologicalSpace K]
    [CompactSpace K]
    [T2Space K]
    {B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K}
    [Finite B]
    {I : Type uI}
    [Fintype I]
    {chart : I → B}
    {globalPacket :
      CompletePacket.{uDoctrine, uGlobalState, uScalar, uK, uData}
        globalSystem c k B}
    {localPacket :
      CompletePacket.{
        uDoctrine, uLocalState, uScalar, max uI uK, uData}
        localSystem c k (FiniteClopenLocalFrame B chart)}
    {C :
      FiniteClopenInterchangeCandidate
        globalSystem localSystem c k K B I chart
        globalPacket localPacket}

/-- Forget an exact finite-clopen interchange to its mixed-variance
cellwise packet equivalences.

This is a projection, not a new F3 proof.  `ExactInterchange` supplies no
carrier-changing attachment diagram, so there is intentionally no automatic
constructor here for `CompletePacketEquivalence`. -/
noncomputable def toCellwisePacketEquivalence
    (E : C.ExactInterchange) :
    CellwisePacketEquivalence
      globalSystem localSystem c k
      B (FiniteClopenLocalFrame B chart)
      globalPacket localPacket where
  rawState := C.stateFork.sourceState
  state := E.state
  currentValues := E.currentValues
  behavioral := E.behavioral
  formula := E.formula
  base := E.base
  behavioralMarks := E.behavioralMarks
  formulaMarks := E.formulaMarks
  baseMarks := E.baseMarks
  observation := E.observation
  selected := E.selected
  future := E.future
  behavioral_pullback := C.behavioralEquiv_apply E.exact
  formula_pullback := C.formulaEquiv_apply E.exact
  base_pullback := C.baseEquiv_apply E.exact
  observation_pullback := C.observationEquiv_apply E.exact
  selected_pullback := C.selectedEquiv_apply E.exact
  future_pullback := C.futureEquiv_apply E.exact
  seeds := E.seeds
  actions := E.actions
  operationalOpens := C.frameEquiv.symm
  operational_carrier := by
    intro U
    simpa using
      E.exact.operational_carrier (C.frameEquiv.symm U)
  outcomeStrata := E.outcomeStrata
  observationState := E.observationState
  observation_state := rfl
  observationBasics := E.observationBasics
  literalPaths := E.legalPaths
  dispositions := E.dispositions
  histories := E.histories
  provenances := E.provenances
  recoveries := E.recoveries

end FiniteClopenInterchangeCandidate.ExactInterchange

end VerificationKernel.Mechanics.Packet
