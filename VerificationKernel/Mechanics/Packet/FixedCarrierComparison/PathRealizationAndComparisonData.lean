import VerificationKernel.Mechanics.Packet.FixedCarrierComparison.EffectiveQuotientAndStateMap

/-!
# Fixed-carrier packet comparison: path realization and comparison data

Literal path realization laws, elementary component pullbacks, and the
packet-conservative `FixedCarrierPacketComparison` structure.
-/

noncomputable section

universe uSemantic uState uScalar uFineOpen uCoarseOpen uData

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-! ## Literal path realization and elementary component laws -/

/-- Regard one old live edge as the same ambient edge in the finer roster. -/
def realizeLiveEdge
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    (u : GeneratorRoster.Inclusion G H)
    {c : D.Color}
    (edge : LiveEdge G c) :
    LiveEdge H c where
  generator := u.mapGenerator edge.generator
  tag := edge.tag

@[simp] theorem realizeLiveEdge_refl
    {D : OutcomeDoctrine.{uSemantic}}
    {G : GeneratorRoster D}
    {c : D.Color}
    (edge : LiveEdge G c) :
    realizeLiveEdge (GeneratorRoster.Inclusion.refl G) edge = edge := by
  cases edge with
  | mk generator tag =>
      cases generator
      rfl

@[simp] theorem realizeLiveEdge_trans
    {D : OutcomeDoctrine.{uSemantic}}
    {G H K : GeneratorRoster D}
    (u : GeneratorRoster.Inclusion G H)
    (v : GeneratorRoster.Inclusion H K)
    {c : D.Color}
    (edge : LiveEdge G c) :
    realizeLiveEdge (u.trans v) edge =
      realizeLiveEdge v (realizeLiveEdge u edge) := by
  cases edge with
  | mk generator tag =>
      cases generator
      rfl

/-- Literal legal-path realization along a roster inclusion. -/
def realizePath
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    (u : GeneratorRoster.Inclusion G H) :
    {c d : D.Color} → Path G c d → Path H c d
  | _, _, .nil c => .nil c
  | _, _, .cons edge tail =>
      .cons (realizeLiveEdge u edge) (realizePath u tail)

@[simp] theorem realizePath_nil
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    (u : GeneratorRoster.Inclusion G H)
    (c : D.Color) :
    realizePath u (.nil c) = .nil c :=
  rfl

@[simp] theorem realizePath_comp
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    (u : GeneratorRoster.Inclusion G H)
    {c d e : D.Color}
    (second : Path G d e)
    (first : Path G c d) :
    realizePath u (Path.comp second first) =
      Path.comp (realizePath u second) (realizePath u first) := by
  induction first with
  | nil _ =>
      rfl
  | cons edge tail ih =>
      exact congrArg (fun p => Path.cons (realizeLiveEdge u edge) p)
        (ih second)

@[simp] theorem realizePath_refl
    {D : OutcomeDoctrine.{uSemantic}}
    {G : GeneratorRoster D}
    {c d : D.Color}
    (path : Path G c d) :
    realizePath (GeneratorRoster.Inclusion.refl G) path = path := by
  induction path with
  | nil _ =>
      rfl
  | cons edge tail ih =>
      simp only [realizePath]
      exact congrArg (fun p => Path.cons edge p) ih

@[simp] theorem realizePath_trans
    {D : OutcomeDoctrine.{uSemantic}}
    {G H K : GeneratorRoster D}
    (u : GeneratorRoster.Inclusion G H)
    (v : GeneratorRoster.Inclusion H K)
    {c d : D.Color}
    (path : Path G c d) :
    realizePath (u.trans v) path =
      realizePath v (realizePath u path) := by
  induction path with
  | nil _ =>
      rfl
  | cons edge tail ih =>
      simp only [realizePath]
      exact congrArg
        (fun p =>
          Path.cons
            (realizeLiveEdge v (realizeLiveEdge u edge)) p) ih

/-- Map a totalized path outcome along state and disposition maps. -/
def PathOutcome.map
    {Y Z : Type uState}
    {Disposition₁ Disposition₂ : Type uData}
    (stateMap : Y → Z)
    (dispositionMap : Disposition₁ → Disposition₂) :
    PathOutcome Y Disposition₁ →
      PathOutcome Z Disposition₂
  | .live y => .live (stateMap y)
  | .stopped d => .stopped (dispositionMap d)

@[simp] theorem PathOutcome.map_id
    {Y : Type uState}
    {Disposition : Type uData}
    (result : PathOutcome Y Disposition) :
    result.map id id = result := by
  cases result <;> rfl

@[simp] theorem PathOutcome.map_comp
    {X Y Z : Type uState}
    {Disposition₁ Disposition₂ Disposition₃ : Type uData}
    (stateFirst : X → Y)
    (stateSecond : Y → Z)
    (dispositionFirst : Disposition₁ → Disposition₂)
    (dispositionSecond : Disposition₂ → Disposition₃)
    (result : PathOutcome X Disposition₁) :
    (result.map stateFirst dispositionFirst).map
        stateSecond dispositionSecond =
      result.map
        (stateSecond ∘ stateFirst)
        (dispositionSecond ∘ dispositionFirst) := by
  cases result <;> rfl

/-- Ordinary inverse image of scalar functions along a state map. -/
def pullbackFunction
    {Y Z : Type uState}
    {k : Type uScalar}
    (stateMap : Y → Z)
    (f : Z → k) :
    Y → k :=
  f ∘ stateMap

@[simp] theorem pullbackFunction_id
    {Y : Type uState}
    {k : Type uScalar}
    (f : Y → k) :
    pullbackFunction id f = f := by
  funext y
  rfl

@[simp] theorem pullbackFunction_comp
    {X Y Z : Type uState}
    {k : Type uScalar}
    (first : X → Y)
    (second : Y → Z)
    (f : Z → k) :
    pullbackFunction first (pullbackFunction second f) =
      pullbackFunction (second ∘ first) f := by
  funext x
  rfl

/-! ## Packet-conservative preservation data -/

/-- Separately supplied preservation data for the forced state comparison.

Nothing in this structure asserts that a comparison exists for every roster
inclusion.  The state map is canonical, but every other component below is
additional packet-conservativity data with its declared variance. -/
structure FixedCarrierPacketComparison
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}
    (u : DeterministicSystem.Grammar.Inclusion G H)
    (X : DeterministicSystem.{uSemantic, uState, uSemantic} D H O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (FineOpen : Type uFineOpen)
    [DistribLattice FineOpen]
    [BoundedOrder FineOpen]
    (CoarseOpen : Type uCoarseOpen)
    [DistribLattice CoarseOpen]
    [BoundedOrder CoarseOpen]
    (fine :
      CompletePacket.{uSemantic, uState, uScalar, uFineOpen, uData}
        X c k FineOpen)
    (coarse :
      CompletePacket.{uSemantic, uState, uScalar, uCoarseOpen, uData}
        (u.reduct X) c k CoarseOpen) where
  behavioralPullback :
    coarse.algebra.behavioral →ₐ[k] fine.algebra.behavioral
  behavioralPullback_apply :
    ∀ f y,
      (behavioralPullback f).1 y =
        f.1 (packetStateMap
          u X c k FineOpen CoarseOpen fine coarse y)
  formulaPullback :
    coarse.algebra.formula →ₐ[k] fine.algebra.formula
  formulaPullback_apply :
    ∀ f y,
      (formulaPullback f).1 y =
        f.1 (packetStateMap
          u X c k FineOpen CoarseOpen fine coarse y)
  basePullback :
    coarse.algebra.base →ₐ[k] fine.algebra.base
  basePullback_apply :
    ∀ f y,
      (basePullback f).1 y =
        f.1 (packetStateMap
          u X c k FineOpen CoarseOpen fine coarse y)
  observationPullback :
    coarse.moduleCell.observation →ₗ[k]
      fine.moduleCell.observation
  observationPullback_apply :
    ∀ f y,
      (observationPullback f).1 y =
        f.1 (packetStateMap
          u X c k FineOpen CoarseOpen fine coarse y)
  selectedPullback :
    coarse.moduleCell.selected →ₗ[k] fine.moduleCell.selected
  selectedPullback_apply :
    ∀ f y,
      (selectedPullback f).1 y =
        f.1 (packetStateMap
          u X c k FineOpen CoarseOpen fine coarse y)
  futurePullback :
    coarse.moduleCell.future →ₗ[k] fine.moduleCell.future
  futurePullback_apply :
    ∀ f y,
      (futurePullback f).1 y =
        f.1 (packetStateMap
          u X c k FineOpen CoarseOpen fine coarse y)
  seedMap :
    coarse.moduleCell.SeedName → fine.moduleCell.SeedName
  seed_preservation :
    ∀ s,
      selectedPullback (coarse.moduleCell.seed s) =
        fine.moduleCell.seed (seedMap s)
  actionMap :
    coarse.moduleCell.Action → fine.moduleCell.Action
  action_intertwines_future :
    ∀ a (f : coarse.moduleCell.future) y,
      (futurePullback
          ⟨coarse.moduleCell.action a f,
            coarse.moduleCell.future_stable a f f.property⟩).1 y =
        fine.moduleCell.action (actionMap a) (futurePullback f) y
  behavioralMarkMap :
    coarse.algebra.BehavioralMark →
      fine.algebra.BehavioralMark
  behavioral_mark_preservation :
    ∀ m,
      behavioralPullback (coarse.algebra.behavioralMark m) =
        fine.algebra.behavioralMark (behavioralMarkMap m)
  formulaMarkMap :
    coarse.algebra.FormulaMark → fine.algebra.FormulaMark
  formula_mark_preservation :
    ∀ m,
      formulaPullback (coarse.algebra.formulaMark m) =
        fine.algebra.formulaMark (formulaMarkMap m)
  baseMarkMap :
    coarse.algebra.BaseMark → fine.algebra.BaseMark
  base_mark_preservation :
    ∀ m,
      basePullback (coarse.algebra.baseMark m) =
        fine.algebra.baseMark (baseMarkMap m)
  operationalOpenMap : CoarseOpen → FineOpen
  operational_top :
    operationalOpenMap ⊤ = ⊤
  operational_bot :
    operationalOpenMap ⊥ = ⊥
  operational_inf :
    ∀ U V,
      operationalOpenMap (U ⊓ V) =
        operationalOpenMap U ⊓ operationalOpenMap V
  operational_sup :
    ∀ U V,
      operationalOpenMap (U ⊔ V) =
        operationalOpenMap U ⊔ operationalOpenMap V
  operational_carrier :
    ∀ U,
      fine.operationalFrame.carrier (operationalOpenMap U) =
        packetStateMap
            u X c k FineOpen CoarseOpen fine coarse ⁻¹'
          coarse.operationalFrame.carrier U
  outcomeStratumMap :
    coarse.operationalFrame.OutcomeStratum →
      fine.operationalFrame.OutcomeStratum
  outcome_stratum_preservation :
    ∀ s,
      operationalOpenMap (coarse.operationalFrame.outcomeOpen s) =
        fine.operationalFrame.outcomeOpen (outcomeStratumMap s)
  operational_inverseImage :
    ∀ a U,
      operationalOpenMap
          (coarse.operationalFrame.inverseImage a U) =
        fine.operationalFrame.inverseImage
          (actionMap a) (operationalOpenMap U)
  observationOpenMap :
    coarse.observationTopology.BasicObservationOpen →
      fine.observationTopology.BasicObservationOpen
  observation_basic_preservation :
    ∀ U,
      fine.observationTopology.basicCarrier
          (observationOpenMap U) =
        packetStateMap
            u X c k FineOpen CoarseOpen fine coarse ⁻¹'
          coarse.observationTopology.basicCarrier U
  observation_preimage_open :
    ∀ U : Set (coarse.state.quotient.target.State c),
      coarse.observationTopology.topology.IsOpen U →
        fine.observationTopology.topology.IsOpen
          (packetStateMap
              u X c k FineOpen CoarseOpen fine coarse ⁻¹' U)
  legalPath :
    coarse.pathRecovery.LiteralName →
      fine.pathRecovery.LiteralName
  legalPath_identity :
    legalPath coarse.pathRecovery.identity =
      fine.pathRecovery.identity
  legalPath_compose :
    ∀ second first,
      legalPath (coarse.pathRecovery.compose second first) =
        fine.pathRecovery.compose
          (legalPath second) (legalPath first)
  legalPath_typed :
    ∀ p,
      fine.pathRecovery.typedPath (legalPath p) =
        realizePath u (coarse.pathRecovery.typedPath p)
  pathAction_preservation :
    ∀ p,
      actionMap (coarse.pathAction p) =
        fine.pathAction (legalPath p)
  dispositionMap :
    fine.pathRecovery.Disposition →
      coarse.pathRecovery.Disposition
  path_realization_recovery :
    ∀ p y,
      coarse.pathRecovery.realize p
          (packetStateMap
            u X c k FineOpen CoarseOpen fine coarse y) =
        (fine.pathRecovery.realize (legalPath p) y).map
          (packetStateMap
            u X c k FineOpen CoarseOpen fine coarse)
          dispositionMap
  historyRecovery :
    ∀ p y,
      fine.pathRecovery.History (legalPath p) y →
        coarse.pathRecovery.History p
          (packetStateMap
            u X c k FineOpen CoarseOpen fine coarse y)
  history_outcome_recovery :
    ∀ p y (h : fine.pathRecovery.History (legalPath p) y),
      coarse.pathRecovery.historyOutcome (historyRecovery p y h) =
        (fine.pathRecovery.historyOutcome h).map
          (packetStateMap
            u X c k FineOpen CoarseOpen fine coarse)
          dispositionMap
  recoveryLift :
    coarse.pathRecovery.Recovery →
      fine.pathRecovery.Recovery
  recovery_forward_preservation :
    ∀ r,
      fine.pathRecovery.recoveryForward (recoveryLift r) =
        legalPath (coarse.pathRecovery.recoveryForward r)
  recovery_backward_preservation :
    ∀ r,
      fine.pathRecovery.recoveryBackward (recoveryLift r) =
        legalPath (coarse.pathRecovery.recoveryBackward r)
  recovery_domain_preservation :
    ∀ r,
      fine.pathRecovery.recoveryDomain (recoveryLift r) =
        packetStateMap
            u X c k FineOpen CoarseOpen fine coarse ⁻¹'
          coarse.pathRecovery.recoveryDomain r
  provenanceMap :
    coarse.pathRecovery.Provenance →
      fine.pathRecovery.Provenance
  provenance_identity :
    provenanceMap coarse.pathRecovery.provenanceIdentity =
      fine.pathRecovery.provenanceIdentity
  provenance_compose :
    ∀ second first,
      provenanceMap
          (coarse.pathRecovery.provenanceComp second first) =
        fine.pathRecovery.provenanceComp
          (provenanceMap second) (provenanceMap first)
  legalPath_provenance :
    ∀ p,
      fine.pathRecovery.provenance (legalPath p) =
        provenanceMap (coarse.pathRecovery.provenance p)
  currentValueMap :
    fine.currentOutput.Value → coarse.currentOutput.Value
  currentOutput_exact :
    ∀ x : X.State c,
      currentValueMap (fine.currentOutput.read x) =
        coarse.currentOutput.read x

end VerificationKernel.Mechanics.Packet
