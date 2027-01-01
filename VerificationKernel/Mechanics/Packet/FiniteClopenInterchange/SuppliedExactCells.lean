import VerificationKernel.Mechanics.Packet.FiniteClopenInterchange.CandidateAndPatching

noncomputable section

open Function Set Topology

universe uDoctrine uGlobalState uLocalState uScalar uGlobalOpen uLocalOpen uData uI uK uReason

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core VerificationKernel.Mechanics.Core.DeterministicSystem VerificationKernel.Mechanics.Descent

namespace FiniteClopenInterchangeCandidate

variable {D : OutcomeDoctrine.{uDoctrine}} {G : GeneratorRoster D}
  {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
  {globalSystem : DeterministicSystem.{uDoctrine, uGlobalState, uDoctrine} D G O}
  {localSystem : DeterministicSystem.{uDoctrine, uLocalState, uDoctrine} D G O}
  {c : D.Color} {k : Type uScalar} [CommSemiring k]
  {K : Type uK} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K} [Finite B]
  {I : Type uI} [Fintype I] {chart : I → B}
  {globalPacket : CompletePacket.{uDoctrine, uGlobalState, uScalar, uK, uData} globalSystem c k B}
  {localPacket : CompletePacket.{uDoctrine, uLocalState, uScalar, max uI uK, uData}
    localSystem c k (FiniteClopenLocalFrame B chart)}
  (C : FiniteClopenInterchangeCandidate globalSystem localSystem c k K B I chart
    globalPacket localPacket)

/-! ## Supplied cells and exactness of the formed comparison -/

/-- Exact cells not produced by the six atom-patching arguments.

The typed F2 receipt surface is its endpoint histories, dispositions,
provenance, and recoveries.  Those comparisons remain explicit below.
Nonthin raw graph receipts are a separate optional Unit 4 extension rather
than an opaque field of this F2 theorem. -/
structure SuppliedExactCells : Prop where
  state :
    C.stateFork.atlas.ExactStateSpan
  raw_support_square :
    ∀ x : globalSystem.State c,
      C.localOverlay.realizedState (C.stateFork.sourceState x) =
        C.globalOverlay.realizedState x
  global_operational_support :
    ∀ U : B,
      globalPacket.operationalFrame.carrier U =
        C.globalOverlay.completedState ⁻¹' (U : Set K)
  completed_values_bijective :
    Function.Bijective C.completedValueRestriction
  completed_values_pointwise :
    ∀ (f : C.globalOverlay.completedValues) (z : K),
      (C.completedValueRestriction f).1 z = f.1 z
  completed_values_formula :
    ∀ f : C.globalOverlay.completedValues,
      C.formulaRestriction
          (C.globalOverlay.valueRestriction f) =
        C.localOverlay.valueRestriction
          (C.completedValueRestriction f)
  current_values_bijective :
    Function.Bijective C.currentValueMap
  current_output_square :
    ∀ x : globalSystem.State c,
      C.currentValueMap
          (globalPacket.currentOutput.read x) =
        localPacket.currentOutput.read
          (C.stateFork.sourceState x)
  behavioral_marks_bijective :
    Function.Bijective C.behavioralMarkMap
  formula_marks_bijective :
    Function.Bijective C.formulaMarkMap
  base_marks_bijective :
    Function.Bijective C.baseMarkMap
  behavioral_marks_preserved :
    ∀ m : globalPacket.algebra.BehavioralMark,
      C.behavioralRestriction
          (globalPacket.algebra.behavioralMark m) =
        localPacket.algebra.behavioralMark
          (C.behavioralMarkMap m)
  formula_marks_preserved :
    ∀ m : globalPacket.algebra.FormulaMark,
      C.formulaRestriction
          (globalPacket.algebra.formulaMark m) =
        localPacket.algebra.formulaMark
          (C.formulaMarkMap m)
  base_marks_preserved :
    ∀ m : globalPacket.algebra.BaseMark,
      C.baseRestriction
          (globalPacket.algebra.baseMark m) =
        localPacket.algebra.baseMark
          (C.baseMarkMap m)
  seeds_bijective :
    Function.Bijective C.seedMap
  seeds_preserved :
    ∀ s : globalPacket.moduleCell.SeedName,
      C.selectedRestriction (globalPacket.moduleCell.seed s) =
        localPacket.moduleCell.seed (C.seedMap s)
  actions_bijective :
    Function.Bijective C.actionMap
  actions_intertwine_ambient :
    ∀ (a : globalPacket.moduleCell.Action)
      (f : globalPacket.state.quotient.target.State c → k)
      (y : globalPacket.state.quotient.target.State c),
      localPacket.moduleCell.action
          (C.actionMap a)
          (fun z => f ((C.stateEquiv state).symm z))
          (C.stateEquiv state y) =
        globalPacket.moduleCell.action a f y
  state_actions_intertwine :
    ∀ (a : globalPacket.moduleCell.Action)
      (y : globalPacket.state.quotient.target.State c),
      Option.map (C.stateEquiv state)
          (globalPacket.operationalFrame.stateAction a y) =
        localPacket.operationalFrame.stateAction
          (C.actionMap a) (C.stateEquiv state y)
  outcome_strata_bijective :
    Function.Bijective C.outcomeStratumMap
  operational_carrier :
    ∀ U : B,
      globalPacket.operationalFrame.carrier U =
        C.stateEquiv state ⁻¹'
          localPacket.operationalFrame.carrier
            (C.frameEquiv U)
  outcome_open :
    ∀ s : globalPacket.operationalFrame.OutcomeStratum,
      C.frameEquiv
          (globalPacket.operationalFrame.outcomeOpen s) =
        localPacket.operationalFrame.outcomeOpen
          (C.outcomeStratumMap s)
  operational_inverseImage :
    ∀ (a : globalPacket.moduleCell.Action) (U : B),
      C.frameEquiv
          (globalPacket.operationalFrame.inverseImage a U) =
        localPacket.operationalFrame.inverseImage
          (C.actionMap a) (C.frameEquiv U)
  observation_basics_bijective :
    Function.Bijective C.observationBasicMap
  observation_basic_carrier :
    ∀ U : globalPacket.observationTopology.BasicObservationOpen,
      globalPacket.observationTopology.basicCarrier U =
        C.stateEquiv state ⁻¹'
          localPacket.observationTopology.basicCarrier
            (C.observationBasicMap U)
  observation_continuous :
    @Continuous
      (globalPacket.state.quotient.target.State c)
      (localPacket.state.quotient.target.State c)
      globalPacket.observationTopology.topology
      localPacket.observationTopology.topology
      (C.stateEquiv state)
  observation_continuous_inverse :
    @Continuous
      (localPacket.state.quotient.target.State c)
      (globalPacket.state.quotient.target.State c)
      localPacket.observationTopology.topology
      globalPacket.observationTopology.topology
      (C.stateEquiv state).symm
  primitive_domain_exact :
    ∀ a : C.PrimitiveName,
      ((C.primitivePullback a).2.domainMark : Set K) =
        C.primitiveExactDomain a
  word_domain_exact :
    ∀ w : C.WordName,
      ((C.wordPullback w).2.domainMark : Set K) =
        C.wordExactDomain w
  primitive_word_pullback :
    ∀ a : C.PrimitiveName,
      (C.wordPullback (C.primitiveWord a)).1 =
        (C.primitivePullback a).1
  word_paths_bijective :
    Function.Bijective C.wordPath
  primitive_path_length_one :
    ∀ a : C.PrimitiveName,
      (globalPacket.pathRecovery.typedPath
        (C.wordPath (C.primitiveWord a))).length = 1
  primitive_paths_cover :
    ∀ p : globalPacket.pathRecovery.LiteralName,
      (globalPacket.pathRecovery.typedPath p).length = 1 →
        ∃ a : C.PrimitiveName,
          C.wordPath (C.primitiveWord a) = p
  primitive_word_zeroExtended :
    ∀ (a : C.PrimitiveName) (f : K → k),
      (C.wordPullback (C.primitiveWord a)).2.zeroExtended f =
        (C.primitivePullback a).2.zeroExtended f
  primitive_word_result :
    ∀ (a : C.PrimitiveName) (z : K),
      C.completedWordResult (C.primitiveWord a) z =
        C.completedPrimitiveResult a z
  word_identity_pullback :
    (C.wordPullback C.wordIdentity).1 =
      VerificationKernel.Mechanics.Topology.PartialBooleanPullback.id B
  word_identity_zeroExtended :
    ∀ f : K → k,
      (C.wordPullback C.wordIdentity).2.zeroExtended f = f
  word_identity_result :
    ∀ z : K,
      C.completedWordResult C.wordIdentity z = some z
  word_path_identity :
    C.wordPath C.wordIdentity =
      globalPacket.pathRecovery.identity
  word_composite_pullback :
    ∀ second first : C.WordName,
      (C.wordPullback
          (C.wordCompose second first)).1 =
        (C.wordPullback first).1.comp
          (C.wordPullback second).1
  word_composite_zeroExtended :
    ∀ (second first : C.WordName) (f : K → k),
      (C.wordPullback
          (C.wordCompose second first)).2.zeroExtended f =
        (C.wordPullback first).2.zeroExtended
          ((C.wordPullback second).2.zeroExtended f)
  word_composite_result :
    ∀ (second first : C.WordName) (z : K),
      C.completedWordResult
          (C.wordCompose second first) z =
        (C.completedWordResult first z).bind
          (C.completedWordResult second)
  word_path_compose :
    ∀ second first : C.WordName,
      C.wordPath (C.wordCompose second first) =
        globalPacket.pathRecovery.compose
          (C.wordPath second) (C.wordPath first)
  word_identity_after :
    ∀ w : C.WordName,
      C.wordCompose C.wordIdentity w = w
  word_identity_before :
    ∀ w : C.WordName,
      C.wordCompose w C.wordIdentity = w
  word_compose_assoc :
    ∀ third second first : C.WordName,
      C.wordCompose third (C.wordCompose second first) =
        C.wordCompose (C.wordCompose third second) first
  word_frame_beckChevalley :
    ∀ (w : C.WordName) (U : B),
      (C.wordPullback w).1 U =
        globalPacket.operationalFrame.inverseImage
          (globalPacket.pathAction (C.wordPath w)) U
  word_support :
    ∀ (w : C.WordName)
      (y : globalPacket.state.quotient.target.State c),
      Option.map C.globalOverlay.completedState
          (globalPacket.pathRecovery.realize
            (C.wordPath w) y).liveEndpoint =
        C.completedWordResult w
          (C.globalOverlay.completedState y)
  word_action :
    ∀ (w : C.WordName)
      (f : globalPacket.state.quotient.target.State c → k)
      (y : globalPacket.state.quotient.target.State c),
      globalPacket.moduleCell.action
          (globalPacket.pathAction (C.wordPath w)) f y =
        match globalPacket.pathRecovery.realize
            (C.wordPath w) y with
        | .live y' => f y'
        | .stopped _ => 0
  global_word_completed_apply :
    ∀ (w : C.WordName)
      (f : C.globalOverlay.completedValues),
      (C.globalWordCompleted w f).1 =
        (C.wordPullback w).2.zeroExtended f.1
  local_word_completed_apply :
    ∀ (w : C.WordName)
      (f : C.localOverlay.completedValues),
      (C.localWordCompleted w f).1 =
        (C.wordPullback w).2.zeroExtended f.1
  legal_paths_bijective :
    Function.Bijective C.legalPathMap
  legal_path_identity :
    C.legalPathMap globalPacket.pathRecovery.identity =
      localPacket.pathRecovery.identity
  legal_path_compose :
    ∀ second first,
      C.legalPathMap
          (globalPacket.pathRecovery.compose second first) =
        localPacket.pathRecovery.compose
          (C.legalPathMap second) (C.legalPathMap first)
  legal_path_typed :
    ∀ p,
      localPacket.pathRecovery.typedPath
          (C.legalPathMap p) =
        globalPacket.pathRecovery.typedPath p
  path_action :
    ∀ p,
      C.actionMap (globalPacket.pathAction p) =
        localPacket.pathAction (C.legalPathMap p)
  dispositions_bijective :
    Function.Bijective C.dispositionMap
  path_realization :
    ∀ (p : globalPacket.pathRecovery.LiteralName)
      (y : globalPacket.state.quotient.target.State c),
      localPacket.pathRecovery.realize
          (C.legalPathMap p)
          (C.stateEquiv state y) =
        (globalPacket.pathRecovery.realize p y).mapAcross
            (C.stateEquiv state)
            C.dispositionMap
  histories_bijective :
    ∀ (p : globalPacket.pathRecovery.LiteralName)
      (y : globalPacket.state.quotient.target.State c),
      Function.Bijective (C.endpointHistoryMap state p y)
  history_outcome :
    ∀ (p : globalPacket.pathRecovery.LiteralName)
      (y : globalPacket.state.quotient.target.State c)
      (h : globalPacket.pathRecovery.History p y),
      localPacket.pathRecovery.historyOutcome
          (C.endpointHistoryMap state p y h) =
        (globalPacket.pathRecovery.historyOutcome h).mapAcross
          (C.stateEquiv state)
          C.dispositionMap
  provenances_bijective :
    Function.Bijective C.provenanceMap
  provenance_identity :
    C.provenanceMap
        globalPacket.pathRecovery.provenanceIdentity =
      localPacket.pathRecovery.provenanceIdentity
  provenance_compose :
    ∀ second first,
      C.provenanceMap
          (globalPacket.pathRecovery.provenanceComp
            second first) =
        localPacket.pathRecovery.provenanceComp
          (C.provenanceMap second)
          (C.provenanceMap first)
  legal_path_provenance :
    ∀ p,
      localPacket.pathRecovery.provenance
          (C.legalPathMap p) =
        C.provenanceMap
          (globalPacket.pathRecovery.provenance p)
  recoveries_bijective :
    Function.Bijective C.recoveryMap
  recovery_forward :
    ∀ r,
      localPacket.pathRecovery.recoveryForward
          (C.recoveryMap r) =
        C.legalPathMap
          (globalPacket.pathRecovery.recoveryForward r)
  recovery_backward :
    ∀ r,
      localPacket.pathRecovery.recoveryBackward
          (C.recoveryMap r) =
        C.legalPathMap
          (globalPacket.pathRecovery.recoveryBackward r)
  recovery_domain :
    ∀ r,
      globalPacket.pathRecovery.recoveryDomain r =
        C.stateEquiv state ⁻¹'
          localPacket.pathRecovery.recoveryDomain
            (C.recoveryMap r)

/-- Exactness of the already formed canonical comparison.  A particular
instance may establish these six flag fields by any valid argument; the
finite-clopen capstone uses `FlagPatching`. -/
structure IsExact : Prop extends SuppliedExactCells C where
  behavioral_bijective :
    Function.Bijective C.behavioralRestriction
  formula_bijective :
    Function.Bijective C.formulaRestriction
  base_bijective :
    Function.Bijective C.baseRestriction
  observation_bijective :
    Function.Bijective C.observationRestriction
  selected_bijective :
    Function.Bijective C.selectedRestriction
  future_bijective :
    Function.Bijective C.futureRestriction
  behavioral_semantic :
    ∀ (f : globalPacket.algebra.behavioral)
      (y : globalPacket.state.quotient.target.State c),
      (C.behavioralRestriction f).1
          (C.stateEquiv toSuppliedExactCells.state y) =
        f.1 y
  formula_semantic :
    ∀ (f : globalPacket.algebra.formula)
      (y : globalPacket.state.quotient.target.State c),
      (C.formulaRestriction f).1
          (C.stateEquiv toSuppliedExactCells.state y) =
        f.1 y
  base_semantic :
    ∀ (f : globalPacket.algebra.base)
      (y : globalPacket.state.quotient.target.State c),
      (C.baseRestriction f).1
          (C.stateEquiv toSuppliedExactCells.state y) =
        f.1 y
  observation_semantic :
    ∀ (f : globalPacket.moduleCell.observation)
      (y : globalPacket.state.quotient.target.State c),
      (C.observationRestriction f).1
          (C.stateEquiv toSuppliedExactCells.state y) =
        f.1 y
  selected_semantic :
    ∀ (f : globalPacket.moduleCell.selected)
      (y : globalPacket.state.quotient.target.State c),
      (C.selectedRestriction f).1
          (C.stateEquiv toSuppliedExactCells.state y) =
        f.1 y
  future_semantic :
    ∀ (f : globalPacket.moduleCell.future)
      (y : globalPacket.state.quotient.target.State c),
      (C.futureRestriction f).1
          (C.stateEquiv toSuppliedExactCells.state y) =
        f.1 y

/-- Finite atom patching supplies the six exact restriction components, while the remaining
packet, path, endpoint-history, provenance, recovery, and native operation cells stay explicit. -/
theorem exact_of_flagPatching (P : C.FlagPatching) (S : C.SuppliedExactCells) : C.IsExact where
  toSuppliedExactCells := S
  behavioral_bijective := P.behavioral_restriction ▸ P.behavioralBridge.globalEquivLocal_bijective
  formula_bijective := P.formula_restriction ▸ P.formulaBridge.globalEquivLocal_bijective
  base_bijective := P.base_restriction ▸ P.baseBridge.globalEquivLocal_bijective
  observation_bijective :=
    P.observation_restriction ▸ P.observationBridge.globalEquivLocal_bijective
  selected_bijective := P.selected_restriction ▸ P.selectedBridge.globalEquivLocal_bijective
  future_bijective := P.future_restriction ▸ P.futureBridge.globalEquivLocal_bijective
  behavioral_semantic f y := by
    rw [P.behavioral_restriction]; simpa using P.behavioralBridge.globalEquivLocal_apply_of_semantic
      P.behavioral_semantic (C.stateEquiv S.state) (C.supportSquare S.state S.raw_support_square)
      f (C.stateEquiv S.state y)
  formula_semantic f y := by
    rw [P.formula_restriction]; simpa using P.formulaBridge.globalEquivLocal_apply_of_semantic
      P.formula_semantic (C.stateEquiv S.state) (C.supportSquare S.state S.raw_support_square)
      f (C.stateEquiv S.state y)
  base_semantic f y := by
    rw [P.base_restriction]; simpa using P.baseBridge.globalEquivLocal_apply_of_semantic
      P.base_semantic (C.stateEquiv S.state) (C.supportSquare S.state S.raw_support_square)
      f (C.stateEquiv S.state y)
  observation_semantic f y := by
    rw [P.observation_restriction]; simpa using
      P.observationBridge.globalEquivLocal_apply_of_semantic P.observation_semantic
      (C.stateEquiv S.state) (C.supportSquare S.state S.raw_support_square)
      f (C.stateEquiv S.state y)
  selected_semantic f y := by
    rw [P.selected_restriction]; simpa using P.selectedBridge.globalEquivLocal_apply_of_semantic
      P.selected_semantic (C.stateEquiv S.state) (C.supportSquare S.state S.raw_support_square)
      f (C.stateEquiv S.state y)
  future_semantic f y := by
    rw [P.future_restriction]; simpa using P.futureBridge.globalEquivLocal_apply_of_semantic
      P.future_semantic (C.stateEquiv S.state) (C.supportSquare S.state S.raw_support_square)
      f (C.stateEquiv S.state y)

end FiniteClopenInterchangeCandidate

end VerificationKernel.Mechanics.Packet

end
