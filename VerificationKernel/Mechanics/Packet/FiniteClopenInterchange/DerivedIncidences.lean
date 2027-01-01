import VerificationKernel.Mechanics.Packet.FiniteClopenInterchange.CanonicalEquivalences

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

/-! ## Derived packet incidences -/

theorem IsExact.completedSupportSquare (E : C.IsExact)
    (y : globalPacket.state.quotient.target.State c) :
    C.localOverlay.completedState (C.stateEquiv E.state y) =
      C.globalOverlay.completedState y :=
  C.supportSquare E.state E.raw_support_square y

/-- The local matching-frame carrier is the literal completed-support inverse image, forced by
the global guard interpretation, exact state/support square, and canonical frame equivalence. -/
theorem IsExact.local_operational_support (E : C.IsExact)
    (V : FiniteClopenLocalFrame B chart) :
    localPacket.operationalFrame.carrier V =
      C.localOverlay.completedState ⁻¹' (((C.frameEquiv.symm V : B)) : Set K) := by
  ext z
  obtain ⟨y, rfl⟩ := (C.stateEquiv E.state).surjective z
  obtain ⟨U, rfl⟩ := C.frameEquiv.surjective V
  have hcar : C.stateEquiv E.state y ∈ localPacket.operationalFrame.carrier (C.frameEquiv U) ↔
      y ∈ globalPacket.operationalFrame.carrier U := by
    rw [E.operational_carrier U]; rfl
  rw [hcar, E.global_operational_support U, C.frameEquiv.symm_apply_apply]
  change C.globalOverlay.completedState y ∈ (U : Set K) ↔
    C.localOverlay.completedState (C.stateEquiv E.state y) ∈ (U : Set K)
  rw [IsExact.completedSupportSquare C E y]

/-- Outcome carriers commute with the exact state equivalence via named opens and the
operational-carrier square. -/
theorem IsExact.outcome_carrier (E : C.IsExact)
    (s : globalPacket.operationalFrame.OutcomeStratum) :
    globalPacket.operationalFrame.outcomeCarrier s =
      C.stateEquiv E.state ⁻¹'
        localPacket.operationalFrame.outcomeCarrier (C.outcomeStratumMap s) := by
  rw [← globalPacket.operationalFrame.outcome_exact s, E.operational_carrier,
    E.outcome_open, localPacket.operationalFrame.outcome_exact]

/-- Global word/frame Beck--Chevalley and the exact packet comparison force the local square. -/
theorem IsExact.word_frame_beckChevalley_local (E : C.IsExact) (w : C.WordName) (U : B) :
    C.frameEquiv ((C.wordPullback w).1 U) =
      localPacket.operationalFrame.inverseImage
        (localPacket.pathAction (C.legalPathMap (C.wordPath w))) (C.frameEquiv U) := by
  rw [E.word_frame_beckChevalley, E.operational_inverseImage, E.path_action]

/-- Primitive frame Beck--Chevalley specializes the interpreted word square. -/
theorem IsExact.primitive_frame_beckChevalley_local (E : C.IsExact) (a : C.PrimitiveName) (U : B) :
    C.frameEquiv ((C.primitivePullback a).1 U) =
      localPacket.operationalFrame.inverseImage
        (localPacket.pathAction (C.legalPathMap (C.wordPath (C.primitiveWord a))))
        (C.frameEquiv U) := by
  rw [← E.primitive_word_pullback a]
  exact IsExact.word_frame_beckChevalley_local C E (C.primitiveWord a) U

/-- The formed global completed-value operator for the empty word is the identity. -/
theorem IsExact.globalWordCompleted_identity (E : C.IsExact)
    (f : C.globalOverlay.completedValues) :
    C.globalWordCompleted C.wordIdentity f = f := by
  apply Subtype.ext; rw [E.global_word_completed_apply]; exact E.word_identity_zeroExtended f.1

/-- The local empty-word operator is likewise the identity. -/
theorem IsExact.localWordCompleted_identity (E : C.IsExact)
    (f : C.localOverlay.completedValues) :
    C.localWordCompleted C.wordIdentity f = f := by
  apply Subtype.ext; rw [E.local_word_completed_apply]; exact E.word_identity_zeroExtended f.1

/-- Completed-value word closure composes in contravariant pullback order. -/
theorem IsExact.globalWordCompleted_compose (E : C.IsExact) (second first : C.WordName)
    (f : C.globalOverlay.completedValues) :
    C.globalWordCompleted (C.wordCompose second first) f =
      C.globalWordCompleted first (C.globalWordCompleted second f) := by
  apply Subtype.ext
  rw [E.global_word_completed_apply, E.word_composite_zeroExtended,
    E.global_word_completed_apply, E.global_word_completed_apply]

/-- The same strict word-composition law holds on local completed values. -/
theorem IsExact.localWordCompleted_compose (E : C.IsExact) (second first : C.WordName)
    (f : C.localOverlay.completedValues) :
    C.localWordCompleted (C.wordCompose second first) f =
      C.localWordCompleted first (C.localWordCompleted second f) := by
  apply Subtype.ext
  rw [E.local_word_completed_apply, E.word_composite_zeroExtended,
    E.local_word_completed_apply, E.local_word_completed_apply]

/-- Marked word closure commutes with completed-value restriction. -/
theorem IsExact.completed_word_beckChevalley (E : C.IsExact) (w : C.WordName)
    (f : C.globalOverlay.completedValues) :
    C.completedValueRestriction (C.globalWordCompleted w f) =
      C.localWordCompleted w (C.completedValueRestriction f) := by
  apply Subtype.ext; funext z
  have hvalues : (C.completedValueRestriction f).1 = f.1 :=
    funext (E.completed_values_pointwise f)
  rw [E.completed_values_pointwise, E.global_word_completed_apply,
    E.local_word_completed_apply, hvalues]

/-- The selected completed-value pullback agrees on realized packet states with the module
action of the interpreted literal word. -/
theorem IsExact.word_completed_value_action (E : C.IsExact) (w : C.WordName)
    (f : C.globalOverlay.completedValues) (y : globalPacket.state.quotient.target.State c) :
    globalPacket.moduleCell.action (globalPacket.pathAction (C.wordPath w))
        (C.globalOverlay.valueRestriction f) y =
      (C.wordPullback w).2.zeroExtended f.1 (C.globalOverlay.completedState y) := by
  rw [E.word_action]
  have hs := E.word_support w y
  cases hr : globalPacket.pathRecovery.realize (C.wordPath w) y with
  | live y' =>
      dsimp only
      rw [hr] at hs
      simp only [PathOutcome.liveEndpoint, Option.map_some] at hs
      rw [C.globalOverlay.valueRestriction_completedState]
      by_cases hz : C.globalOverlay.completedState y ∈ ((((C.wordPullback w).1.domain : B)) : Set K)
      · rw [(C.wordPullback w).2.zeroExtended_of_mem f.1 _ hz]
        rw [C.completedWordResult_of_mem w _ hz] at hs
        injection hs with hpt; rw [hpt]
      · rw [C.completedWordResult_of_not_mem w _ hz] at hs; cases hs
  | stopped _ =>
      dsimp only
      rw [hr] at hs
      simp only [PathOutcome.liveEndpoint, Option.map_none] at hs
      by_cases hz : C.globalOverlay.completedState y ∈ ((((C.wordPullback w).1.domain : B)) : Set K)
      · rw [C.completedWordResult_of_mem w _ hz] at hs; cases hs
      · exact ((C.wordPullback w).2.zeroExtended_of_not_mem f.1 _ hz).symm

/-- The local completed-value/action square is forced by the global word semantics and the
exact mixed comparison. -/
theorem IsExact.local_word_completed_value_action (E : C.IsExact) (w : C.WordName)
    (g : C.localOverlay.completedValues) (z : localPacket.state.quotient.target.State c) :
    localPacket.moduleCell.action (localPacket.pathAction (C.legalPathMap (C.wordPath w)))
        (C.localOverlay.valueRestriction g) z =
      (C.wordPullback w).2.zeroExtended g.1 (C.localOverlay.completedState z) := by
  obtain ⟨f, rfl⟩ := E.completed_values_bijective.2 g
  obtain ⟨y, rfl⟩ := (C.stateEquiv E.state).surjective z
  have hinput : (C.localOverlay.valueRestriction (C.completedValueRestriction f)).1 =
      fun z => (C.globalOverlay.valueRestriction f).1 ((C.stateEquiv E.state).symm z) := by
    funext z; obtain ⟨x, rfl⟩ := (C.stateEquiv E.state).surjective z
    have hformula := congrArg (fun q => q.1 (C.stateEquiv E.state x)) (E.completed_values_formula f)
    rw [E.formula_semantic] at hformula
    simpa using hformula.symm
  have hvalues : (C.completedValueRestriction f).1 = f.1 :=
    funext (E.completed_values_pointwise f)
  rw [← E.path_action, hinput, E.actions_intertwine_ambient,
    IsExact.word_completed_value_action C E w f y, IsExact.completedSupportSquare C E y, hvalues]

theorem IsExact.behavioral_formula_incidence (E : C.IsExact)
    (f : globalPacket.algebra.behavioral) :
    C.formulaRestriction ⟨f.1, globalPacket.algebra.behavioral_le_formula f.property⟩ =
      ⟨(C.behavioralRestriction f).1,
        localPacket.algebra.behavioral_le_formula (C.behavioralRestriction f).property⟩ := by
  apply Subtype.ext; funext z; obtain ⟨y, rfl⟩ := (C.stateEquiv E.state).surjective z
  rw [E.formula_semantic, E.behavioral_semantic]

theorem IsExact.base_formula_incidence (E : C.IsExact) (f : globalPacket.algebra.base) :
    C.formulaRestriction ⟨f.1, globalPacket.algebra.base_le_formula f.property⟩ =
      ⟨(C.baseRestriction f).1,
        localPacket.algebra.base_le_formula (C.baseRestriction f).property⟩ := by
  apply Subtype.ext; funext z; obtain ⟨y, rfl⟩ := (C.stateEquiv E.state).surjective z
  rw [E.formula_semantic, E.base_semantic]

theorem IsExact.observation_selected_incidence (E : C.IsExact)
    (f : globalPacket.moduleCell.observation) :
    C.selectedRestriction ⟨f.1, globalPacket.moduleCell.observation_le_selected f.property⟩ =
      ⟨(C.observationRestriction f).1,
        localPacket.moduleCell.observation_le_selected (C.observationRestriction f).property⟩ := by
  apply Subtype.ext; funext z; obtain ⟨y, rfl⟩ := (C.stateEquiv E.state).surjective z
  rw [E.selected_semantic, E.observation_semantic]

theorem IsExact.selected_future_incidence (E : C.IsExact) (f : globalPacket.moduleCell.selected) :
    C.futureRestriction ⟨f.1, globalPacket.moduleCell.selected_le_future f.property⟩ =
      ⟨(C.selectedRestriction f).1,
        localPacket.moduleCell.selected_le_future (C.selectedRestriction f).property⟩ := by
  apply Subtype.ext; funext z; obtain ⟨y, rfl⟩ := (C.stateEquiv E.state).surjective z
  rw [E.future_semantic, E.selected_semantic]

theorem IsExact.future_formula_incidence (E : C.IsExact) (f : globalPacket.moduleCell.future) :
    C.formulaRestriction ⟨f.1, globalPacket.futureModule_le_formula f.property⟩ =
      ⟨(C.futureRestriction f).1,
        localPacket.futureModule_le_formula (C.futureRestriction f).property⟩ := by
  apply Subtype.ext; funext z; obtain ⟨y, rfl⟩ := (C.stateEquiv E.state).surjective z
  rw [E.formula_semantic, E.future_semantic]

end FiniteClopenInterchangeCandidate

end VerificationKernel.Mechanics.Packet

end
