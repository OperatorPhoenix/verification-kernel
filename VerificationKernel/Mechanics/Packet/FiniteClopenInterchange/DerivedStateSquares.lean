import VerificationKernel.Mechanics.Packet.FiniteClopenInterchange.DerivedIncidences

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

/-! ## Derived frame and state-action squares -/

/-- Exact carrier pullback forces frame-action naturality on all ambient functions. -/
theorem IsExact.frameAction_naturality (E : C.IsExact) (U : B)
    (f : globalPacket.state.quotient.target.State c → k)
    (y : globalPacket.state.quotient.target.State c) :
    localPacket.operationalFrame.frameAction (C.frameEquiv U)
        (fun z => f ((C.stateEquiv E.state).symm z)) (C.stateEquiv E.state y) =
      globalPacket.operationalFrame.frameAction U f y := by
  classical
  have hmem : C.stateEquiv E.state y ∈ localPacket.operationalFrame.carrier (C.frameEquiv U) ↔
      y ∈ globalPacket.operationalFrame.carrier U := by
    rw [E.operational_carrier U]; rfl
  by_cases hy : y ∈ globalPacket.operationalFrame.carrier U
  · rw [localPacket.operationalFrame.frameAction_on _ _ _ (hmem.2 hy),
      globalPacket.operationalFrame.frameAction_on U f y hy]; simp
  · rw [localPacket.operationalFrame.frameAction_off _ _ _ (mt hmem.1 hy),
      globalPacket.operationalFrame.frameAction_off U f y hy]

/-- The exact endpoint equivalence agrees with both always-formed apex legs. -/
theorem IsExact.stateEquiv_apex (E : C.IsExact)
    (q : Quotient C.stateFork.atlas.actualGenerated) :
    C.stateEquiv E.state (C.stateFork.apexToGlobalState q) =
      C.stateFork.apexToLocalState q :=
  Quotient.inductionOn q fun x => by simp [stateEquiv]

/-- The apex-indexed formed path comparison descends to every canonical endpoint state once
the state span is exact. -/
theorem IsExact.endpoint_path_realization (E : C.IsExact)
    (p : globalPacket.pathRecovery.LiteralName)
    (y : globalPacket.state.quotient.target.State c) :
    localPacket.pathRecovery.realize (C.legalPathMap p) (C.stateEquiv E.state y) =
      (globalPacket.pathRecovery.realize p y).mapAcross (C.stateEquiv E.state) C.dispositionMap :=
  E.path_realization p y

/-- Mapped recovery executes backward after forward as the identity on the global recovery domain. -/
theorem IsExact.mapped_recovery_after (E : C.IsExact)
    (r : globalPacket.pathRecovery.Recovery)
    (y : globalPacket.state.quotient.target.State c)
    (hy : y ∈ globalPacket.pathRecovery.recoveryDomain r) :
    localPacket.pathRecovery.realize
        (localPacket.pathRecovery.compose
          (localPacket.pathRecovery.recoveryBackward (C.recoveryMap r))
          (localPacket.pathRecovery.recoveryForward (C.recoveryMap r)))
        (C.stateEquiv E.state y) =
      .live (C.stateEquiv E.state y) := by
  rw [E.recovery_backward r, E.recovery_forward r, ← E.legal_path_compose,
    E.path_realization, globalPacket.pathRecovery.recovery_after r y hy]
  rfl

/-- The opposite mapped recovery composite is derived symmetrically. -/
theorem IsExact.mapped_recovery_before (E : C.IsExact)
    (r : globalPacket.pathRecovery.Recovery)
    (y : globalPacket.state.quotient.target.State c)
    (hy : y ∈ globalPacket.pathRecovery.recoveryDomain r) :
    localPacket.pathRecovery.realize
        (localPacket.pathRecovery.compose
          (localPacket.pathRecovery.recoveryForward (C.recoveryMap r))
          (localPacket.pathRecovery.recoveryBackward (C.recoveryMap r)))
        (C.stateEquiv E.state y) =
      .live (C.stateEquiv E.state y) := by
  rw [E.recovery_forward r, E.recovery_backward r, ← E.legal_path_compose,
    E.path_realization, globalPacket.pathRecovery.recovery_before r y hy]
  rfl

/-- Full state-action naturality and the path/action square force operational state-action
naturality at every endpoint state. -/
theorem IsExact.pathStateAction_naturality (E : C.IsExact)
    (p : globalPacket.pathRecovery.LiteralName)
    (y : globalPacket.state.quotient.target.State c) :
    Option.map (C.stateEquiv E.state)
        (globalPacket.operationalFrame.stateAction (globalPacket.pathAction p) y) =
      localPacket.operationalFrame.stateAction
        (localPacket.pathAction (C.legalPathMap p)) (C.stateEquiv E.state y) := by
  simpa only [E.path_action p] using E.state_actions_intertwine (globalPacket.pathAction p) y

/-- Full ambient action naturality and semantic future restriction force the pointed
future-module action square. -/
theorem IsExact.actions_intertwine_future (E : C.IsExact)
    (a : globalPacket.moduleCell.Action) (f : globalPacket.moduleCell.future) :
    C.futureRestriction
        ⟨globalPacket.moduleCell.action a f,
          globalPacket.moduleCell.future_stable a f f.property⟩ =
      ⟨localPacket.moduleCell.action (C.actionMap a) (C.futureRestriction f),
        localPacket.moduleCell.future_stable (C.actionMap a) (C.futureRestriction f)
          (C.futureRestriction f).property⟩ := by
  apply Subtype.ext; funext z
  obtain ⟨y, rfl⟩ := (C.stateEquiv E.state).surjective z
  have hpull : (C.futureRestriction f).1 = fun z => f.1 ((C.stateEquiv E.state).symm z) := by
    funext z; obtain ⟨x, rfl⟩ := (C.stateEquiv E.state).surjective z
    rw [E.future_semantic]; simp
  change (C.futureRestriction ⟨globalPacket.moduleCell.action a f, _⟩).1 (C.stateEquiv E.state y) =
    localPacket.moduleCell.action (C.actionMap a) (C.futureRestriction f).1 (C.stateEquiv E.state y)
  rw [E.future_semantic, hpull, E.actions_intertwine_ambient]

/-- The future-module path square follows from action intertwining and path/action comparison. -/
theorem IsExact.future_path_stability (E : C.IsExact)
    (p : globalPacket.pathRecovery.LiteralName) (f : globalPacket.moduleCell.future) :
    C.futureRestriction
        ⟨globalPacket.moduleCell.action (globalPacket.pathAction p) f,
          globalPacket.moduleCell.future_stable (globalPacket.pathAction p) f f.property⟩ =
      ⟨localPacket.moduleCell.action
          (localPacket.pathAction (C.legalPathMap p)) (C.futureRestriction f),
        localPacket.moduleCell.future_stable
          (localPacket.pathAction (C.legalPathMap p)) (C.futureRestriction f)
          (C.futureRestriction f).property⟩ := by
  simpa only [E.path_action p] using
    IsExact.actions_intertwine_future C E (globalPacket.pathAction p) f

/-- Inverting the exact future restriction gives the contravariant path square. -/
theorem IsExact.future_path_stability_inverse (E : C.IsExact)
    (p : globalPacket.pathRecovery.LiteralName) (f : localPacket.moduleCell.future) :
    C.futureEquiv E
        ⟨localPacket.moduleCell.action (localPacket.pathAction (C.legalPathMap p)) f,
          localPacket.moduleCell.future_stable
            (localPacket.pathAction (C.legalPathMap p)) f f.property⟩ =
      ⟨globalPacket.moduleCell.action (globalPacket.pathAction p) (C.futureEquiv E f),
        globalPacket.moduleCell.future_stable (globalPacket.pathAction p)
          (C.futureEquiv E f) (C.futureEquiv E f).property⟩ := by
  apply (C.futureRestrictionEquiv E).injective
  have h := IsExact.future_path_stability C E p (C.futureEquiv E f)
  have hres : C.futureRestriction (C.futureEquiv E f) = f :=
    (C.futureRestrictionEquiv E).apply_symm_apply f
  rw [hres] at h
  exact ((C.futureRestrictionEquiv E).apply_symm_apply _).trans h.symm

end FiniteClopenInterchangeCandidate

end VerificationKernel.Mechanics.Packet

end
