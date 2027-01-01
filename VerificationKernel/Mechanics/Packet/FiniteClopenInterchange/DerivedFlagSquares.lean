import VerificationKernel.Mechanics.Packet.FiniteClopenInterchange.DerivedStateSquares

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

/-! ## Derived algebra-flag path-stability squares -/

private theorem path_stability_of_semantic (E : C.IsExact)
    {Pg : (globalPacket.state.quotient.target.State c → k) → Prop}
    {Pl : (localPacket.state.quotient.target.State c → k) → Prop}
    (res : {f // Pg f} → {g // Pl g})
    (hsem : ∀ f y, (res f).1 (C.stateEquiv E.state y) = f.1 y)
    (p : globalPacket.pathRecovery.LiteralName) (f : {f // Pg f})
    (hg : Pg (globalPacket.moduleCell.action (globalPacket.pathAction p) f.1))
    (hl : Pl (localPacket.moduleCell.action
      (localPacket.pathAction (C.legalPathMap p)) (res f).1)) :
    res ⟨globalPacket.moduleCell.action (globalPacket.pathAction p) f.1, hg⟩ =
      ⟨localPacket.moduleCell.action
        (localPacket.pathAction (C.legalPathMap p)) (res f).1, hl⟩ := by
  apply Subtype.ext; funext z
  obtain ⟨y, rfl⟩ := (C.stateEquiv E.state).surjective z
  have hpull : (res f).1 = fun z => f.1 ((C.stateEquiv E.state).symm z) := by
    funext z; obtain ⟨x, rfl⟩ := (C.stateEquiv E.state).surjective z
    rw [hsem]; simp
  rw [hsem]; dsimp only
  rw [← E.path_action p, hpull, E.actions_intertwine_ambient]

/-- The behavioral path square follows from ambient action naturality, semantic restriction,
and the packet's own path-stability proof. -/
theorem IsExact.behavioral_path_stability (E : C.IsExact)
    (p : globalPacket.pathRecovery.LiteralName) (f : globalPacket.algebra.behavioral) :
    C.behavioralRestriction
        ⟨globalPacket.moduleCell.action (globalPacket.pathAction p) f,
          globalPacket.path_preserves_behavioral p f f.property⟩ =
      ⟨localPacket.moduleCell.action
          (localPacket.pathAction (C.legalPathMap p)) (C.behavioralRestriction f),
        localPacket.path_preserves_behavioral
          (C.legalPathMap p) (C.behavioralRestriction f) (C.behavioralRestriction f).property⟩ :=
  path_stability_of_semantic C E (fun g => C.behavioralRestriction g) E.behavioral_semantic p f _ _

/-- Formula-path stability is derived by the same full-action argument. -/
theorem IsExact.formula_path_stability (E : C.IsExact)
    (p : globalPacket.pathRecovery.LiteralName) (f : globalPacket.algebra.formula) :
    C.formulaRestriction
        ⟨globalPacket.moduleCell.action (globalPacket.pathAction p) f,
          globalPacket.path_preserves_formula p f f.property⟩ =
      ⟨localPacket.moduleCell.action
          (localPacket.pathAction (C.legalPathMap p)) (C.formulaRestriction f),
        localPacket.path_preserves_formula
          (C.legalPathMap p) (C.formulaRestriction f) (C.formulaRestriction f).property⟩ :=
  path_stability_of_semantic C E (fun g => C.formulaRestriction g) E.formula_semantic p f _ _

/-- Base-path stability is derived by the same full-action argument. -/
theorem IsExact.base_path_stability (E : C.IsExact)
    (p : globalPacket.pathRecovery.LiteralName) (f : globalPacket.algebra.base) :
    C.baseRestriction
        ⟨globalPacket.moduleCell.action (globalPacket.pathAction p) f,
          globalPacket.path_preserves_base p f f.property⟩ =
      ⟨localPacket.moduleCell.action
          (localPacket.pathAction (C.legalPathMap p)) (C.baseRestriction f),
        localPacket.path_preserves_base
          (C.legalPathMap p) (C.baseRestriction f) (C.baseRestriction f).property⟩ :=
  path_stability_of_semantic C E (fun g => C.baseRestriction g) E.base_semantic p f _ _

/-- Inverting the exact behavioral restriction yields the contravariant behavioral path square. -/
theorem IsExact.behavioral_path_stability_inverse (E : C.IsExact)
    (p : globalPacket.pathRecovery.LiteralName) (f : localPacket.algebra.behavioral) :
    C.behavioralEquiv E
        ⟨localPacket.moduleCell.action (localPacket.pathAction (C.legalPathMap p)) f,
          localPacket.path_preserves_behavioral (C.legalPathMap p) f f.property⟩ =
      ⟨globalPacket.moduleCell.action (globalPacket.pathAction p) (C.behavioralEquiv E f),
        globalPacket.path_preserves_behavioral
          p (C.behavioralEquiv E f) (C.behavioralEquiv E f).property⟩ := by
  apply (C.behavioralRestrictionEquiv E).injective
  have h := IsExact.behavioral_path_stability C E p (C.behavioralEquiv E f)
  have hres : C.behavioralRestriction (C.behavioralEquiv E f) = f :=
    (C.behavioralRestrictionEquiv E).apply_symm_apply f
  rw [hres] at h
  exact ((C.behavioralRestrictionEquiv E).apply_symm_apply _).trans h.symm

theorem IsExact.formula_path_stability_inverse (E : C.IsExact)
    (p : globalPacket.pathRecovery.LiteralName) (f : localPacket.algebra.formula) :
    C.formulaEquiv E
        ⟨localPacket.moduleCell.action (localPacket.pathAction (C.legalPathMap p)) f,
          localPacket.path_preserves_formula (C.legalPathMap p) f f.property⟩ =
      ⟨globalPacket.moduleCell.action (globalPacket.pathAction p) (C.formulaEquiv E f),
        globalPacket.path_preserves_formula
          p (C.formulaEquiv E f) (C.formulaEquiv E f).property⟩ := by
  apply (C.formulaRestrictionEquiv E).injective
  have h := IsExact.formula_path_stability C E p (C.formulaEquiv E f)
  have hres : C.formulaRestriction (C.formulaEquiv E f) = f :=
    (C.formulaRestrictionEquiv E).apply_symm_apply f
  rw [hres] at h
  exact ((C.formulaRestrictionEquiv E).apply_symm_apply _).trans h.symm

theorem IsExact.base_path_stability_inverse (E : C.IsExact)
    (p : globalPacket.pathRecovery.LiteralName) (f : localPacket.algebra.base) :
    C.baseEquiv E
        ⟨localPacket.moduleCell.action (localPacket.pathAction (C.legalPathMap p)) f,
          localPacket.path_preserves_base (C.legalPathMap p) f f.property⟩ =
      ⟨globalPacket.moduleCell.action (globalPacket.pathAction p) (C.baseEquiv E f),
        globalPacket.path_preserves_base
          p (C.baseEquiv E f) (C.baseEquiv E f).property⟩ := by
  apply (C.baseRestrictionEquiv E).injective
  have h := IsExact.base_path_stability C E p (C.baseEquiv E f)
  have hres : C.baseRestriction (C.baseEquiv E f) = f :=
    (C.baseRestrictionEquiv E).apply_symm_apply f
  rw [hres] at h
  exact ((C.baseRestrictionEquiv E).apply_symm_apply _).trans h.symm

end FiniteClopenInterchangeCandidate

end VerificationKernel.Mechanics.Packet

end
