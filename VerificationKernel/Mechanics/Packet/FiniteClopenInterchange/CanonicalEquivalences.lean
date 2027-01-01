import VerificationKernel.Mechanics.Packet.FiniteClopenInterchange.SuppliedExactCells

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

/-! ## Canonical equivalences after exactness -/

noncomputable def behavioralRestrictionEquiv (E : C.IsExact) :
    globalPacket.algebra.behavioral ≃ₐ[k] localPacket.algebra.behavioral :=
  AlgEquiv.ofBijective C.behavioralRestriction E.behavioral_bijective

noncomputable def formulaRestrictionEquiv (E : C.IsExact) :
    globalPacket.algebra.formula ≃ₐ[k] localPacket.algebra.formula :=
  AlgEquiv.ofBijective C.formulaRestriction E.formula_bijective

noncomputable def baseRestrictionEquiv (E : C.IsExact) :
    globalPacket.algebra.base ≃ₐ[k] localPacket.algebra.base :=
  AlgEquiv.ofBijective C.baseRestriction E.base_bijective

noncomputable def observationRestrictionEquiv (E : C.IsExact) :
    globalPacket.moduleCell.observation ≃ₗ[k] localPacket.moduleCell.observation :=
  LinearEquiv.ofBijective C.observationRestriction E.observation_bijective

noncomputable def selectedRestrictionEquiv (E : C.IsExact) :
    globalPacket.moduleCell.selected ≃ₗ[k] localPacket.moduleCell.selected :=
  LinearEquiv.ofBijective C.selectedRestriction E.selected_bijective

noncomputable def futureRestrictionEquiv (E : C.IsExact) :
    globalPacket.moduleCell.future ≃ₗ[k] localPacket.moduleCell.future :=
  LinearEquiv.ofBijective C.futureRestriction E.future_bijective

/-- The six contravariant packet maps are the inverses of the formed forward restrictions. -/
noncomputable abbrev behavioralEquiv (E : C.IsExact) := (C.behavioralRestrictionEquiv E).symm
noncomputable abbrev formulaEquiv (E : C.IsExact) := (C.formulaRestrictionEquiv E).symm
noncomputable abbrev baseEquiv (E : C.IsExact) := (C.baseRestrictionEquiv E).symm
noncomputable abbrev observationEquiv (E : C.IsExact) := (C.observationRestrictionEquiv E).symm
noncomputable abbrev selectedEquiv (E : C.IsExact) := (C.selectedRestrictionEquiv E).symm
noncomputable abbrev futureEquiv (E : C.IsExact) := (C.futureRestrictionEquiv E).symm

theorem behavioralEquiv_apply (E : C.IsExact) (f : localPacket.algebra.behavioral)
    (y : globalPacket.state.quotient.target.State c) :
    (C.behavioralEquiv E f).1 y = f.1 (C.stateEquiv E.state y) := by
  rw [← E.behavioral_semantic]
  exact congrArg (fun q => q.1 (C.stateEquiv E.state y))
    ((C.behavioralRestrictionEquiv E).apply_symm_apply f)

theorem formulaEquiv_apply (E : C.IsExact) (f : localPacket.algebra.formula)
    (y : globalPacket.state.quotient.target.State c) :
    (C.formulaEquiv E f).1 y = f.1 (C.stateEquiv E.state y) := by
  rw [← E.formula_semantic]
  exact congrArg (fun q => q.1 (C.stateEquiv E.state y))
    ((C.formulaRestrictionEquiv E).apply_symm_apply f)

theorem baseEquiv_apply (E : C.IsExact) (f : localPacket.algebra.base)
    (y : globalPacket.state.quotient.target.State c) :
    (C.baseEquiv E f).1 y = f.1 (C.stateEquiv E.state y) := by
  rw [← E.base_semantic]
  exact congrArg (fun q => q.1 (C.stateEquiv E.state y))
    ((C.baseRestrictionEquiv E).apply_symm_apply f)

theorem observationEquiv_apply (E : C.IsExact) (f : localPacket.moduleCell.observation)
    (y : globalPacket.state.quotient.target.State c) :
    (C.observationEquiv E f).1 y = f.1 (C.stateEquiv E.state y) := by
  rw [← E.observation_semantic]
  exact congrArg (fun q => q.1 (C.stateEquiv E.state y))
    ((C.observationRestrictionEquiv E).apply_symm_apply f)

theorem selectedEquiv_apply (E : C.IsExact) (f : localPacket.moduleCell.selected)
    (y : globalPacket.state.quotient.target.State c) :
    (C.selectedEquiv E f).1 y = f.1 (C.stateEquiv E.state y) := by
  rw [← E.selected_semantic]
  exact congrArg (fun q => q.1 (C.stateEquiv E.state y))
    ((C.selectedRestrictionEquiv E).apply_symm_apply f)

theorem futureEquiv_apply (E : C.IsExact) (f : localPacket.moduleCell.future)
    (y : globalPacket.state.quotient.target.State c) :
    (C.futureEquiv E f).1 y = f.1 (C.stateEquiv E.state y) := by
  rw [← E.future_semantic]
  exact congrArg (fun q => q.1 (C.stateEquiv E.state y))
    ((C.futureRestrictionEquiv E).apply_symm_apply f)

end FiniteClopenInterchangeCandidate

end VerificationKernel.Mechanics.Packet

end
