import VerificationKernel.Mechanics.Descent.FiniteBooleanFrameDescent
import VerificationKernel.Mechanics.Descent.FiniteFlagDescent
import VerificationKernel.Mechanics.Packet.FiniteClopenInterchange.CompletionOverlay

noncomputable section

open Function Set Topology

universe
  uDoctrine uGlobalState uLocalState uScalar
  uGlobalOpen uLocalOpen uData uI uK uReason

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem
open VerificationKernel.Mechanics.Descent

/-! ## Packet-flag presentations on the completed support -/

/-- One packet subalgebra on each endpoint, presented as the global and local
members of one finite atom-patching datum.

The two presentation equivalences are formation data.  Their semantic
compatibility with completed-state evaluation is a later comparison law.
The equivalence between the two packet flags is derived, not supplied. -/
structure SubalgebraFlagBridge
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    (B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K)
    [Finite B]
    (chart : I → B)
    {k : Type uScalar}
    [CommSemiring k]
    (mask :
      VerificationKernel.Mechanics.Descent.FiniteAtomPatching.BooleanMaskAction B k)
    {GlobalState : Type uGlobalState}
    {LocalState : Type uLocalState}
    (globalFlag : Subalgebra k (GlobalState → k))
    (localFlag : Subalgebra k (LocalState → k)) where
  descent :
    VerificationKernel.Mechanics.Descent.FiniteFlagDescent.SubalgebraDatum
      B chart mask
  globalPresentation :
    globalFlag ≃ₐ[k] descent.globalFlag
  localPresentation :
    localFlag ≃ₐ[k] descent.localFlag

namespace SubalgebraFlagBridge

variable
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    {B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K}
    [Finite B]
    {chart : I → B}
    {k : Type uScalar}
    [CommSemiring k]
    {mask :
      VerificationKernel.Mechanics.Descent.FiniteAtomPatching.BooleanMaskAction B k}
    {GlobalState : Type uGlobalState}
    {LocalState : Type uLocalState}
    {globalFlag : Subalgebra k (GlobalState → k)}
    {localFlag : Subalgebra k (LocalState → k)}
    (F :
      SubalgebraFlagBridge B chart mask globalFlag localFlag)

/-- The canonical local-to-global algebra equivalence.  Its middle factor is
the equality proved by finite atom patching. -/
noncomputable def localEquivGlobal :
    localFlag ≃ₐ[k] globalFlag :=
  F.localPresentation.trans
    ((F.descent.localEquivGlobal).trans
      F.globalPresentation.symm)

theorem localEquivGlobal_bijective :
    Function.Bijective F.localEquivGlobal :=
  F.localEquivGlobal.bijective

/-- The canonical global-to-local restriction equivalence.  This is the
formation-facing orientation: a non-surjective global restriction remains
a formed defect, while its contravariant inverse is available only after
exactness. -/
noncomputable def globalEquivLocal :
    globalFlag ≃ₐ[k] localFlag :=
  F.localEquivGlobal.symm

theorem globalEquivLocal_bijective :
    Function.Bijective F.globalEquivLocal :=
  F.globalEquivLocal.bijective

/-- Evaluation compatibility of the two completed-support presentations.
This is a comparison law, not a consequence of the abstract algebra
equivalences. -/
structure IsSemantic
    (globalCompletedState : GlobalState → K)
    (localCompletedState : LocalState → K) : Prop where
  global_evaluation :
    ∀ (f : globalFlag) (y : GlobalState),
      (F.globalPresentation f).1 (globalCompletedState y) = f.1 y
  local_evaluation :
    ∀ (f : localFlag) (y : LocalState),
      (F.localPresentation f).1 (localCompletedState y) = f.1 y

/-- Once the two completed-state maps commute, the atom-patched canonical
algebra equivalence is literally pullback along the exact packet-state
equivalence. -/
theorem localEquivGlobal_apply_of_semantic
    {globalCompletedState : GlobalState → K}
    {localCompletedState : LocalState → K}
    (semantic :
      F.IsSemantic globalCompletedState localCompletedState)
    (stateEquiv : GlobalState ≃ LocalState)
    (supportSquare :
      ∀ y : GlobalState,
        localCompletedState (stateEquiv y) =
          globalCompletedState y)
    (f : localFlag)
    (y : GlobalState) :
    (F.localEquivGlobal f).1 y =
      f.1 (stateEquiv y) := by
  calc
    (F.localEquivGlobal f).1 y =
        (F.globalPresentation (F.localEquivGlobal f)).1
          (globalCompletedState y) := by
            symm
            exact semantic.global_evaluation _ y
    _ = (F.localPresentation f).1
          (globalCompletedState y) := by
            simp [localEquivGlobal]
    _ = (F.localPresentation f).1
          (localCompletedState (stateEquiv y)) := by
            rw [supportSquare y]
    _ = f.1 (stateEquiv y) :=
      semantic.local_evaluation _ _

/-- The forward restriction orientation evaluates through the inverse state
equivalence.  It is derived from the same semantic presentations, not added
as a second compatibility assumption. -/
theorem globalEquivLocal_apply_of_semantic
    {globalCompletedState : GlobalState → K}
    {localCompletedState : LocalState → K}
    (semantic :
      F.IsSemantic globalCompletedState localCompletedState)
    (stateEquiv : GlobalState ≃ LocalState)
    (supportSquare :
      ∀ y : GlobalState,
        localCompletedState (stateEquiv y) =
          globalCompletedState y)
    (f : globalFlag)
    (z : LocalState) :
    (F.globalEquivLocal f).1 z =
      f.1 (stateEquiv.symm z) := by
  have h :=
    F.localEquivGlobal_apply_of_semantic
      semantic stateEquiv supportSquare
      (F.globalEquivLocal f) (stateEquiv.symm z)
  simpa [globalEquivLocal] using h.symm

end SubalgebraFlagBridge

/-- One packet submodule on each endpoint, presented as the global and local
members of one independent finite atom-patching datum. -/
structure SubmoduleFlagBridge
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    (B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K)
    [Finite B]
    (chart : I → B)
    {k : Type uScalar}
    [Semiring k]
    (mask :
      VerificationKernel.Mechanics.Descent.FiniteAtomPatching.BooleanMaskAction B k)
    {GlobalState : Type uGlobalState}
    {LocalState : Type uLocalState}
    (globalFlag : Submodule k (GlobalState → k))
    (localFlag : Submodule k (LocalState → k)) where
  descent :
    VerificationKernel.Mechanics.Descent.FiniteFlagDescent.SubmoduleDatum
      (R := k) (M := k) B chart mask
  globalPresentation :
    globalFlag ≃ₗ[k] descent.globalFlag
  localPresentation :
    localFlag ≃ₗ[k] descent.localFlag

namespace SubmoduleFlagBridge

variable
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    {B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K}
    [Finite B]
    {chart : I → B}
    {k : Type uScalar}
    [Semiring k]
    {mask :
      VerificationKernel.Mechanics.Descent.FiniteAtomPatching.BooleanMaskAction B k}
    {GlobalState : Type uGlobalState}
    {LocalState : Type uLocalState}
    {globalFlag : Submodule k (GlobalState → k)}
    {localFlag : Submodule k (LocalState → k)}
    (F :
      SubmoduleFlagBridge B chart mask globalFlag localFlag)

/-- The canonical local-to-global linear equivalence.  Its middle factor is
proved independently from the algebra branch. -/
noncomputable def localEquivGlobal :
    localFlag ≃ₗ[k] globalFlag :=
  F.localPresentation.trans
    ((F.descent.localEquivGlobal).trans
      F.globalPresentation.symm)

theorem localEquivGlobal_bijective :
    Function.Bijective F.localEquivGlobal :=
  F.localEquivGlobal.bijective

/-- The forward global-to-local module restriction equivalence. -/
noncomputable def globalEquivLocal :
    globalFlag ≃ₗ[k] localFlag :=
  F.localEquivGlobal.symm

theorem globalEquivLocal_bijective :
    Function.Bijective F.globalEquivLocal :=
  F.globalEquivLocal.bijective

/-- Evaluation compatibility of the two completed-support presentations. -/
structure IsSemantic
    (globalCompletedState : GlobalState → K)
    (localCompletedState : LocalState → K) : Prop where
  global_evaluation :
    ∀ (f : globalFlag) (y : GlobalState),
      (F.globalPresentation f).1 (globalCompletedState y) = f.1 y
  local_evaluation :
    ∀ (f : localFlag) (y : LocalState),
      (F.localPresentation f).1 (localCompletedState y) = f.1 y

/-- The independently patched module equivalence is literal state
pullback once its two presentations and the completed-support square are
exact. -/
theorem localEquivGlobal_apply_of_semantic
    {globalCompletedState : GlobalState → K}
    {localCompletedState : LocalState → K}
    (semantic :
      F.IsSemantic globalCompletedState localCompletedState)
    (stateEquiv : GlobalState ≃ LocalState)
    (supportSquare :
      ∀ y : GlobalState,
        localCompletedState (stateEquiv y) =
          globalCompletedState y)
    (f : localFlag)
    (y : GlobalState) :
    (F.localEquivGlobal f).1 y =
      f.1 (stateEquiv y) := by
  calc
    (F.localEquivGlobal f).1 y =
        (F.globalPresentation (F.localEquivGlobal f)).1
          (globalCompletedState y) := by
            symm
            exact semantic.global_evaluation _ y
    _ = (F.localPresentation f).1
          (globalCompletedState y) := by
            simp [localEquivGlobal]
    _ = (F.localPresentation f).1
          (localCompletedState (stateEquiv y)) := by
            rw [supportSquare y]
    _ = f.1 (stateEquiv y) :=
      semantic.local_evaluation _ _

/-- The forward module restriction evaluates through the inverse state
equivalence. -/
theorem globalEquivLocal_apply_of_semantic
    {globalCompletedState : GlobalState → K}
    {localCompletedState : LocalState → K}
    (semantic :
      F.IsSemantic globalCompletedState localCompletedState)
    (stateEquiv : GlobalState ≃ LocalState)
    (supportSquare :
      ∀ y : GlobalState,
        localCompletedState (stateEquiv y) =
          globalCompletedState y)
    (f : globalFlag)
    (z : LocalState) :
    (F.globalEquivLocal f).1 z =
      f.1 (stateEquiv.symm z) := by
  have h :=
    F.localEquivGlobal_apply_of_semantic
      semantic stateEquiv supportSquare
      (F.globalEquivLocal f) (stateEquiv.symm z)
  simpa [globalEquivLocal] using h.symm

end SubmoduleFlagBridge

/-! ## Canonical finite-frame comparison -/

/-- The local operational-open object associated with one strict finite
chart family. -/
abbrev FiniteClopenLocalFrame
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    (B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K)
    (chart : I → B) :=
  VerificationKernel.Mechanics.Descent.FiniteBooleanFrameDescent.MatchingCorner chart

/-- A pointwise finite chart cover gives the canonical bounded distributive
order equivalence from global guards to compatible local corners. -/
noncomputable def finiteClopenFrameEquiv
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    (B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K)
    (chart : I → B)
    (cover :
      VerificationKernel.Mechanics.Descent.FiniteAtomPatching.GuardCover B chart) :
    B ≃o FiniteClopenLocalFrame B chart :=
  VerificationKernel.Mechanics.Descent.FiniteBooleanFrameDescent.restrictionOrderIso
    chart
    ((VerificationKernel.Mechanics.Descent.FiniteAtomPatching.guardCover_iff_finset_sup_eq_top
      B chart).1 cover)

/-- The canonical frame comparison is bijective; this component is derived
from finite coverage rather than included among supplied exact cells. -/
theorem finiteClopenFrameEquiv_bijective
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    (B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K)
    (chart : I → B)
    (cover :
      VerificationKernel.Mechanics.Descent.FiniteAtomPatching.GuardCover B chart) :
    Function.Bijective (finiteClopenFrameEquiv B chart cover) :=
  (finiteClopenFrameEquiv B chart cover).bijective

end VerificationKernel.Mechanics.Packet

end
