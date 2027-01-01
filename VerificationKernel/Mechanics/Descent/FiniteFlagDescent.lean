import VerificationKernel.Mechanics.Descent.FiniteAtomPatching

/-!
# Independent finite-clopen descent for selected algebra and module flags

F3 Unit 12, subproof 4.  The atom-patching theorem gives a local
characterization of one mask-stable additive function class.  This file
turns that characterization into the canonical equality and equivalence
between a supplied global flag and a supplied locally descended flag.

The construction is deliberately flagwise.  Behavioral, formula, and base
algebras require three separate data records; observation, selected, and
future modules require three more.  Exactness of one flag therefore cannot
be used as evidence for another.

No packet, completed support, state comparison, topology, path, receipt, or
higher-coherence cell is constructed here.
-/

noncomputable section

open Function Set
open VerificationKernel.Mechanics.Topology
open VerificationKernel.Mechanics.Descent.FiniteAtomPatching

universe uK uI uR uM

namespace VerificationKernel.Mechanics.Descent.FiniteFlagDescent

/-! ## One selected subalgebra flag -/

/-- A supplied locally descended subalgebra together with its exact
chartwise membership description relative to one global mask-stable
subalgebra.

The local flag is independent data.  Its `local_mem_iff` field, rather than
its name or ambient carrier, is what lets finite atom patching identify it
with the global flag. -/
structure SubalgebraDatum
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    (chart : I → B)
    {R : Type uR}
    [CommSemiring R]
    (mask : BooleanMaskAction B R) where
  globalFlag : Subalgebra R (K → R)
  localFlag : Subalgebra R (K → R)
  cover : GuardCover B chart
  global_mask_stable :
    ∀ (U : B) (f : K → R),
      f ∈ globalFlag → mask.mask U f ∈ globalFlag
  local_mem_iff :
    ∀ f : K → R,
      f ∈ localFlag ↔
        ∀ i : I,
          ∃ g : K → R,
            g ∈ globalFlag ∧ Set.EqOn g f (chart i : Set K)

namespace SubalgebraDatum

variable
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    {B : ConcreteGuardAlgebra K}
    [Finite B]
    {chart : I → B}
    {R : Type uR}
    [CommSemiring R]
    {mask : BooleanMaskAction B R}
    (D : SubalgebraDatum B chart mask)

/-- The supplied local subalgebra is exactly the global one.  Surjectivity
is the finite atom-patching direction; the reverse direction is restriction
of a global member to itself on every chart. -/
theorem local_eq_global :
    D.localFlag = D.globalFlag := by
  ext f
  rw [D.local_mem_iff]
  exact
    (subalgebra_mem_iff_locallyExtendable
      B mask D.globalFlag D.global_mask_stable
      chart D.cover f).symm

/-- Canonical algebra equivalence furnished by the proved equality. -/
noncomputable def localEquivGlobal :
    D.localFlag ≃ₐ[R] D.globalFlag :=
  Subalgebra.equivOfEq D.localFlag D.globalFlag D.local_eq_global

@[simp]
theorem localEquivGlobal_apply
    (f : D.localFlag) :
    (D.localEquivGlobal f : K → R) = f.1 :=
  rfl

theorem localEquivGlobal_bijective :
    Function.Bijective D.localEquivGlobal :=
  D.localEquivGlobal.bijective

end SubalgebraDatum

/-! ## One selected submodule flag -/

/-- A supplied locally descended submodule together with its exact
chartwise membership description relative to one global mask-stable
submodule. -/
structure SubmoduleDatum
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    (chart : I → B)
    {R : Type uR}
    {M : Type uM}
    [Semiring R]
    [AddCommMonoid M]
    [Module R M]
    (mask : BooleanMaskAction B M) where
  globalFlag : Submodule R (K → M)
  localFlag : Submodule R (K → M)
  cover : GuardCover B chart
  global_mask_stable :
    ∀ (U : B) (f : K → M),
      f ∈ globalFlag → mask.mask U f ∈ globalFlag
  local_mem_iff :
    ∀ f : K → M,
      f ∈ localFlag ↔
        ∀ i : I,
          ∃ g : K → M,
            g ∈ globalFlag ∧ Set.EqOn g f (chart i : Set K)

namespace SubmoduleDatum

variable
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    {B : ConcreteGuardAlgebra K}
    [Finite B]
    {chart : I → B}
    {R : Type uR}
    {M : Type uM}
    [Semiring R]
    [AddCommMonoid M]
    [Module R M]
    {mask : BooleanMaskAction B M}
    (D : SubmoduleDatum (R := R) (M := M) B chart mask)

/-- The supplied local submodule is exactly the global one.  This theorem is
independent of the subalgebra theorem and assumes its own mask stability and
local membership characterization. -/
theorem local_eq_global :
    D.localFlag = D.globalFlag := by
  ext f
  rw [D.local_mem_iff]
  exact
    (submodule_mem_iff_locallyExtendable
      B mask D.globalFlag D.global_mask_stable
      chart D.cover f).symm

/-- Canonical linear equivalence furnished by the proved equality. -/
noncomputable def localEquivGlobal :
    D.localFlag ≃ₗ[R] D.globalFlag :=
  LinearEquiv.ofEq D.localFlag D.globalFlag D.local_eq_global

@[simp]
theorem localEquivGlobal_apply
    (f : D.localFlag) :
    (D.localEquivGlobal f : K → M) = f.1 :=
  rfl

theorem localEquivGlobal_bijective :
    Function.Bijective D.localEquivGlobal :=
  D.localEquivGlobal.bijective

end SubmoduleDatum

/-! ## Explicit three-plus-three flag roster -/

/-- The three algebra flags are separately certified.  No field can be
recovered from either of the other two. -/
structure MarkedAlgebraFlags
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    (chart : I → B)
    {R : Type uR}
    [CommSemiring R]
    (mask : BooleanMaskAction B R) where
  behavioral : SubalgebraDatum B chart mask
  formula : SubalgebraDatum B chart mask
  base : SubalgebraDatum B chart mask

namespace MarkedAlgebraFlags

variable
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    {B : ConcreteGuardAlgebra K}
    [Finite B]
    {chart : I → B}
    {R : Type uR}
    [CommSemiring R]
    {mask : BooleanMaskAction B R}
    (D : MarkedAlgebraFlags B chart mask)

/-- All three algebra equalities, retained as three independent conclusions. -/
theorem all_exact :
    D.behavioral.localFlag = D.behavioral.globalFlag ∧
      D.formula.localFlag = D.formula.globalFlag ∧
      D.base.localFlag = D.base.globalFlag :=
  ⟨D.behavioral.local_eq_global,
    D.formula.local_eq_global,
    D.base.local_eq_global⟩

end MarkedAlgebraFlags

/-- The observation, selected, and future modules are separately certified.
In particular, future-module descent supplies no proof for the two earlier
flags. -/
structure PointedModuleFlags
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    (chart : I → B)
    {R : Type uR}
    {M : Type uM}
    [Semiring R]
    [AddCommMonoid M]
    [Module R M]
    (mask : BooleanMaskAction B M) where
  observation : SubmoduleDatum (R := R) (M := M) B chart mask
  selected : SubmoduleDatum (R := R) (M := M) B chart mask
  future : SubmoduleDatum (R := R) (M := M) B chart mask

namespace PointedModuleFlags

variable
    {K : Type uK}
    {I : Type uI}
    [Fintype I]
    {B : ConcreteGuardAlgebra K}
    [Finite B]
    {chart : I → B}
    {R : Type uR}
    {M : Type uM}
    [Semiring R]
    [AddCommMonoid M]
    [Module R M]
    {mask : BooleanMaskAction B M}
    (D : PointedModuleFlags (R := R) (M := M) B chart mask)

/-- All three module equalities, retained as three independent conclusions. -/
theorem all_exact :
    D.observation.localFlag = D.observation.globalFlag ∧
      D.selected.localFlag = D.selected.globalFlag ∧
      D.future.localFlag = D.future.globalFlag :=
  ⟨D.observation.local_eq_global,
    D.selected.local_eq_global,
    D.future.local_eq_global⟩

end PointedModuleFlags

/-!
## Scope boundary

These equivalences are exact equalizers of selected function flags on one
finite Boolean cover.  They do not compare marks, seeds, actions, packet
incidences, completed supports, quotient states, frames, topologies, paths,
outcomes, recoveries, receipts, or coherence cells.  Those remain separate
Unit 12 obligations.
-/

end VerificationKernel.Mechanics.Descent.FiniteFlagDescent
