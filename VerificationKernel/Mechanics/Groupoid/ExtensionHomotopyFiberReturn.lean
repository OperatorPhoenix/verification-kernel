import VerificationKernel.Mechanics.Groupoid.ExtensionHomotopyFiberBaseChange

/-!
# Exact return along extension homotopy-fiber base change

F4 Unit 10 uses the same homotopy-fiber comparison for the realization row
and the admission row.  This file extracts the object-level return statement
from the already checked groupoid equivalence without erasing that stronger
equivalence.

The result is deliberately generic.  It does not identify either extension
functor with a packet, realization, or admission doctrine, and it does not
claim that any cover-return gate has been discharged.
-/

noncomputable section

open CategoryTheory

universe vC vD vC' vD' uC uD uC' uD'

namespace VerificationKernel.Mechanics.Groupoid

variable {C : Type uC} [CategoryTheory.Groupoid.{vC} C]
variable {D : Type uD} [CategoryTheory.Groupoid.{vD} D]
variable {C' : Type uC'} [CategoryTheory.Groupoid.{vC'} C']
variable {D' : Type uD'} [CategoryTheory.Groupoid.{vD'} D']

variable {r : C ⥤ D} {r' : C' ⥤ D'}
variable (F : C ⥤ C') (G : D ⥤ D')
variable {d : D} {d' : D'}
variable (square : F ⋙ r' ≅ r ⋙ G)
variable (boundary : G.obj d ≅ d')

/-- An equivalence of extension homotopy fibers preserves and reflects
nonemptiness.  The proof uses both directions of the packaged equivalence,
so no choice of a preferred extension is introduced. -/
theorem extensionHomotopyFiberBaseChange_nonempty_iff
    (square : F ⋙ r' ≅ r ⋙ G)
    (boundary : G.obj d ≅ d')
    [F.IsEquivalence] [G.Full] [G.Faithful] :
    Nonempty (extensionHomotopyFiber r d) ↔
      Nonempty (extensionHomotopyFiber r' d') := by
  constructor
  · rintro ⟨e⟩
    exact
      ⟨(extensionHomotopyFiberBaseChangeEquivalence
          F G square boundary).functor.obj e⟩
  · rintro ⟨e'⟩
    exact
      ⟨(extensionHomotopyFiberBaseChangeEquivalence
          F G square boundary).inverse.obj e'⟩

/-- Exact object-level return criterion induced by generic homotopy-fiber
base change.

This is the reusable proposition instantiated by both extension rows.  It is
strictly weaker than the retained groupoid equivalence: it records existence
but not extension components or residual automorphisms.
-/
theorem extensionExists_baseChange_iff
    (square : F ⋙ r' ≅ r ⋙ G)
    (boundary : G.obj d ≅ d')
    [F.IsEquivalence] [G.Full] [G.Faithful] :
    ExtensionExists r d ↔ ExtensionExists r' d' := by
  rw [extensionExists_iff_nonempty, extensionExists_iff_nonempty]
  exact
    extensionHomotopyFiberBaseChange_nonempty_iff
      F G square boundary

end VerificationKernel.Mechanics.Groupoid
