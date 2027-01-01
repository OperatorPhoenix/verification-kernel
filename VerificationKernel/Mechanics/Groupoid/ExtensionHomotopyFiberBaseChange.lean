import VerificationKernel.Mechanics.Groupoid.ExtensionHomotopyFiber

/-!
# Base change for extension homotopy fibers

F4 Unit 10, generic fiber-base-change layer.  A commuting square of groupoid
functors, together with an arbitrary isomorphism from the transported marked
boundary to a new boundary, induces the corresponding functor between
extension homotopy fibers.  Mathlib's costructured-arrow theorem then shows
that this functor is an equivalence under the exact hypotheses needed there:
the source comparison is an equivalence, while the boundary comparison is
full and faithful.

The natural-isomorphism orientation

`F ⋙ r' ≅ r ⋙ G`

is load bearing.  On a marked extension `(c, u)`, it produces the composite

`r' (F c) ⟶ G (r c) ⟶ G d ⟶ d'`.

This file does not construct a custom quasi-inverse, assume essential
surjectivity of `G`, import the Unit 9 obstruction theory, or prove any packet,
realization, admission, cover, or descent theorem.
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

/-- Base change of a marked extension along a naturally commuting square and
an arbitrary isomorphism of the transported boundary with the target
boundary. -/
def extensionHomotopyFiberBaseChangeFunctor :
    extensionHomotopyFiber r d ⥤ extensionHomotopyFiber r' d' :=
  CostructuredArrow.map₂ square.hom boundary.hom

@[simp]
theorem extensionHomotopyFiberBaseChangeFunctor_obj_left
    (e : extensionHomotopyFiber r d) :
    ((extensionHomotopyFiberBaseChangeFunctor F G square boundary).obj e).left =
      F.obj e.left :=
  rfl

@[simp]
theorem extensionHomotopyFiberBaseChangeFunctor_obj_hom
    (e : extensionHomotopyFiber r d) :
    ((extensionHomotopyFiberBaseChangeFunctor F G square boundary).obj e).hom =
      square.hom.app e.left ≫ G.map e.hom ≫ boundary.hom :=
  by
    exact CostructuredArrow.map₂_obj_hom square.hom boundary.hom e

@[simp]
theorem extensionHomotopyFiberBaseChangeFunctor_map_left
    {e e' : extensionHomotopyFiber r d} (f : e ⟶ e') :
    ((extensionHomotopyFiberBaseChangeFunctor F G square boundary).map f).left =
      F.map f.left :=
  rfl

/-- The generic extension-fiber base-change functor is an equivalence when the
comparison on extension objects is an equivalence and the boundary comparison
is fully faithful.  Essential surjectivity of `G` is not required. -/
theorem extensionHomotopyFiberBaseChangeFunctor_isEquivalence
    [F.IsEquivalence] [G.Full] [G.Faithful] :
    (extensionHomotopyFiberBaseChangeFunctor F G square boundary).IsEquivalence := by
  dsimp only [extensionHomotopyFiberBaseChangeFunctor]
  infer_instance

/-- The packaged equivalence of extension homotopy fibers supplied by generic
costructured-arrow base change. -/
noncomputable def extensionHomotopyFiberBaseChangeEquivalence
    [F.IsEquivalence] [G.Full] [G.Faithful] :
    extensionHomotopyFiber r d ≌ extensionHomotopyFiber r' d' := by
  letI :=
    extensionHomotopyFiberBaseChangeFunctor_isEquivalence
      F G square boundary
  exact (extensionHomotopyFiberBaseChangeFunctor F G square boundary).asEquivalence

@[simp]
theorem extensionHomotopyFiberBaseChangeEquivalence_functor
    [F.IsEquivalence] [G.Full] [G.Faithful] :
    (extensionHomotopyFiberBaseChangeEquivalence F G square boundary).functor =
      extensionHomotopyFiberBaseChangeFunctor F G square boundary :=
  rfl

end VerificationKernel.Mechanics.Groupoid
