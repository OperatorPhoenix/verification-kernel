import VerificationKernel.Mechanics.Descent.FiniteCechEffectiveDescent
import VerificationKernel.Mechanics.Descent.MarkedGrothendieckDescent

/-!
# Selected finite Čech return for coherent markings

F4 Unit 10 separates structural marked Fubini from marked return
effectivity.  A coherent type-valued marking produces an actual normalized
category-of-elements transport.  Therefore an actual selected finite
effective cover may be applied to that total transport by Unit 8.

This file records precisely that return equivalence and its canonical
forward functor.  It does not prove the two structural Fubini
decompositions, compatibility with those decompositions, or any packet,
realization, admission, carrier-changing, or whole-ladder theorem.
-/

noncomputable section

open CategoryTheory

universe u uF vF uM

namespace VerificationKernel.Mechanics.Descent

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}

/-- The exact Unit 8 return equivalence for the total
category-of-elements transport of a coherent marking. -/
noncomputable def markedFiniteCechReturn
    (cover : SelectedFiniteEffectiveCover q)
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E) :
    CartesianSectionGroupoid
        (M.categoryOfElementsTransport (E := E)) ≌
      ConcreteCechDescentGroupoid q
        (M.categoryOfElementsTransport (E := E)) :=
  cover.concreteCechRestrictionEquivalence
    (M.categoryOfElementsTransport (E := E))

/-- Marked return uses the canonical concrete Čech restriction functor
itself; the selected-cover theorem does not substitute an arbitrary
equivalent comparison. -/
@[simp]
theorem markedFiniteCechReturn_functor
    (cover : SelectedFiniteEffectiveCover q)
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E) :
    (markedFiniteCechReturn cover M).functor =
      concreteCechRestrictionFunctor
        (q := q)
        (E := M.categoryOfElementsTransport (E := E)) :=
  rfl

/-- The canonical marked restriction is an equivalence whenever the cover
is supplied as a selected finite effective cover. -/
theorem markedConcreteCechRestriction_isEquivalence
    (cover : SelectedFiniteEffectiveCover q)
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E) :
    (concreteCechRestrictionFunctor
      (q := q)
      (E := M.categoryOfElementsTransport (E := E))).IsEquivalence :=
  cover.concreteCechRestriction_isEquivalence

end VerificationKernel.Mechanics.Descent
