import VerificationKernel.Mechanics.Descent.FiniteCechLiteralTransfer

/-!
# Canonical literal finite Čech effectivity

The literal-to-concrete transfer is fully faithful by the preceding layer.
Concrete finite Čech effectivity supplies its essential surjectivity through
the canonical comparison triangle.  Categorical two-of-three then proves
that canonical literal restriction is an equivalence.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}

/-- Literal-to-concrete descent transfer is essentially surjective.  For a
concrete descent object, choose its inverse image under concrete effectivity;
the comparison triangle followed by the concrete counit gives the required
isomorphism. -/
theorem literalToConcreteDescentFunctor_essSurj
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    (literalToConcreteDescentFunctor cover E).EssSurj where
  mem_essImage descent := by
    refine
      ⟨(canonicalLiteralRestriction cover E).obj
          ((cover.concreteCechRestrictionEquivalence E).inverse.obj descent),
        ⟨?_⟩⟩
    exact
      (canonicalLiteralToConcreteComparison cover E).app
          ((cover.concreteCechRestrictionEquivalence E).inverse.obj descent) ≪≫
        (by
          simpa only [
            cover.concreteCechRestrictionEquivalence_functor E,
            Functor.comp_obj,
            Functor.id_obj
          ] using
            (cover.concreteCechRestrictionEquivalence E).counitIso.app descent)

/-- Literal-to-concrete descent transfer is an equivalence. -/
theorem literalToConcreteDescentFunctor_isEquivalence
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    (literalToConcreteDescentFunctor cover E).IsEquivalence where
  faithful := literalToConcreteDescentFunctor_faithful cover E
  full := literalToConcreteDescentFunctor_full cover E
  essSurj := literalToConcreteDescentFunctor_essSurj cover E

/-- Canonical restriction from global cartesian sections to literal finite
Čech descent data is an equivalence. -/
theorem canonicalLiteralRestriction_isEquivalence
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    (canonicalLiteralRestriction cover E).IsEquivalence := by
  letI :
      (literalToConcreteDescentFunctor cover E).IsEquivalence :=
    literalToConcreteDescentFunctor_isEquivalence cover E
  letI :
      (concreteCechRestrictionFunctor
        (q := q) (E := E)).IsEquivalence :=
    cover.concreteCechRestriction_isEquivalence
  letI :
      (canonicalLiteralRestriction cover E ⋙
        literalToConcreteDescentFunctor cover E).IsEquivalence :=
    Functor.isEquivalence_of_iso
      (canonicalLiteralToConcreteComparison cover E).symm
  exact
    Functor.isEquivalence_of_comp_right
      (canonicalLiteralRestriction cover E)
      (literalToConcreteDescentFunctor cover E)

/-- The canonical equivalence between global cartesian sections and literal
finite Čech descent data. -/
noncomputable def cartesianSections_equiv_descent
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    CartesianSectionGroupoid E ≌
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E) := by
  letI :
      (canonicalLiteralRestriction cover E).IsEquivalence :=
    canonicalLiteralRestriction_isEquivalence cover E
  exact (canonicalLiteralRestriction cover E).asEquivalence

/-- The forward functor of the packaged equivalence is exactly canonical
literal restriction. -/
@[simp]
theorem cartesianSections_equiv_descent_functor
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    (cartesianSections_equiv_descent cover E).functor =
      canonicalLiteralRestriction cover E := by
  rfl

end VerificationKernel.Mechanics.Descent
