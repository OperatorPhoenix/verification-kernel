import VerificationKernel.Mechanics.Descent.FiniteCechLiteralEffectivity
import VerificationKernel.Mechanics.Descent.MarkedFiniteCechReturn
import VerificationKernel.Mechanics.Descent.MarkedSectionCechFubini

/-!
# Selected finite Čech return for coherent global marking choices

The global-section Fubini equivalence identifies marked cartesian sections
with the category of elements of arrowwise coherent global marking choices.
For an actual selected finite effective cover, its inverse may therefore be
followed by canonical literal Čech restriction.  The existing
literal-to-concrete equivalence then gives the corresponding concrete
marked return.

The comparison with direct concrete marked restriction is a natural
isomorphism obtained by left-whiskering
`canonicalLiteralToConcreteComparison`.  No literal/concrete endpoint
equality is asserted.

This is only the global-source compatibility half.  It does not construct
the still-missing target `DescMark` Fubini decomposition or claim any
packet, realization, admission, carrier-changing, or whole-ladder result.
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

/-- Coherent global marking choices first assemble to marked cartesian
sections and then undergo canonical literal Čech restriction. -/
noncomputable def globalChoicesLiteralCechEquivalence
    (cover : SelectedFiniteEffectiveCover q)
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E) :
    (globalSectionMarking M).Elements ≌
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover
          (MarkedTotalTransport M)) :=
  (globalSectionCategoryOfElementsEquivalence M).symm.trans
    (cartesianSections_equiv_descent cover (MarkedTotalTransport M))

/-- The forward functor is exactly global marked assembly followed by
canonical literal restriction. -/
@[simp]
theorem globalChoicesLiteralCechEquivalence_functor
    (cover : SelectedFiniteEffectiveCover q)
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E) :
    (globalChoicesLiteralCechEquivalence cover M).functor =
      (globalSectionCategoryOfElementsEquivalence M).inverse ⋙
        canonicalLiteralRestriction cover (MarkedTotalTransport M) := by
  rfl

/-- Package the already proved literal-to-concrete marked descent transfer
as an equivalence for the total category-of-elements transport. -/
noncomputable def markedLiteralToConcreteCechEquivalence
    (cover : SelectedFiniteEffectiveCover q)
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E) :
    CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover
          (MarkedTotalTransport M)) ≌
      ConcreteCechDescentGroupoid q (MarkedTotalTransport M) := by
  letI :
      (literalToConcreteDescentFunctor cover
        (MarkedTotalTransport M)).IsEquivalence :=
    literalToConcreteDescentFunctor_isEquivalence cover
      (MarkedTotalTransport M)
  exact
    (literalToConcreteDescentFunctor cover
      (MarkedTotalTransport M)).asEquivalence

/-- The packaged transfer retains the established literal-to-concrete
functor as its forward direction. -/
@[simp]
theorem markedLiteralToConcreteCechEquivalence_functor
    (cover : SelectedFiniteEffectiveCover q)
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E) :
    (markedLiteralToConcreteCechEquivalence cover M).functor =
      literalToConcreteDescentFunctor cover
        (MarkedTotalTransport M) := by
  rfl

/-- Selected-cover return from coherent global marking choices to concrete
marked Čech descent, factored through literal Čech descent. -/
noncomputable def globalChoicesConcreteCechEquivalence
    (cover : SelectedFiniteEffectiveCover q)
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E) :
    (globalSectionMarking M).Elements ≌
      ConcreteCechDescentGroupoid q (MarkedTotalTransport M) :=
  (globalChoicesLiteralCechEquivalence cover M).trans
    (markedLiteralToConcreteCechEquivalence cover M)

/-- The direct route first assembles a coherent global marking choice and
then applies the selected cover's concrete marked restriction. -/
noncomputable def directGlobalChoicesConcreteRestriction
    (cover : SelectedFiniteEffectiveCover q)
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E) :
    (globalSectionMarking M).Elements ⥤
      ConcreteCechDescentGroupoid q (MarkedTotalTransport M) :=
  (globalSectionCategoryOfElementsEquivalence M).inverse ⋙
    (markedFiniteCechReturn cover M).functor

/-- Literal restriction followed by literal-to-concrete transfer agrees
naturally with direct concrete marked restriction.  The witness is the
existing canonical comparison triangle, left-whiskered by global marked
assembly; it is not an endpoint equality. -/
noncomputable def globalChoicesLiteralThenConcreteComparison
    (cover : SelectedFiniteEffectiveCover q)
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E) :
    (globalChoicesConcreteCechEquivalence cover M).functor ≅
      directGlobalChoicesConcreteRestriction cover M := by
  exact
    Functor.isoWhiskerLeft
      (globalSectionCategoryOfElementsEquivalence M).inverse
      (canonicalLiteralToConcreteComparison cover
        (MarkedTotalTransport M))

/-!
## Scope boundary

The result starts from the source-side Grothendieck construction of
coherent global marks and returns it across one selected finite effective
cover.  It does not provide a forgetful functor from total Čech descent to
base Čech descent, a target `DescMark`, or the second Fubini equivalence.
-/

end VerificationKernel.Mechanics.Descent
