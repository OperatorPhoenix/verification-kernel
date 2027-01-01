import VerificationKernel.Mechanics.Descent.FiniteCechLiteralTransfer.DescentFunctor

noncomputable section

open CategoryTheory CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B] {q : U ⥤ B}

/-! ## Comparison with canonical global restriction -/

@[simp] theorem cartesianSection_eqToHom_app_hom
    {C : Type u} [Category.{u} C]
    (T : NormalizedGroupoidTransport.{u, u, uF, vF} C)
    {source target : CartesianSectionGroupoid T}
    (h : source = target) (c : C) :
    ((eqToHom h : source ⟶ target).app c).hom =
      eqToHom (congrArg (fun z => z.obj c) h) := by
  subst target
  rfl

/-- The upstairs part of literal restriction followed by degree-zero
transfer is exactly concrete degree-zero restriction. -/
theorem canonicalLiteralToConcrete_upstairs_eq
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    (canonicalCechSectionRestrictionData cover E).globalRestriction.functor ⋙
        literalToConcreteDegreeRestriction q E 0 =
      cartesianSectionRestriction E
        (ConcreteCechDegree.baseFunctor q 0) :=
  cartesianSectionRestriction_comp_canonicalRestrictionFunctorOfEq
    E (degreeAugmentation q 0)
    (ConcreteCechDegree.baseFunctor q 0)
    (ConcreteCechDegree.toLiteralFunctor q 0)
    (ConcreteCechDegree.toLiteral_comp_literalAugmentation q 0)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical upstairs comparison intertwines the transported
literal overlap with the identity overlap of concrete restriction. -/
theorem canonicalLiteralToConcrete_overlap_compatibility
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (sigma : CartesianSectionGroupoid E)
    (x : ConcreteDegreeOne q) :
    ((((eqToIso
      (canonicalLiteralToConcrete_upstairs_eq cover E)).app
        sigma).hom.app ((concretePairLeft q).obj x)).hom) =
      (literalToConcreteOverlap cover E
          ((canonicalLiteralRestriction cover E).obj sigma) x).hom ≫
        ((((eqToIso
          (canonicalLiteralToConcrete_upstairs_eq cover E)).app
            sigma).hom.app ((concretePairRight q).obj x)).hom) := by
  simp [
    literalToConcreteOverlap,
    literalToConcreteOverlapSection,
    canonicalLiteralRestriction,
    CanonicalCechRestrictionData.restrictionFunctor,
    CanonicalCechRestrictionData.descentObject,
    canonicalCechRestrictionData,
    canonicalGlobalPairComparison,
    canonicalCechSectionRestrictionData,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    cartesianSection_eqToHom_app_hom,
    eqToHom_map, eqToHom_trans
  ]

/-- The component of the canonical comparison triangle. -/
def canonicalLiteralToConcreteComparisonHom
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (sigma : CartesianSectionGroupoid E) :
    (canonicalLiteralRestriction cover E ⋙
        literalToConcreteDescentFunctor cover E).obj sigma ⟶
      (concreteCechRestrictionFunctor (q := q) (E := E)).obj sigma where
  upstairs :=
    (eqToIso
      (canonicalLiteralToConcrete_upstairs_eq cover E)).app sigma
  overlap_compatibility := by
    intro x
    change
      ((((eqToIso
        (canonicalLiteralToConcrete_upstairs_eq cover E)).app
          sigma).hom.app ((concretePairLeft q).obj x)).hom) ≫ 𝟙 _ =
        (literalToConcreteOverlap cover E
            ((canonicalLiteralRestriction cover E).obj sigma) x).hom ≫
          ((((eqToIso
            (canonicalLiteralToConcrete_upstairs_eq cover E)).app
              sigma).hom.app ((concretePairRight q).obj x)).hom)
    rw [Category.comp_id]
    exact canonicalLiteralToConcrete_overlap_compatibility cover E sigma x

/-- Canonical literal restriction followed by transfer agrees, naturally,
with the established concrete restriction functor. -/
def canonicalLiteralToConcreteComparison
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    canonicalLiteralRestriction cover E ⋙
        literalToConcreteDescentFunctor cover E ≅
      concreteCechRestrictionFunctor (q := q) (E := E) :=
  NatIso.ofComponents
    (fun sigma =>
      asIso (canonicalLiteralToConcreteComparisonHom cover E sigma))
    (by
      intro sigma tau eta
      apply ConcreteCechDescentGroupoid.Hom.ext
      change
        ((canonicalCechSectionRestrictionData
            cover E).globalRestriction.functor ⋙
          literalToConcreteDegreeRestriction q E 0).map eta ≫
            (eqToIso
              (canonicalLiteralToConcrete_upstairs_eq cover E)).hom.app tau =
          (eqToIso
              (canonicalLiteralToConcrete_upstairs_eq cover E)).hom.app sigma ≫
            (cartesianSectionRestriction E
              (ConcreteCechDegree.baseFunctor q 0)).map eta
      exact
        (eqToIso
          (canonicalLiteralToConcrete_upstairs_eq cover E)).hom.naturality eta)

end VerificationKernel.Mechanics.Descent

end
