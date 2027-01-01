import VerificationKernel.Mechanics.Descent.CanonicalCechRestrictionFormation
import VerificationKernel.Mechanics.Descent.FiniteCechEffectiveDescent

/-!
# Canonical literal Čech restriction

This upper formation file proves that the forced global overlap carried by
the canonical literal low-degree restriction datum satisfies the diagonal
and triple Čech laws.  It then exposes the resulting canonical restriction
functor from global cartesian sections to literal Čech descent data.

No arbitrary restriction datum or arbitrary global comparison is accepted.
There is no gluing inverse, effectivity theorem, site, or hyperdescent claim
in this file.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF uA vA

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}

/-! ## Equality-isomorphism projections -/

/-- Evaluation of the inverse of a functor equality is the pointwise
inverse equality in a cartesian-section groupoid. -/
theorem eqToIso_symm_app_hom_app
    {A : Type uA} [Category.{vA} A]
    {C : Type u} [Category.{u} C]
    (T : NormalizedGroupoidTransport.{u, u, uF, vF} C)
    {F G : A ⥤ CartesianSectionGroupoid T}
    (h : F = G)
    (a : A)
    (c : C) :
    ((eqToIso h).symm.app a).hom.app c =
      (((eqToIso h).app a).hom.app c).symm := by
  subst G
  rfl

/-! ## Ambient restriction through a canonical face -/

set_option backward.isDefEq.respectTransparency false in
/--
Global restriction to a source augmentation followed by canonical
restriction along a strictly commuting face is global restriction to the
target augmentation.

The proof eliminates only the authored augmentation equality; after that,
both sides are literally restriction along the composite base functor.
-/
theorem cartesianSectionRestriction_comp_canonicalRestrictionFunctorOfEq
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    {C D : Type u}
    [Category.{u} C] [Category.{u} D]
    (sourceAugmentation : C ⥤ B)
    (targetAugmentation : D ⥤ B)
    (baseMap : D ⥤ C)
    (augmentation_eq :
      baseMap ⋙ sourceAugmentation = targetAugmentation) :
    cartesianSectionRestriction E sourceAugmentation ⋙
        canonicalRestrictionFunctorOfEq
          E sourceAugmentation targetAugmentation
          baseMap augmentation_eq =
      cartesianSectionRestriction E targetAugmentation := by
  subst targetAugmentation
  rfl

set_option backward.isDefEq.respectTransparency false in
/--
The component of the ambient functor equality is exactly the three-cell
comparison retained by canonical face restriction.

This is the load-bearing provenance calculation: after eliminating the
augmentation equality, the inverse evaluation unitor cancels the
cartesian-section comparison over the identity via the section identity
law.
-/
theorem canonicalFaceRestrictedGlobalToAmbient_hom
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    {C D : Type u}
    [Category.{u} C] [Category.{u} D]
    (sourceAugmentation : C ⥤ B)
    (targetAugmentation : D ⥤ B)
    (baseMap : D ⥤ C)
    (augmentation_eq :
      baseMap ⋙ sourceAugmentation = targetAugmentation)
    (sigma : CartesianSectionGroupoid E)
    (d : D) :
    (((canonicalSectionRestrictionOverOfEq
            E sourceAugmentation targetAugmentation
            baseMap augmentation_eq).evaluationIso d).app
          ((canonicalAmbientSectionRestriction
            E sourceAugmentation).functor.obj sigma) ≪≫
        (E.transport
          ((canonicalSectionRestrictionOverOfEq
            E sourceAugmentation targetAugmentation
            baseMap augmentation_eq).augmentationIso.inv.app d)).mapIso
          (((canonicalAmbientSectionRestriction
            E sourceAugmentation).evaluationIso
              (baseMap.obj d)).app sigma) ≪≫
        sigma.comparison
          ((canonicalSectionRestrictionOverOfEq
            E sourceAugmentation targetAugmentation
            baseMap augmentation_eq).augmentationIso.inv.app d)).hom =
      (((eqToIso
        (cartesianSectionRestriction_comp_canonicalRestrictionFunctorOfEq
          E sourceAugmentation targetAugmentation
          baseMap augmentation_eq)).app sigma).hom.app d).hom := by
  subst targetAugmentation
  simp [
    canonicalSectionRestrictionOverOfEq,
    canonicalSectionRestrictionOverComposite,
    compositeRestrictionEvaluationIso,
    canonicalAmbientSectionRestriction
  ]
  change
    (E.unitor ((baseMap ⋙ sourceAugmentation).obj d)).inv.app
          (sigma.obj ((baseMap ⋙ sourceAugmentation).obj d)) ≫
        (E.transport (𝟙 _)).map (𝟙 _) ≫
          (sigma.comparison (𝟙 _)).hom =
      𝟙 _
  rw [sigma.identity]
  simp

/-- Isomorphism form of
`canonicalFaceRestrictedGlobalToAmbient_hom`. -/
theorem canonicalFaceRestrictedGlobalToAmbient_iso
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    {C D : Type u}
    [Category.{u} C] [Category.{u} D]
    (sourceAugmentation : C ⥤ B)
    (targetAugmentation : D ⥤ B)
    (baseMap : D ⥤ C)
    (augmentation_eq :
      baseMap ⋙ sourceAugmentation = targetAugmentation)
    (sigma : CartesianSectionGroupoid E)
    (d : D) :
    ((canonicalSectionRestrictionOverOfEq
            E sourceAugmentation targetAugmentation
            baseMap augmentation_eq).evaluationIso d).app
          ((canonicalAmbientSectionRestriction
            E sourceAugmentation).functor.obj sigma) ≪≫
        (E.transport
          ((canonicalSectionRestrictionOverOfEq
            E sourceAugmentation targetAugmentation
            baseMap augmentation_eq).augmentationIso.inv.app d)).mapIso
          (((canonicalAmbientSectionRestriction
            E sourceAugmentation).evaluationIso
              (baseMap.obj d)).app sigma) ≪≫
        sigma.comparison
          ((canonicalSectionRestrictionOverOfEq
            E sourceAugmentation targetAugmentation
            baseMap augmentation_eq).augmentationIso.inv.app d) =
      ((eqToIso
        (cartesianSectionRestriction_comp_canonicalRestrictionFunctorOfEq
          E sourceAugmentation targetAugmentation
          baseMap augmentation_eq)).app sigma).hom.app d :=
  Iso.ext
    (canonicalFaceRestrictedGlobalToAmbient_hom
      E sourceAugmentation targetAugmentation
      baseMap augmentation_eq sigma d)

/-! ## The forced global pair comparison -/

/-- The left face of canonical global restriction is ambient restriction
to literal degree one. -/
theorem canonicalGlobalPairLeft_functor_eq
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    (canonicalCechSectionRestrictionData cover E).globalRestriction.functor ⋙
        (canonicalCechSectionRestrictionData cover E).pairLeftRestriction.functor =
      cartesianSectionRestriction E (degreeAugmentation q 1) :=
  cartesianSectionRestriction_comp_canonicalRestrictionFunctorOfEq
    E
    (degreeAugmentation q 0)
    (degreeAugmentation q 1)
    (pairLeft q).toFunctor
    (pairLeft_comp_degreeAugmentation q)

/-- The right face of canonical global restriction is ambient restriction
to literal degree one. -/
theorem canonicalGlobalPairRight_functor_eq
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    (canonicalCechSectionRestrictionData cover E).globalRestriction.functor ⋙
        (canonicalCechSectionRestrictionData cover E).pairRightRestriction.functor =
      cartesianSectionRestriction E (degreeAugmentation q 1) :=
  cartesianSectionRestriction_comp_canonicalRestrictionFunctorOfEq
    E
    (degreeAugmentation q 0)
    (degreeAugmentation q 1)
    (pairRight q).toFunctor
    (pairRight_comp_degreeAugmentation q)

/-- The two canonical global pair routes are the same functor. -/
theorem canonicalGlobalPairRoutes_functor_eq
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    (canonicalCechSectionRestrictionData cover E).globalRestriction.functor ⋙
        (canonicalCechSectionRestrictionData cover E).pairLeftRestriction.functor =
      (canonicalCechSectionRestrictionData cover E).globalRestriction.functor ⋙
        (canonicalCechSectionRestrictionData cover E).pairRightRestriction.functor :=
  (canonicalGlobalPairLeft_functor_eq cover E).trans
    (canonicalGlobalPairRight_functor_eq cover E).symm

/-- The forced global pair comparison between the two literal endpoint
routes. -/
def canonicalGlobalPairComparison
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    (canonicalCechSectionRestrictionData cover E).globalRestriction.functor ⋙
        (canonicalCechSectionRestrictionData cover E).pairLeftRestriction.functor ≅
      (canonicalCechSectionRestrictionData cover E).globalRestriction.functor ⋙
        (canonicalCechSectionRestrictionData cover E).pairRightRestriction.functor :=
  eqToIso (canonicalGlobalPairLeft_functor_eq cover E) ≪≫
    (eqToIso (canonicalGlobalPairRight_functor_eq cover E)).symm

/-- The left ambient comparison is the component of the left global-route
functor equality. -/
theorem canonicalGlobalPairLeft_ambient_component
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (sigma : CartesianSectionGroupoid E)
    (x : degreeOne q) :
    faceRestrictedGlobalToAmbient
        (canonicalCechSectionRestrictionData cover E)
        (pairLeft q).toFunctor
        (canonicalCechSectionRestrictionData cover E).pairLeftRestriction
        sigma x =
      ((eqToIso
        (canonicalGlobalPairLeft_functor_eq cover E)).app sigma).hom.app x := by
  apply Iso.ext
  convert
    canonicalFaceRestrictedGlobalToAmbient_hom
      E
      (degreeAugmentation q 0)
      (degreeAugmentation q 1)
      (pairLeft q).toFunctor
      (pairLeft_comp_degreeAugmentation q)
      sigma x
    using 1
  all_goals
    simp only [
      canonicalCechSectionRestrictionData,
      canonicalPairLeftRestriction,
      faceRestrictedGlobalToAmbient,
      Functor.comp_obj,
      CartesianSectionGroupoid.evaluation
    ]
  all_goals rfl

/-- The right ambient comparison is the component of the right global-route
functor equality. -/
theorem canonicalGlobalPairRight_ambient_component
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (sigma : CartesianSectionGroupoid E)
    (x : degreeOne q) :
    faceRestrictedGlobalToAmbient
        (canonicalCechSectionRestrictionData cover E)
        (pairRight q).toFunctor
        (canonicalCechSectionRestrictionData cover E).pairRightRestriction
        sigma x =
      ((eqToIso
        (canonicalGlobalPairRight_functor_eq cover E)).app sigma).hom.app x := by
  apply Iso.ext
  convert
    canonicalFaceRestrictedGlobalToAmbient_hom
      E
      (degreeAugmentation q 0)
      (degreeAugmentation q 1)
      (pairRight q).toFunctor
      (pairRight_comp_degreeAugmentation q)
      sigma x
    using 1
  all_goals
    simp only [
      canonicalCechSectionRestrictionData,
      canonicalPairRightRestriction,
      faceRestrictedGlobalToAmbient,
      Functor.comp_obj,
      CartesianSectionGroupoid.evaluation
    ]
  all_goals rfl

/-- The forced pair comparison has exactly the ambient comparison component
required by `CanonicalCechRestrictionData`. -/
theorem canonicalGlobalPairComparison_component
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (sigma : CartesianSectionGroupoid E)
    (x : degreeOne q) :
    ((canonicalGlobalPairComparison cover E).app sigma).hom.app x =
      canonicalGlobalOverlapComponent
        (canonicalCechSectionRestrictionData cover E) sigma x := by
  have left_component :=
    canonicalGlobalPairLeft_ambient_component cover E sigma x
  have right_component :=
    canonicalGlobalPairRight_ambient_component cover E sigma x
  dsimp [
    canonicalGlobalPairComparison,
    canonicalGlobalOverlapComponent
  ]
  rw [
    left_component,
    right_component
  ]
  simp only [Iso.trans_hom]
  change
    ((eqToIso
          (canonicalGlobalPairLeft_functor_eq cover E)).app sigma).hom.app x ≪≫
        ((eqToIso
          (canonicalGlobalPairRight_functor_eq cover E)).symm.app sigma).hom.app x =
      ((eqToIso
          (canonicalGlobalPairLeft_functor_eq cover E)).app sigma).hom.app x ≪≫
        (((eqToIso
          (canonicalGlobalPairRight_functor_eq cover E)).app sigma).hom.app x).symm
  congr 1
  exact
    eqToIso_symm_app_hom_app
      (DegreeTransport q E 1)
      (canonicalGlobalPairRight_functor_eq cover E)
      sigma x

/-! ## Forced diagonal and triple laws -/

set_option backward.isDefEq.respectTransparency false in
/-- The forced global comparison satisfies the diagonal unit law. -/
theorem canonicalGlobalPairComparison_diagonal_unit
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (sigma : CartesianSectionGroupoid E) :
    (canonicalCechSectionRestrictionData cover E).diagonalPath
        ((canonicalCechSectionRestrictionData cover E).globalRestriction.functor.obj
          sigma)
        ((canonicalGlobalPairComparison cover E).app sigma) =
      𝟙 ((canonicalCechSectionRestrictionData cover E).globalRestriction.functor.obj
        sigma) := by
  unfold CechSectionRestrictionData.diagonalPath
  simp [
    canonicalGlobalPairComparison,
    canonicalCechSectionRestrictionData,
    canonicalPairLeftDiagonalUnitor,
    canonicalPairRightDiagonalUnitor
  ]
  rw [eqToHom_map]
  rw [eqToHom_trans, eqToHom_trans]
  exact eqToHom_refl _ _

set_option backward.isDefEq.respectTransparency false in
/-- The forced global comparison satisfies the triple cocycle law. -/
theorem canonicalGlobalPairComparison_triple_cocycle
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (sigma : CartesianSectionGroupoid E) :
    (canonicalCechSectionRestrictionData cover E).tripleCompositePath
        ((canonicalCechSectionRestrictionData cover E).globalRestriction.functor.obj
          sigma)
        ((canonicalGlobalPairComparison cover E).app sigma) =
      (canonicalCechSectionRestrictionData cover E).tripleDirectPath
        ((canonicalCechSectionRestrictionData cover E).globalRestriction.functor.obj
          sigma)
        ((canonicalGlobalPairComparison cover E).app sigma) := by
  unfold CechSectionRestrictionData.tripleCompositePath
    CechSectionRestrictionData.tripleDirectPath
  simp [
    canonicalGlobalPairComparison,
    canonicalCechSectionRestrictionData,
    canonicalTripleSourceCompositor,
    canonicalTripleMiddleCompositor,
    canonicalTripleTargetCompositor
  ]
  repeat rw [eqToHom_map]
  repeat rw [eqToHom_trans]

/-! ## Canonical literal restriction -/

/--
The canonical global restriction witness for the canonical literal
low-degree Čech datum.

The global comparison is the forced ambient comparison, while its diagonal
and triple laws are consequences of the five forced simplicial route cells.
No inverse or effectivity claim is included.
-/
def canonicalCechRestrictionData
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    CanonicalCechRestrictionData
      (canonicalCechSectionRestrictionData cover E) where
  globalPairComparison := canonicalGlobalPairComparison cover E
  globalPairComparison_component := by
    intro sigma x
    exact canonicalGlobalPairComparison_component cover E sigma x
  diagonal_unit := by
    intro sigma
    exact canonicalGlobalPairComparison_diagonal_unit cover E sigma
  triple_cocycle := by
    intro sigma
    exact canonicalGlobalPairComparison_triple_cocycle cover E sigma

/-- Canonical restriction from global cartesian sections to literal Čech
descent data. -/
def canonicalLiteralRestriction
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    CartesianSectionGroupoid E ⥤
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E) :=
  (canonicalCechRestrictionData cover E).restrictionFunctor

/-- Forgetting the canonical literal descent data recovers the canonical
formation-level global restriction exactly. -/
theorem canonicalLiteralRestriction_comp_upstairs
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    canonicalLiteralRestriction cover E ⋙
        CechDescentGroupoid.upstairsFunctor
          (canonicalCechSectionRestrictionData cover E) =
      (canonicalCechSectionRestrictionData cover E).globalRestriction.functor :=
  CanonicalCechRestrictionData.restrictionFunctor_comp_upstairs
    (canonicalCechRestrictionData cover E)

end VerificationKernel.Mechanics.Descent
