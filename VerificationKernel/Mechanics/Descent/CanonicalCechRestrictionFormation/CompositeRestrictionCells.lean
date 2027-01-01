import VerificationKernel.Mechanics.Descent.CanonicalCechRestrictionFormation.AmbientAndStrictRestriction

/-!
# Canonical Čech restriction formation: provenance cells for strict squares

Evaluation and transport isomorphisms (`compositeRestrictionEvaluationIso`,
`compositeRestrictionTransportIso`), cartesian comparison value, and canonical
face restriction along strictly commuting triangles.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category
open scoped Simplicial

namespace VerificationKernel.Mechanics.Descent

universe uB vB uD vD uF vF u

/-! ## Provenance cells for strict augmentation squares -/

/-- Evaluation of composite restriction differs from literal evaluation
after the base-map object only by the inverse authored unitor.
-/
def compositeRestrictionEvaluationIso
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (baseMap : D ⥤ C)
    (d : D) :
    cartesianSectionRestrictionComposite
          E sourceAugmentation baseMap ⋙
        CartesianSectionGroupoid.evaluation
          (E := E.pullback
            (baseMap ⋙ sourceAugmentation)) d ≅
      CartesianSectionGroupoid.evaluation
          (E := E.pullback sourceAugmentation)
          (baseMap.obj d) ⋙
        E.transport
          (𝟙 ((baseMap ⋙ sourceAugmentation).obj d)) :=
  NatIso.ofComponents
    (fun sigma =>
      (E.unitor
        ((baseMap ⋙ sourceAugmentation).obj d)).symm.app
          (sigma.obj (baseMap.obj d)))
    (by
      intro sigma tau eta
      exact
        (E.unitor
          ((baseMap ⋙ sourceAugmentation).obj d)).inv.naturality
            (eta.app (baseMap.obj d)).hom)

/-- The transport square for a strictly commuting augmentation.

The left identity transport is removed by the target unitor and the right
identity transport is inserted by the inverse source unitor.
-/
def compositeRestrictionTransportIso
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (baseMap : D ⥤ C)
    {source target : D}
    (f : source ⟶ target) :
    E.transport
        (𝟙 ((baseMap ⋙ sourceAugmentation).obj target)) ⋙
        (E.pullback
          (baseMap ⋙ sourceAugmentation)).transport f ≅
      (E.pullback sourceAugmentation).transport (baseMap.map f) ⋙
        E.transport
          (𝟙 ((baseMap ⋙ sourceAugmentation).obj source)) := by
  exact
    Functor.isoWhiskerRight
        (E.unitor
          ((baseMap ⋙ sourceAugmentation).obj target))
        ((E.pullback sourceAugmentation).transport
          (baseMap.map f)) ≪≫
      Functor.isoWhiskerLeft
        ((E.pullback sourceAugmentation).transport
          (baseMap.map f))
        (E.unitor
          ((baseMap ⋙ sourceAugmentation).obj source)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The cartesian comparison of composite restriction is exactly the
provenance composite through the evaluation unitors and the strict
augmentation transport square.
-/
theorem compositeRestrictionComparisonValue
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (baseMap : D ⥤ C)
    (sigma :
      CartesianSectionGroupoid
        (E.pullback sourceAugmentation))
    {source target : D}
    (f : source ⟶ target) :
    (((cartesianSectionRestrictionComposite
      E sourceAugmentation baseMap).obj sigma).comparison f).hom =
      ((E.pullback
        (baseMap ⋙ sourceAugmentation)).transport f).map
          ((compositeRestrictionEvaluationIso
            E sourceAugmentation baseMap target).hom.app sigma) ≫
        (compositeRestrictionTransportIso
          E sourceAugmentation baseMap f).hom.app
            (sigma.obj (baseMap.obj target)) ≫
          (E.transport
            (𝟙 ((baseMap ⋙ sourceAugmentation).obj source))).map
              ((sigma.comparison (baseMap.map f)).hom) ≫
            (compositeRestrictionEvaluationIso
              E sourceAugmentation baseMap source).inv.app sigma := by
  dsimp only [cartesianSectionRestrictionComposite, compositeRestrictionEvaluationIso]
  simp [compositeRestrictionTransportIso, Functor.isoWhiskerRight, Functor.isoWhiskerLeft]
  exact
    ((((E.pullback sourceAugmentation).transport
      (baseMap.map f)).mapIso
        ((E.unitor
          ((baseMap ⋙ sourceAugmentation).obj target)).app
            (sigma.obj (baseMap.obj target)))).inv_hom_id_assoc
              ((sigma.comparison (baseMap.map f)).hom)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The canonical provenance-locked face restriction for a strictly
commuting augmentation square.

The augmentation isomorphism is reflexive.  Its apparently redundant
identity transports are retained and discharged by the authored unitors;
this is exactly what prevents an implicit strictification.
-/
def canonicalSectionRestrictionOverComposite
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (baseMap : D ⥤ C) :
    CartesianSectionRestrictionOver E
      sourceAugmentation
      (baseMap ⋙ sourceAugmentation)
      baseMap where
  augmentationIso := Iso.refl _
  functor :=
    cartesianSectionRestrictionComposite
      E sourceAugmentation baseMap
  evaluationIso := by
    intro d
    simpa using
      compositeRestrictionEvaluationIso
        E sourceAugmentation baseMap d
  transportIso := by
    intro source target f
    simpa using
      compositeRestrictionTransportIso
        E sourceAugmentation baseMap f
  comparison_value := by
    intro sigma source target f
    exact
      compositeRestrictionComparisonValue
        E sourceAugmentation baseMap sigma f

/--
Canonical restriction along a map whose augmentation triangle commutes
strictly.

The equality is used only to identify the target augmentation with the
composite augmentation.  All comparison cells are still supplied by
`canonicalSectionRestrictionOverComposite`; in particular, this constructor
does not replace the pullback pseudofunctor's authored unitors or compositors
by reflexive cells.
-/
def canonicalSectionRestrictionOverOfEq
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (targetAugmentation : D ⥤ B)
    (baseMap : D ⥤ C)
    (augmentation_eq :
      baseMap ⋙ sourceAugmentation = targetAugmentation) :
    CartesianSectionRestrictionOver
      E sourceAugmentation targetAugmentation baseMap := by
  subst targetAugmentation
  exact
    canonicalSectionRestrictionOverComposite
      E sourceAugmentation baseMap

end VerificationKernel.Mechanics.Descent
