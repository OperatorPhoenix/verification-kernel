import VerificationKernel.Mechanics.Descent.FiniteCechEffectiveDescent.OverlapCocycleTransport

/-!
# Upstairs composite comparisons and restriction faithfulness

Derives composite overlap naturality, triple cocycles, their inverses, the inverse interchange
law (`overlap_inverse_interchange_composite`), the upstairs composite comparison equation
(`upstairs_comparison_composite_candidate`), and injectivity on morphisms for both cartesian
section restriction and concrete Čech restriction.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B]

namespace SelectedFiniteEffectiveCover

variable {q : U ⥤ B} (cover : SelectedFiniteEffectiveCover q)

/-- Overlap naturality on the pair morphism used by gluing composition. -/
theorem overlap_naturality_composite {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (E.transport g).map (descent.overlap (cover.compositeNaturalityTargetPair f g)).hom ≫
        (descent.upstairs.comparison (cover.selectedLiftZeroHom g)).hom =
      (descent.upstairs.comparison (cover.continuedLiftZeroHom f g)).hom ≫
        (descent.overlap (cover.selectedLiftPair f)).hom := by
  have nat := descent.overlap_naturality (cover.compositeNaturalityPairHom f g)
  cases cover.compositeNaturalityPairHom_left f g
  cases cover.compositeNaturalityPairHom_right f g
  exact nat

/-- Triple cocycle on the strict triple used by gluing composition. -/
theorem overlap_cocycle_composite {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (descent.overlap (cover.compositeNaturalityTargetPair f g)).hom ≫
        (descent.overlap (cover.selectedLiftPair g)).hom =
      (descent.overlap (cover.liftPair (f ≫ g) (cover.compositeBaseLiftCandidate f g))).hom :=
  descent.triple_cocycle (cover.compositeCocycleTriple f g)

set_option backward.isDefEq.respectTransparency false in
/-- Inverted overlap-naturality square used by gluing composition. -/
theorem overlap_naturality_composite_inv {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (descent.upstairs.comparison (cover.selectedLiftZeroHom g)).hom ≫
        (descent.overlap (cover.selectedLiftPair f)).inv =
      ((E.transport g).mapIso (descent.overlap (cover.compositeNaturalityTargetPair f g))).inv ≫
        (descent.upstairs.comparison (cover.continuedLiftZeroHom f g)).hom := by
  apply ((descent.overlap (cover.selectedLiftPair f)).comp_inv_eq).2
  rw [Category.assoc]
  symm
  apply (((E.transport g).mapIso (descent.overlap (cover.compositeNaturalityTargetPair f g))).inv_comp_eq).2
  exact (cover.overlap_naturality_composite descent f g).symm

/-- Inverse of the composite cocycle equals the reversed product of inverse overlap legs. -/
theorem overlap_cocycle_composite_inv {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (descent.overlap (cover.selectedLiftPair g)).inv ≫
        (descent.overlap (cover.compositeNaturalityTargetPair f g)).inv =
      (descent.overlap (cover.liftPair (f ≫ g) (cover.compositeBaseLiftCandidate f g))).inv :=
  congrArg Iso.inv
    (Iso.ext (cover.overlap_cocycle_composite descent f g) :
      descent.overlap (cover.compositeNaturalityTargetPair f g) ≪≫
          descent.overlap (cover.selectedLiftPair g) =
        descent.overlap (cover.liftPair (f ≫ g) (cover.compositeBaseLiftCandidate f g)))

set_option backward.isDefEq.respectTransparency false in
/-- Inverse interchange combining naturality and the triple cocycle for glued composition. -/
theorem overlap_inverse_interchange_composite {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (E.transport g).map (descent.overlap (cover.selectedLiftPair g)).inv ≫
        (descent.upstairs.comparison (cover.selectedLiftZeroHom g)).hom ≫
        (descent.overlap (cover.selectedLiftPair f)).inv =
      (E.transport g).map
          (descent.overlap (cover.liftPair (f ≫ g) (cover.compositeBaseLiftCandidate f g))).inv ≫
        (descent.upstairs.comparison (cover.continuedLiftZeroHom f g)).hom := by
  rw [cover.overlap_naturality_composite_inv descent f g]
  simp only [Functor.mapIso_inv]
  rw [← Category.assoc, ← Functor.map_comp, cover.overlap_cocycle_composite_inv descent f g]

set_option backward.isDefEq.respectTransparency false in
/-- Local cartesian comparison of the composite lift candidate expands via `E.compositor f g`. -/
theorem upstairs_comparison_composite_candidate {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (descent.upstairs.comparison
      (cover.liftZeroHom (f ≫ g) (cover.compositeBaseLiftCandidate f g))).hom =
      (E.compositor f g).hom.app
          (descent.upstairs.obj
            (cover.liftTargetZero (f ≫ g) (cover.compositeBaseLiftCandidate f g))) ≫
        (E.transport f).map (descent.upstairs.comparison (cover.continuedLiftZeroHom f g)).hom ≫
          (descent.upstairs.comparison (cover.selectedLiftZeroHom f)).hom := by
  cases cover.selectedLiftZeroHom_comp_continued f g
  change (descent.upstairs.comparison
      (cover.selectedLiftZeroHom f ≫ cover.continuedLiftZeroHom f g)).hom = _
  rw [descent.upstairs.composition, pullback_compositor_eq]
  simp [transportIsoOfEq, ConcreteCechDegree.baseFunctor]
  exact Category.id_comp _

/-- Restriction along the selected cover is faithful on cartesian section modifications. -/
theorem cartesianSectionRestriction_map_injective (cover : SelectedFiniteEffectiveCover q)
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    {source target : CartesianSectionGroupoid E} :
    Function.Injective
      (fun eta : source ⟶ target => (cartesianSectionRestriction E q).map eta) := by
  intro eta theta h
  apply CartesianSectionGroupoid.Hom.ext
  intro b
  obtain ⟨u, rfl⟩ := cover.objectSurjective b
  exact congrArg (fun k => (k.app u).hom) h

/-- Canonical restriction to concrete Čech descent data is faithful on morphisms. -/
theorem concreteCechRestriction_map_injective (cover : SelectedFiniteEffectiveCover q)
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    {source target : CartesianSectionGroupoid E} :
    Function.Injective
      (fun eta : source ⟶ target =>
        (concreteCechRestrictionFunctor (q := q) (E := E)).map eta) := by
  intro eta theta h
  apply CartesianSectionGroupoid.Hom.ext
  intro b
  exact congrArg (fun k => (k.upstairs.hom.app (cover.selectedConcreteZero b)).hom) h

end SelectedFiniteEffectiveCover

end VerificationKernel.Mechanics.Descent
