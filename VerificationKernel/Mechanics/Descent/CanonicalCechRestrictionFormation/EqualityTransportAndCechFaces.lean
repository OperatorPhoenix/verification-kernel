import VerificationKernel.Mechanics.Descent.CanonicalCechRestrictionFormation.CompositeRestrictionCells

/-!
# Canonical Čech restriction formation: equality transport and literal Čech faces

Composition, extensional congruence, and identity laws for equality-transported
canonical restrictions, together with the literal augmented-Čech face
commutativity equalities in degrees `0`, `1`, and `2`.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category
open scoped Simplicial

namespace VerificationKernel.Mechanics.Descent

universe uB vB uD vD uF vF u

/-! ## Equality transport for successive canonical restrictions -/

/-- The augmentation equality for a composite of two strictly commuting
triangles. -/
theorem canonicalCompositeAugmentationEq
    {B : Type uB} [Category.{vB} B]
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    {F : Type*} [Category F]
    (sourceAugmentation : C ⥤ B)
    (middleAugmentation : D ⥤ B)
    (targetAugmentation : F ⥤ B)
    (first : D ⥤ C)
    (second : F ⥤ D)
    (first_eq :
      first ⋙ sourceAugmentation = middleAugmentation)
    (second_eq :
      second ⋙ middleAugmentation = targetAugmentation) :
    (second ⋙ first) ⋙ sourceAugmentation =
      targetAugmentation :=
  calc
    (second ⋙ first) ⋙ sourceAugmentation =
        second ⋙ (first ⋙ sourceAugmentation) := rfl
    _ = second ⋙ middleAugmentation :=
      congrArg (fun augmentation => second ⋙ augmentation) first_eq
    _ = targetAugmentation := second_eq

/-- The functor underlying canonical restriction along one strictly
commuting augmentation triangle. -/
abbrev canonicalRestrictionFunctorOfEq
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (targetAugmentation : D ⥤ B)
    (baseMap : D ⥤ C)
    (augmentation_eq :
      baseMap ⋙ sourceAugmentation = targetAugmentation) :=
  (canonicalSectionRestrictionOverOfEq
    E sourceAugmentation targetAugmentation
      baseMap augmentation_eq).functor

set_option backward.isDefEq.respectTransparency false in
/--
The equality transports attached to two successive canonical restrictions
compose to the equality transport attached to the composite augmentation
triangle.

After eliminating the two endpoint equalities, proof irrelevance identifies
the residual equality witnesses and the claim reduces to strict
compositionality of direct-composite restriction.
-/
theorem canonicalRestrictionFunctorOfEq_comp
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    {F : Type*} [Category F]
    (sourceAugmentation : C ⥤ B)
    (middleAugmentation : D ⥤ B)
    (targetAugmentation : F ⥤ B)
    (first : D ⥤ C)
    (second : F ⥤ D)
    (first_eq :
      first ⋙ sourceAugmentation = middleAugmentation)
    (second_eq :
      second ⋙ middleAugmentation = targetAugmentation) :
    canonicalRestrictionFunctorOfEq
        E sourceAugmentation middleAugmentation first first_eq ⋙
      canonicalRestrictionFunctorOfEq
        E middleAugmentation targetAugmentation second second_eq =
    canonicalRestrictionFunctorOfEq
      E sourceAugmentation targetAugmentation (second ⋙ first)
        (canonicalCompositeAugmentationEq
          sourceAugmentation middleAugmentation targetAugmentation
          first second first_eq second_eq) := by
  subst middleAugmentation
  subst targetAugmentation
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Canonical restriction depends on a base map extensionally; its
augmentation-equality proof is irrelevant. -/
theorem canonicalRestrictionFunctorOfEq_congr
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (targetAugmentation : D ⥤ B)
    (first second : D ⥤ C)
    (first_eq :
      first ⋙ sourceAugmentation = targetAugmentation)
    (second_eq :
      second ⋙ sourceAugmentation = targetAugmentation)
    (baseMap_eq : first = second) :
    canonicalRestrictionFunctorOfEq
        E sourceAugmentation targetAugmentation first first_eq =
      canonicalRestrictionFunctorOfEq
        E sourceAugmentation targetAugmentation second second_eq := by
  subst second
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Canonical restriction along an identity triangle is the identity
section functor. -/
theorem canonicalRestrictionFunctorOfEq_id
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    (augmentation : C ⥤ B)
    (augmentation_eq :
      (𝟭 C) ⋙ augmentation = augmentation) :
    canonicalRestrictionFunctorOfEq
        E augmentation augmentation (𝟭 C) augmentation_eq =
      𝟭 (CartesianSectionGroupoid (E.pullback augmentation)) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Two canonical two-step restriction routes agree whenever their
composite base maps agree. -/
theorem canonicalRestrictionFunctorOfEq_twoStep_congr
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    {F : Type*} [Category F]
    (sourceAugmentation : C ⥤ B)
    (middleAugmentation : D ⥤ B)
    (targetAugmentation : F ⥤ B)
    (firstLeft firstRight : D ⥤ C)
    (secondLeft secondRight : F ⥤ D)
    (firstLeft_eq :
      firstLeft ⋙ sourceAugmentation = middleAugmentation)
    (firstRight_eq :
      firstRight ⋙ sourceAugmentation = middleAugmentation)
    (secondLeft_eq :
      secondLeft ⋙ middleAugmentation = targetAugmentation)
    (secondRight_eq :
      secondRight ⋙ middleAugmentation = targetAugmentation)
    (route_eq :
      secondLeft ⋙ firstLeft = secondRight ⋙ firstRight) :
    canonicalRestrictionFunctorOfEq
          E sourceAugmentation middleAugmentation
          firstLeft firstLeft_eq ⋙
        canonicalRestrictionFunctorOfEq
          E middleAugmentation targetAugmentation
          secondLeft secondLeft_eq =
      canonicalRestrictionFunctorOfEq
          E sourceAugmentation middleAugmentation
          firstRight firstRight_eq ⋙
        canonicalRestrictionFunctorOfEq
          E middleAugmentation targetAugmentation
          secondRight secondRight_eq := by
  rw [canonicalRestrictionFunctorOfEq_comp, canonicalRestrictionFunctorOfEq_comp]
  exact canonicalRestrictionFunctorOfEq_congr E sourceAugmentation targetAugmentation _ _ _ _ route_eq

set_option backward.isDefEq.respectTransparency false in
/-- A canonical two-step restriction route whose composite base map is
the identity is the identity section functor. -/
theorem canonicalRestrictionFunctorOfEq_twoStep_id
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (middleAugmentation : D ⥤ B)
    (first : D ⥤ C)
    (second : C ⥤ D)
    (first_eq :
      first ⋙ sourceAugmentation = middleAugmentation)
    (second_eq :
      second ⋙ middleAugmentation = sourceAugmentation)
    (route_eq : second ⋙ first = 𝟭 C) :
    canonicalRestrictionFunctorOfEq
          E sourceAugmentation middleAugmentation first first_eq ⋙
        canonicalRestrictionFunctorOfEq
          E middleAugmentation sourceAugmentation second second_eq =
      𝟭 (CartesianSectionGroupoid
        (E.pullback sourceAugmentation)) := by
  rw [canonicalRestrictionFunctorOfEq_comp,
    canonicalRestrictionFunctorOfEq_congr E sourceAugmentation sourceAugmentation
      (second ⋙ first) (𝟭 C) _ rfl route_eq,
    canonicalRestrictionFunctorOfEq_id]

/-! ## Literal augmented-Čech equalities -/

/-- The left pair face commutes with the literal augmentation. -/
theorem pairLeft_comp_degreeAugmentation
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) :
    (pairLeft q).toFunctor ⋙ degreeAugmentation q 0 =
      degreeAugmentation q 1 := by
  have h :
      (cechNerve q).δ (1 : Fin 2) ≫
          (augmentedCechNerve q).hom.app (Opposite.op ⦋0⦌) =
        (augmentedCechNerve q).hom.app (Opposite.op ⦋1⦌) := by
    have hnat :=
      (augmentedCechNerve q).hom.naturality
        (SimplexCategory.δ (1 : Fin 2)).op
    change
      (cechNerve q).δ (1 : Fin 2) ≫
          (augmentedCechNerve q).hom.app (Opposite.op ⦋0⦌) =
        (augmentedCechNerve q).hom.app (Opposite.op ⦋1⦌) ≫ 𝟙 _ at hnat
    simpa only [Category.comp_id] using hnat
  change
    ((cechNerve q).δ (1 : Fin 2)).toFunctor ⋙
        ((augmentedCechNerve q).hom.app
          (Opposite.op ⦋0⦌)).toFunctor =
      ((augmentedCechNerve q).hom.app
        (Opposite.op ⦋1⦌)).toFunctor
  rw [← Cat.Hom.comp_toFunctor]
  exact congrArg Cat.Hom.toFunctor h

/-- The right pair face commutes with the literal augmentation. -/
theorem pairRight_comp_degreeAugmentation
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) :
    (pairRight q).toFunctor ⋙ degreeAugmentation q 0 =
      degreeAugmentation q 1 := by
  have h :
      (cechNerve q).δ (0 : Fin 2) ≫
          (augmentedCechNerve q).hom.app (Opposite.op ⦋0⦌) =
        (augmentedCechNerve q).hom.app (Opposite.op ⦋1⦌) := by
    have hnat :=
      (augmentedCechNerve q).hom.naturality
        (SimplexCategory.δ (0 : Fin 2)).op
    change
      (cechNerve q).δ (0 : Fin 2) ≫
          (augmentedCechNerve q).hom.app (Opposite.op ⦋0⦌) =
        (augmentedCechNerve q).hom.app (Opposite.op ⦋1⦌) ≫ 𝟙 _ at hnat
    simpa only [Category.comp_id] using hnat
  change
    ((cechNerve q).δ (0 : Fin 2)).toFunctor ⋙
        ((augmentedCechNerve q).hom.app
          (Opposite.op ⦋0⦌)).toFunctor =
      ((augmentedCechNerve q).hom.app
        (Opposite.op ⦋1⦌)).toFunctor
  rw [← Cat.Hom.comp_toFunctor]
  exact congrArg Cat.Hom.toFunctor h

/-- The diagonal degeneracy commutes with the literal augmentation. -/
theorem diagonal_comp_degreeAugmentation
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) :
    (diagonal q).toFunctor ⋙ degreeAugmentation q 1 =
      degreeAugmentation q 0 := by
  have h :
      (cechNerve q).σ (0 : Fin 1) ≫
          (augmentedCechNerve q).hom.app (Opposite.op ⦋1⦌) =
        (augmentedCechNerve q).hom.app (Opposite.op ⦋0⦌) := by
    have hnat :=
      (augmentedCechNerve q).hom.naturality
        (SimplexCategory.σ (0 : Fin 1)).op
    change
      (cechNerve q).σ (0 : Fin 1) ≫
          (augmentedCechNerve q).hom.app (Opposite.op ⦋1⦌) =
        (augmentedCechNerve q).hom.app (Opposite.op ⦋0⦌) ≫ 𝟙 _ at hnat
    simpa only [Category.comp_id] using hnat
  change
    ((cechNerve q).σ (0 : Fin 1)).toFunctor ⋙
        ((augmentedCechNerve q).hom.app
          (Opposite.op ⦋1⦌)).toFunctor =
      ((augmentedCechNerve q).hom.app
        (Opposite.op ⦋0⦌)).toFunctor
  rw [← Cat.Hom.comp_toFunctor]
  exact congrArg Cat.Hom.toFunctor h

/-- The `(1,2)` triple face commutes with the literal augmentation. -/
theorem tripleFace12_comp_degreeAugmentation
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) :
    (tripleFace12 q).toFunctor ⋙ degreeAugmentation q 1 =
      degreeAugmentation q 2 := by
  have h :
      (cechNerve q).δ (0 : Fin 3) ≫
          (augmentedCechNerve q).hom.app (Opposite.op ⦋1⦌) =
        (augmentedCechNerve q).hom.app (Opposite.op ⦋2⦌) := by
    have hnat :=
      (augmentedCechNerve q).hom.naturality
        (SimplexCategory.δ (0 : Fin 3)).op
    change
      (cechNerve q).δ (0 : Fin 3) ≫
          (augmentedCechNerve q).hom.app (Opposite.op ⦋1⦌) =
        (augmentedCechNerve q).hom.app (Opposite.op ⦋2⦌) ≫ 𝟙 _ at hnat
    simpa only [Category.comp_id] using hnat
  change
    ((cechNerve q).δ (0 : Fin 3)).toFunctor ⋙
        ((augmentedCechNerve q).hom.app
          (Opposite.op ⦋1⦌)).toFunctor =
      ((augmentedCechNerve q).hom.app
        (Opposite.op ⦋2⦌)).toFunctor
  rw [← Cat.Hom.comp_toFunctor]
  exact congrArg Cat.Hom.toFunctor h

/-- The `(0,2)` triple face commutes with the literal augmentation. -/
theorem tripleFace02_comp_degreeAugmentation
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) :
    (tripleFace02 q).toFunctor ⋙ degreeAugmentation q 1 =
      degreeAugmentation q 2 := by
  have h :
      (cechNerve q).δ (1 : Fin 3) ≫
          (augmentedCechNerve q).hom.app (Opposite.op ⦋1⦌) =
        (augmentedCechNerve q).hom.app (Opposite.op ⦋2⦌) := by
    have hnat :=
      (augmentedCechNerve q).hom.naturality
        (SimplexCategory.δ (1 : Fin 3)).op
    change
      (cechNerve q).δ (1 : Fin 3) ≫
          (augmentedCechNerve q).hom.app (Opposite.op ⦋1⦌) =
        (augmentedCechNerve q).hom.app (Opposite.op ⦋2⦌) ≫ 𝟙 _ at hnat
    simpa only [Category.comp_id] using hnat
  change
    ((cechNerve q).δ (1 : Fin 3)).toFunctor ⋙
        ((augmentedCechNerve q).hom.app
          (Opposite.op ⦋1⦌)).toFunctor =
      ((augmentedCechNerve q).hom.app
        (Opposite.op ⦋2⦌)).toFunctor
  rw [← Cat.Hom.comp_toFunctor]
  exact congrArg Cat.Hom.toFunctor h

/-- The `(0,1)` triple face commutes with the literal augmentation. -/
theorem tripleFace01_comp_degreeAugmentation
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) :
    (tripleFace01 q).toFunctor ⋙ degreeAugmentation q 1 =
      degreeAugmentation q 2 := by
  have h :
      (cechNerve q).δ (2 : Fin 3) ≫
          (augmentedCechNerve q).hom.app (Opposite.op ⦋1⦌) =
        (augmentedCechNerve q).hom.app (Opposite.op ⦋2⦌) := by
    have hnat :=
      (augmentedCechNerve q).hom.naturality
        (SimplexCategory.δ (2 : Fin 3)).op
    change
      (cechNerve q).δ (2 : Fin 3) ≫
          (augmentedCechNerve q).hom.app (Opposite.op ⦋1⦌) =
        (augmentedCechNerve q).hom.app (Opposite.op ⦋2⦌) ≫ 𝟙 _ at hnat
    simpa only [Category.comp_id] using hnat
  change
    ((cechNerve q).δ (2 : Fin 3)).toFunctor ⋙
        ((augmentedCechNerve q).hom.app
          (Opposite.op ⦋1⦌)).toFunctor =
      ((augmentedCechNerve q).hom.app
        (Opposite.op ⦋2⦌)).toFunctor
  rw [← Cat.Hom.comp_toFunctor]
  exact congrArg Cat.Hom.toFunctor h

end VerificationKernel.Mechanics.Descent
