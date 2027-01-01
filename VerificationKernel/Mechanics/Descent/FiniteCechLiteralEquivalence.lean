import VerificationKernel.Mechanics.Descent.FiniteCechDegreeEquivalence
import VerificationKernel.Mechanics.Descent.FiniteCechEffectiveDescent

/-!
# Low-degree naturality of the literal/concrete Čech equivalence

This upper-layer file checks the generic literal/concrete degree
equivalence against the six named maps formed in the concrete effectivity
layer: two pair faces, the diagonal, and three triple faces.

These are strict presentation equalities only.  There is no descent datum,
effectivity theorem, site, or hyperdescent claim here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Category

universe u

namespace VerificationKernel.Mechanics.Descent

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B]

/-! ## Exact low-degree naturality -/

set_option backward.isDefEq.respectTransparency false in
private theorem toLiteral_square_of_projections
    (q : U ⥤ B)
    {sourceDegree targetDegree : ℕ}
    (concreteMap :
      ConcreteCechDegree q sourceDegree ⥤
        ConcreteCechDegree q targetDegree)
    (literalMap :
      cechDegree q sourceDegree ⟶ cechDegree q targetDegree)
    (coordinateMap :
      Fin (targetDegree + 1) → Fin (sourceDegree + 1))
    (concrete_coordinate :
      ∀ i,
        concreteMap ⋙
            ConcreteCechDegree.coordinateFunctor q targetDegree i =
          ConcreteCechDegree.coordinateFunctor q sourceDegree
            (coordinateMap i))
    (concrete_base :
      concreteMap ⋙
          ConcreteCechDegree.baseFunctor q targetDegree =
        ConcreteCechDegree.baseFunctor q sourceDegree)
    (literal_coordinate :
      ∀ i,
        literalMap ≫
            ConcreteCechDegree.literalCoordinateHom q targetDegree i =
          ConcreteCechDegree.literalCoordinateHom q sourceDegree
            (coordinateMap i))
    (literal_base :
      literalMap ≫
          ConcreteCechDegree.literalAugmentationHom q targetDegree =
        ConcreteCechDegree.literalAugmentationHom q sourceDegree) :
    concreteMap ⋙
        ConcreteCechDegree.toLiteralFunctor q targetDegree =
      ConcreteCechDegree.toLiteralFunctor q sourceDegree ⋙
        literalMap.toFunctor := by
  have h :
      Functor.toCatHom concreteMap ≫
          ConcreteCechDegree.toLiteralHom q targetDegree =
        ConcreteCechDegree.toLiteralHom q sourceDegree ≫
          literalMap := by
    apply WidePullback.hom_ext
    · intro i
      change
        (Functor.toCatHom concreteMap ≫
            ConcreteCechDegree.toLiteralHom q targetDegree) ≫
            ConcreteCechDegree.literalCoordinateHom q targetDegree i =
          (ConcreteCechDegree.toLiteralHom q sourceDegree ≫
            literalMap) ≫
            ConcreteCechDegree.literalCoordinateHom q targetDegree i
      rw [Category.assoc,
        ConcreteCechDegree.toLiteralHom_comp_literalCoordinateHom,
        Category.assoc, literal_coordinate,
        ConcreteCechDegree.toLiteralHom_comp_literalCoordinateHom]
      apply Cat.Hom.ext
      exact concrete_coordinate i
    · change
        (Functor.toCatHom concreteMap ≫
            ConcreteCechDegree.toLiteralHom q targetDegree) ≫
            ConcreteCechDegree.literalAugmentationHom q targetDegree =
          (ConcreteCechDegree.toLiteralHom q sourceDegree ≫
            literalMap) ≫
            ConcreteCechDegree.literalAugmentationHom q targetDegree
      rw [Category.assoc,
        ConcreteCechDegree.toLiteralHom_comp_literalAugmentationHom,
        Category.assoc, literal_base,
        ConcreteCechDegree.toLiteralHom_comp_literalAugmentationHom]
      apply Cat.Hom.ext
      exact concrete_base
  have h' := congrArg Cat.Hom.toFunctor h
  let hobj :
      ∀ X,
        (concreteMap ⋙
            ConcreteCechDegree.toLiteralFunctor q targetDegree).obj X =
          (ConcreteCechDegree.toLiteralFunctor q sourceDegree ⋙
            literalMap.toFunctor).obj X :=
    fun X => Functor.congr_obj h' X
  refine CategoryTheory.Functor.ext hobj ?_
  intro X Y f
  exact Functor.congr_hom h' f

set_option backward.isDefEq.respectTransparency false in
/-- The concrete first pair projection is the literal `δ 1` face under the
degree equivalences. -/
theorem concretePairLeft_toLiteral
    (q : U ⥤ B) :
    concretePairLeft q ⋙
        (ConcreteCechDegree.concreteDegreeEquivalence q 0).functor =
      (ConcreteCechDegree.concreteDegreeEquivalence q 1).functor ⋙
        (pairLeft q).toFunctor := by
  have h :
      Functor.toCatHom (concretePairLeft q) ≫
          ConcreteCechDegree.toLiteralHom q 0 =
        ConcreteCechDegree.toLiteralHom q 1 ≫ pairLeft q := by
    apply WidePullback.hom_ext
    · intro i
      fin_cases i
      change
        (Functor.toCatHom (concretePairLeft q) ≫
            ConcreteCechDegree.toLiteralHom q 0) ≫
            ConcreteCechDegree.literalCoordinateHom q 0 0 =
          (ConcreteCechDegree.toLiteralHom q 1 ≫ pairLeft q) ≫
            ConcreteCechDegree.literalCoordinateHom q 0 0
      rw [Category.assoc,
        ConcreteCechDegree.toLiteralHom_comp_literalCoordinateHom]
      have face_projection :
          pairLeft q ≫
              ConcreteCechDegree.literalCoordinateHom q 0 0 =
            ConcreteCechDegree.literalCoordinateHom q 1 0 := by
        simp [pairLeft, SimplicialObject.δ, cechNerve,
          CategoryTheory.Arrow.cechNerve,
          ConcreteCechDegree.literalCoordinateHom,
          degreeProjection]
        congr 1
      rw [Category.assoc, face_projection]
      rw [ConcreteCechDegree.toLiteralHom_comp_literalCoordinateHom]
      apply Cat.Hom.ext
      rfl
    · change
        (Functor.toCatHom (concretePairLeft q) ≫
            ConcreteCechDegree.toLiteralHom q 0) ≫
            ConcreteCechDegree.literalAugmentationHom q 0 =
          (ConcreteCechDegree.toLiteralHom q 1 ≫ pairLeft q) ≫
            ConcreteCechDegree.literalAugmentationHom q 0
      rw [Category.assoc,
        ConcreteCechDegree.toLiteralHom_comp_literalAugmentationHom]
      have face_augmentation :
          pairLeft q ≫
              ConcreteCechDegree.literalAugmentationHom q 0 =
            ConcreteCechDegree.literalAugmentationHom q 1 := by
        simp [pairLeft, SimplicialObject.δ, cechNerve,
          CategoryTheory.Arrow.cechNerve,
          ConcreteCechDegree.literalAugmentationHom]
      rw [Category.assoc, face_augmentation]
      rw [ConcreteCechDegree.toLiteralHom_comp_literalAugmentationHom]
      apply Cat.Hom.ext
      rfl
  have h' := congrArg Cat.Hom.toFunctor h
  let hobj :
      ∀ X,
        (concretePairLeft q ⋙
            (ConcreteCechDegree.concreteDegreeEquivalence q 0).functor).obj X =
          ((ConcreteCechDegree.concreteDegreeEquivalence q 1).functor ⋙
            (pairLeft q).toFunctor).obj X :=
    fun X => Functor.congr_obj h' X
  refine CategoryTheory.Functor.ext hobj ?_
  intro X Y f
  exact Functor.congr_hom h' f

set_option backward.isDefEq.respectTransparency false in
/-- The concrete second pair projection is the literal `δ 0` face under
the degree equivalences. -/
theorem concretePairRight_toLiteral
    (q : U ⥤ B) :
    concretePairRight q ⋙
        (ConcreteCechDegree.concreteDegreeEquivalence q 0).functor =
      (ConcreteCechDegree.concreteDegreeEquivalence q 1).functor ⋙
        (pairRight q).toFunctor := by
  change
    concretePairRight q ⋙
        ConcreteCechDegree.toLiteralFunctor q 0 =
      ConcreteCechDegree.toLiteralFunctor q 1 ⋙
        (pairRight q).toFunctor
  refine toLiteral_square_of_projections q
    (concretePairRight q) (pairRight q)
    (fun _ => (1 : Fin 2)) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    rfl
  · rfl
  · intro i
    fin_cases i
    simp [pairRight, SimplicialObject.δ, cechNerve,
      CategoryTheory.Arrow.cechNerve,
      ConcreteCechDegree.literalCoordinateHom,
      degreeProjection]
    congr 1
  · simp [pairRight, SimplicialObject.δ, cechNerve,
      CategoryTheory.Arrow.cechNerve,
      ConcreteCechDegree.literalAugmentationHom]

set_option backward.isDefEq.respectTransparency false in
/-- The concrete repeated coordinate is the literal `σ 0` degeneracy
under the degree equivalences. -/
theorem concreteDiagonal_toLiteral
    (q : U ⥤ B) :
    concreteDiagonal q ⋙
        (ConcreteCechDegree.concreteDegreeEquivalence q 1).functor =
      (ConcreteCechDegree.concreteDegreeEquivalence q 0).functor ⋙
        (diagonal q).toFunctor := by
  change
    concreteDiagonal q ⋙
        ConcreteCechDegree.toLiteralFunctor q 1 =
      ConcreteCechDegree.toLiteralFunctor q 0 ⋙
        (diagonal q).toFunctor
  refine toLiteral_square_of_projections q
    (concreteDiagonal q) (diagonal q)
    (fun _ => (0 : Fin 1)) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> rfl
  · rfl
  · intro i
    fin_cases i <;>
      simp [diagonal, SimplicialObject.σ, cechNerve,
        CategoryTheory.Arrow.cechNerve,
        ConcreteCechDegree.literalCoordinateHom,
        degreeProjection] <;>
      congr 1
  · simp [diagonal, SimplicialObject.σ, cechNerve,
      CategoryTheory.Arrow.cechNerve,
      ConcreteCechDegree.literalAugmentationHom]

set_option backward.isDefEq.respectTransparency false in
/-- The concrete `(0,1)` triple face is the literal `δ 2` face under the
degree equivalences. -/
theorem concreteTripleFace01_toLiteral
    (q : U ⥤ B) :
    concreteTripleFace01 q ⋙
        (ConcreteCechDegree.concreteDegreeEquivalence q 1).functor =
      (ConcreteCechDegree.concreteDegreeEquivalence q 2).functor ⋙
        (tripleFace01 q).toFunctor := by
  change
    concreteTripleFace01 q ⋙
        ConcreteCechDegree.toLiteralFunctor q 1 =
      ConcreteCechDegree.toLiteralFunctor q 2 ⋙
        (tripleFace01 q).toFunctor
  refine toLiteral_square_of_projections q
    (concreteTripleFace01 q) (tripleFace01 q)
    (fun i => Fin.cases (0 : Fin 3) (fun _ => (1 : Fin 3)) i)
    ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> rfl
  · rfl
  · intro i
    fin_cases i <;>
      simp [tripleFace01, SimplicialObject.δ, cechNerve,
        CategoryTheory.Arrow.cechNerve,
        ConcreteCechDegree.literalCoordinateHom,
        degreeProjection] <;>
      congr 1
  · simp [tripleFace01, SimplicialObject.δ, cechNerve,
      CategoryTheory.Arrow.cechNerve,
      ConcreteCechDegree.literalAugmentationHom]

set_option backward.isDefEq.respectTransparency false in
/-- The concrete `(1,2)` triple face is the literal `δ 0` face under the
degree equivalences. -/
theorem concreteTripleFace12_toLiteral
    (q : U ⥤ B) :
    concreteTripleFace12 q ⋙
        (ConcreteCechDegree.concreteDegreeEquivalence q 1).functor =
      (ConcreteCechDegree.concreteDegreeEquivalence q 2).functor ⋙
        (tripleFace12 q).toFunctor := by
  change
    concreteTripleFace12 q ⋙
        ConcreteCechDegree.toLiteralFunctor q 1 =
      ConcreteCechDegree.toLiteralFunctor q 2 ⋙
        (tripleFace12 q).toFunctor
  refine toLiteral_square_of_projections q
    (concreteTripleFace12 q) (tripleFace12 q)
    (fun i => Fin.cases (1 : Fin 3) (fun _ => (2 : Fin 3)) i)
    ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> rfl
  · rfl
  · intro i
    fin_cases i <;>
      simp [tripleFace12, SimplicialObject.δ, cechNerve,
        CategoryTheory.Arrow.cechNerve,
        ConcreteCechDegree.literalCoordinateHom,
        degreeProjection] <;>
      congr 1
  · simp [tripleFace12, SimplicialObject.δ, cechNerve,
      CategoryTheory.Arrow.cechNerve,
      ConcreteCechDegree.literalAugmentationHom]

set_option backward.isDefEq.respectTransparency false in
/-- The concrete `(0,2)` triple face is the literal `δ 1` face under the
degree equivalences. -/
theorem concreteTripleFace02_toLiteral
    (q : U ⥤ B) :
    concreteTripleFace02 q ⋙
        (ConcreteCechDegree.concreteDegreeEquivalence q 1).functor =
      (ConcreteCechDegree.concreteDegreeEquivalence q 2).functor ⋙
        (tripleFace02 q).toFunctor := by
  change
    concreteTripleFace02 q ⋙
        ConcreteCechDegree.toLiteralFunctor q 1 =
      ConcreteCechDegree.toLiteralFunctor q 2 ⋙
        (tripleFace02 q).toFunctor
  refine toLiteral_square_of_projections q
    (concreteTripleFace02 q) (tripleFace02 q)
    (fun i => Fin.cases (0 : Fin 3) (fun _ => (2 : Fin 3)) i)
    ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> rfl
  · rfl
  · intro i
    fin_cases i <;>
      simp [tripleFace02, SimplicialObject.δ, cechNerve,
        CategoryTheory.Arrow.cechNerve,
        ConcreteCechDegree.literalCoordinateHom,
        degreeProjection] <;>
      congr 1
  · simp [tripleFace02, SimplicialObject.δ, cechNerve,
      CategoryTheory.Arrow.cechNerve,
      ConcreteCechDegree.literalAugmentationHom]

end VerificationKernel.Mechanics.Descent

