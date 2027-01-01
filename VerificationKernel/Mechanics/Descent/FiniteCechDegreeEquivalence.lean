import VerificationKernel.Mechanics.Descent.FiniteCechConcreteDegree

/-!
# Equivalence of literal and concrete finite Čech degrees

This lower-layer file proves that the explicit common-base model of every
finite Čech degree is exactly the degree chosen by Mathlib's wide-pullback
limit.  The comparison uses only the wide-pullback universal property; the
chosen limit in `Cat` is never unfolded.

It also identifies literal degree zero with the cover groupoid through the
retained Čech projection.  There is no low-degree face map, descent datum,
effectivity theorem, site, or hyperdescent claim here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Category

universe u

namespace VerificationKernel.Mechanics.Descent

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B]

namespace ConcreteCechDegree

variable {q : U ⥤ B}

private theorem object_ext
    {n : ℕ}
    (first second : ConcreteCechDegree q n)
    (base : first.base = second.base)
    (coordinate :
      ∀ i, first.coordinate i = second.coordinate i) :
    first = second := by
  cases first with
  | mk firstBase firstCoordinate firstCoordinateEq =>
      cases second with
      | mk secondBase secondCoordinate secondCoordinateEq =>
          dsimp at base coordinate
          subst secondBase
          have coordinateEq :
              firstCoordinate = secondCoordinate := by
            funext i
            exact coordinate i
          subst secondCoordinate
          rfl

set_option backward.isDefEq.respectTransparency false in
/-- Reading a literal degree and then applying the universal concrete-to-
literal map is strictly the identity functor. -/
theorem fromLiteral_comp_toLiteral (q : U ⥤ B) (n : ℕ) :
    fromLiteralFunctor q n ⋙ toLiteralFunctor q n =
      𝟭 (cechDegree q n) := by
  have h :
      Functor.toCatHom (fromLiteralFunctor q n) ≫
          toLiteralHom q n =
        (𝟙 (cechDegree q n) :
          cechDegree q n ⟶ cechDegree q n) := by
    apply WidePullback.hom_ext
    · intro i
      change
        (Functor.toCatHom (fromLiteralFunctor q n) ≫
            toLiteralHom q n) ≫
            literalCoordinateHom q n i =
          (𝟙 (cechDegree q n) :
              cechDegree q n ⟶ cechDegree q n) ≫
            literalCoordinateHom q n i
      rw [Category.assoc, toLiteralHom_comp_literalCoordinateHom]
      apply Cat.Hom.ext
      rfl
    · change
        (Functor.toCatHom (fromLiteralFunctor q n) ≫
            toLiteralHom q n) ≫
            literalAugmentationHom q n =
          (𝟙 (cechDegree q n) :
              cechDegree q n ⟶ cechDegree q n) ≫
            literalAugmentationHom q n
      rw [Category.assoc, toLiteralHom_comp_literalAugmentationHom]
      apply Cat.Hom.ext
      rfl
  have h' := congrArg Cat.Hom.toFunctor h
  let hobj :
      ∀ X,
        (fromLiteralFunctor q n ⋙ toLiteralFunctor q n).obj X =
          (𝟭 (cechDegree q n)).obj X :=
    fun X => Functor.congr_obj h' X
  refine CategoryTheory.Functor.ext hobj ?_
  intro X Y f
  exact Functor.congr_hom h' f

private theorem toLiteralFromLiteral_obj
    (q : U ⥤ B) (n : ℕ) (X : ConcreteCechDegree q n) :
    (toLiteralFunctor q n ⋙ fromLiteralFunctor q n).obj X = X := by
  apply object_ext
  · exact Functor.congr_obj
      (toLiteral_comp_literalAugmentation q n) X
  · intro i
    exact Functor.congr_obj
      (toLiteral_comp_literalCoordinate q n i) X

@[simp]
private theorem eqToHom_base
    {X Y : ConcreteCechDegree q n} (h : X = Y) :
    (eqToHom h : X ⟶ Y).base =
      eqToHom (congrArg ConcreteCechDegree.base h) := by
  subst h
  rfl

@[simp]
private theorem eqToHom_coordinate
    {X Y : ConcreteCechDegree q n} (h : X = Y)
    (i : Fin (n + 1)) :
    (eqToHom h : X ⟶ Y).coordinate i =
      eqToHom (congrArg (fun Z => Z.coordinate i) h) := by
  subst h
  rfl

@[simp]
private theorem comp_base
    {X Y Z : ConcreteCechDegree q n}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).base = f.base ≫ g.base := by
  rfl

@[simp]
private theorem comp_coordinate
    {X Y Z : ConcreteCechDegree q n}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : Fin (n + 1)) :
    (f ≫ g).coordinate i =
      f.coordinate i ≫ g.coordinate i := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Applying the universal concrete-to-literal map and reading its
projections is strictly the identity functor. -/
theorem toLiteral_comp_fromLiteral (q : U ⥤ B) (n : ℕ) :
    toLiteralFunctor q n ⋙ fromLiteralFunctor q n =
      𝟭 (ConcreteCechDegree q n) := by
  refine CategoryTheory.Functor.ext
    (toLiteralFromLiteral_obj q n) ?_
  intro X Y f
  apply Hom.ext
  · simpa only [
      Functor.comp_map,
      Functor.id_map,
      fromLiteralFunctor,
      baseFunctor,
      comp_base,
      eqToHom_base
    ] using
      Functor.congr_hom
        (toLiteral_comp_literalAugmentation q n) f
  · intro i
    simpa only [
      Functor.comp_map,
      Functor.id_map,
      fromLiteralFunctor,
      coordinateFunctor,
      comp_coordinate,
      eqToHom_coordinate
    ] using
      Functor.congr_hom
        (toLiteral_comp_literalCoordinate q n i) f

/-- The explicit common-base degree and Mathlib's literal wide-pullback
degree are equivalent, with the universal cone map as forward functor. -/
def concreteDegreeEquivalence (q : U ⥤ B) (n : ℕ) :
    ConcreteCechDegree q n ≌ cechDegree q n :=
  CategoryTheory.Equivalence.mk
    (toLiteralFunctor q n)
    (fromLiteralFunctor q n)
    (eqToIso (toLiteral_comp_fromLiteral q n).symm)
    (eqToIso (fromLiteral_comp_toLiteral q n))

/-- Insert one cover object as a concrete degree-zero tuple. -/
def degreeZeroCoordinateInverse (q : U ⥤ B) :
    U ⥤ ConcreteCechDegree q 0 where
  obj u :=
    { base := q.obj u
      coordinate := fun _ => u
      coordinate_eq := fun _ => rfl }
  map {u v} f :=
    { base := q.map f
      coordinate := fun _ => f
      commutes := by
        intro i
        simp }
  map_id := by
    intro u
    apply Hom.ext
    · change q.map (𝟙 u) = 𝟙 (q.obj u)
      simp
    · intro i
      change 𝟙 u = 𝟙 u
      rfl
  map_comp := by
    intro u v w f g
    apply Hom.ext
    · simp
    · intro i
      simp

set_option backward.isDefEq.respectTransparency false in
theorem degreeZeroInverse_comp_coordinate (q : U ⥤ B) :
    degreeZeroCoordinateInverse q ⋙ coordinateFunctor q 0 0 =
      𝟭 U := by
  rfl

private theorem degreeZeroCoordinateInverse_obj
    (q : U ⥤ B) (X : ConcreteCechDegree q 0) :
    (coordinateFunctor q 0 0 ⋙
        degreeZeroCoordinateInverse q).obj X = X := by
  apply object_ext
  · exact X.coordinate_eq 0
  · intro i
    fin_cases i
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem coordinate_comp_degreeZeroInverse (q : U ⥤ B) :
    coordinateFunctor q 0 0 ⋙ degreeZeroCoordinateInverse q =
      𝟭 (ConcreteCechDegree q 0) := by
  refine CategoryTheory.Functor.ext
    (degreeZeroCoordinateInverse_obj q) ?_
  intro X Y f
  apply Hom.ext
  · simpa only [
      Functor.comp_map,
      Functor.id_map,
      degreeZeroCoordinateInverse,
      baseFunctor,
      comp_base,
      eqToHom_base
    ] using
      Functor.congr_hom
        (coordinateFunctor_comp_cover q 0 0) f
  · intro i
    fin_cases i
    simp only [
      Functor.comp_map,
      Functor.id_map,
      degreeZeroCoordinateInverse,
      coordinateFunctor,
      comp_coordinate,
      eqToHom_coordinate,
      eqToHom_refl,
      Category.id_comp,
      Category.comp_id
    ]
    congr

/-- The concrete degree-zero tuple category is equivalent to the cover
groupoid by its unique coordinate. -/
def concreteDegreeZeroEquivalence (q : U ⥤ B) :
    ConcreteCechDegree q 0 ≌ U :=
  CategoryTheory.Equivalence.mk
    (coordinateFunctor q 0 0)
    (degreeZeroCoordinateInverse q)
    (eqToIso (coordinate_comp_degreeZeroInverse q).symm)
    (eqToIso (degreeZeroInverse_comp_coordinate q))

/-- Mathlib's literal degree zero is canonically equivalent to the cover
groupoid: first read its common-base tuple, then select the unique
coordinate. -/
def literalDegreeZeroEquivalence (q : U ⥤ B) :
    degreeZero q ≌ U :=
  (concreteDegreeEquivalence q 0).symm.trans
    (concreteDegreeZeroEquivalence q)

set_option backward.isDefEq.respectTransparency false in
/-- The forward functor of the literal degree-zero equivalence is exactly
the retained Čech projection, not merely naturally isomorphic to it. -/
theorem literalDegreeZeroEquivalence_functor (q : U ⥤ B) :
    (literalDegreeZeroEquivalence q).functor =
      (degreeProjection q 0 (0 : Fin 1)).toFunctor := by
  rfl

end ConcreteCechDegree

end VerificationKernel.Mechanics.Descent
