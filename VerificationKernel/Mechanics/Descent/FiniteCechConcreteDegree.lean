import VerificationKernel.Mechanics.Descent.FiniteCechNerve

/-!
# Concrete finite Čech degrees

This file gives an explicit common-base presentation of every finite degree
of the Čech nerve of a functor between small groupoids.  An object consists
of a base object, a finite family of cover objects, and exact equations
identifying the images of all cover objects with the common base.

The comparison with Mathlib's literal `Arrow.cechNerve` is made only through
the universal property of the wide pullback.  In particular, no internal
description of the chosen limit in `Cat` is unfolded.

Only formation and comparison are proved here.  There is no descent datum,
effectivity theorem, site, or hyperdescent claim.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Category
open scoped Simplicial

universe u

namespace VerificationKernel.Mechanics.Descent

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B]

/-! ## The common-base category -/

/-- The concrete common-base model of degree `n` of the Čech nerve. -/
structure ConcreteCechDegree (q : U ⥤ B) (n : ℕ) where
  /-- The common base object. -/
  base : B
  /-- The `n + 1` cover coordinates. -/
  coordinate : Fin (n + 1) → U
  /-- Every coordinate maps exactly to the common base. -/
  coordinate_eq : ∀ i, q.obj (coordinate i) = base

namespace ConcreteCechDegree

variable {q : U ⥤ B} {n : ℕ}

/-- A morphism in the common-base model. -/
structure Hom (source target : ConcreteCechDegree q n) where
  /-- The common base arrow. -/
  base : source.base ⟶ target.base
  /-- The coordinate arrows. -/
  coordinate : ∀ i, source.coordinate i ⟶ target.coordinate i
  /-- Every coordinate arrow lies over the common base arrow. -/
  commutes :
    ∀ i,
      q.map (coordinate i) ≫ eqToHom (target.coordinate_eq i) =
        eqToHom (source.coordinate_eq i) ≫ base

@[ext]
theorem Hom.ext
    {source target : ConcreteCechDegree q n}
    (first second : Hom source target)
    (base : first.base = second.base)
    (coordinate : ∀ i, first.coordinate i = second.coordinate i) :
    first = second := by
  cases first
  cases second
  congr
  funext i
  exact coordinate i

/-- Identity in the common-base model. -/
def id (X : ConcreteCechDegree q n) : Hom X X where
  base := 𝟙 X.base
  coordinate := fun i => 𝟙 (X.coordinate i)
  commutes := by
    intro i
    simp

/-- Composition in the common-base model. -/
def comp
    {X Y Z : ConcreteCechDegree q n}
    (f : Hom X Y) (g : Hom Y Z) :
    Hom X Z where
  base := f.base ≫ g.base
  coordinate := fun i => f.coordinate i ≫ g.coordinate i
  commutes := by
    intro i
    rw [q.map_comp, Category.assoc, g.commutes i]
    rw [← Category.assoc, f.commutes i, Category.assoc]

instance category : Category (ConcreteCechDegree q n) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by
    intro X Y f
    apply Hom.ext
    · simp [id, comp]
    · intro i
      simp [id, comp]
  comp_id := by
    intro X Y f
    apply Hom.ext
    · simp [id, comp]
    · intro i
      simp [id, comp]
  assoc := by
    intro W X Y Z f g h
    apply Hom.ext
    · simp [comp]
    · intro i
      simp [comp]

/-- Inversion in the common-base model. -/
def inv
    {X Y : ConcreteCechDegree q n}
    (f : X ⟶ Y) :
    Y ⟶ X where
  base := Groupoid.inv f.base
  coordinate := fun i => Groupoid.inv (f.coordinate i)
  commutes := by
    intro i
    rw [← cancel_epi (q.map (f.coordinate i))]
    simp only [← Category.assoc, ← q.map_comp, Groupoid.comp_inv]
    rw [f.commutes i]
    simp

instance groupoid : Groupoid (ConcreteCechDegree q n) where
  inv := inv
  inv_comp := by
    intro X Y f
    apply Hom.ext
    · change Groupoid.inv f.base ≫ f.base = 𝟙 _
      simp
    · intro i
      change Groupoid.inv (f.coordinate i) ≫ f.coordinate i = 𝟙 _
      simp
  comp_inv := by
    intro X Y f
    apply Hom.ext
    · change f.base ≫ Groupoid.inv f.base = 𝟙 _
      simp
    · intro i
      change f.coordinate i ≫ Groupoid.inv (f.coordinate i) = 𝟙 _
      simp

/-! ## Base and coordinate functors -/

/-- Forget a concrete Čech tuple to its common base. -/
def baseFunctor (q : U ⥤ B) (n : ℕ) :
    ConcreteCechDegree q n ⥤ B where
  obj X := X.base
  map f := f.base
  map_id := by
    intro X
    rfl
  map_comp := by
    intro X Y Z f g
    rfl

/-- Select one coordinate of a concrete Čech tuple. -/
def coordinateFunctor (q : U ⥤ B) (n : ℕ) (i : Fin (n + 1)) :
    ConcreteCechDegree q n ⥤ U where
  obj X := X.coordinate i
  map f := f.coordinate i
  map_id := by
    intro X
    rfl
  map_comp := by
    intro X Y Z f g
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every concrete coordinate followed by the cover functor is exactly the
common-base functor. -/
theorem coordinateFunctor_comp_cover
    (q : U ⥤ B) (n : ℕ) (i : Fin (n + 1)) :
    coordinateFunctor q n i ⋙ q = baseFunctor q n := by
  let hobj :
      ∀ X,
        (coordinateFunctor q n i ⋙ q).obj X =
          (baseFunctor q n).obj X :=
    fun X => X.coordinate_eq i
  refine CategoryTheory.Functor.ext
    hobj ?_
  intro X Y f
  calc
    q.map (f.coordinate i) =
        eqToHom (X.coordinate_eq i) ≫ f.base ≫
          eqToHom (Y.coordinate_eq i).symm := by
      rw [← cancel_mono (eqToHom (Y.coordinate_eq i))]
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id] using f.commutes i
    _ = eqToHom (hobj X) ≫ f.base ≫ eqToHom (hobj Y).symm := rfl

/-! ## Literal degree projections -/

/-- The literal augmentation Cat-morphism from degree `n` to the base. -/
def literalAugmentationHom (q : U ⥤ B) (n : ℕ) :
    cechDegree q n ⟶ Cat.of B :=
  WidePullback.base
    (fun _ : Fin (n + 1) => (coverArrow q).hom)

/-- The literal `i`th coordinate Cat-morphism. -/
def literalCoordinateHom
    (q : U ⥤ B) (n : ℕ) (i : Fin (n + 1)) :
    cechDegree q n ⟶ Cat.of U :=
  degreeProjection q n i

/-- The Cat-level coordinate/augmentation equation. -/
theorem literalCoordinateHom_comp_cover
    (q : U ⥤ B) (n : ℕ) (i : Fin (n + 1)) :
    literalCoordinateHom q n i ≫ (coverArrow q).hom =
      literalAugmentationHom q n :=
  WidePullback.π_arrow
    (fun _ : Fin (n + 1) => (coverArrow q).hom) i

/-- The literal augmentation from degree `n` to the base. -/
def literalAugmentation (q : U ⥤ B) (n : ℕ) :
    cechDegree q n ⥤ B :=
  (literalAugmentationHom q n).toFunctor

/-- The literal `i`th coordinate projection. -/
def literalCoordinate
    (q : U ⥤ B) (n : ℕ) (i : Fin (n + 1)) :
    cechDegree q n ⥤ U :=
  (literalCoordinateHom q n i).toFunctor

set_option backward.isDefEq.respectTransparency false in
/-- A literal coordinate followed by `q` is the literal augmentation. -/
theorem literalCoordinate_comp_cover
    (q : U ⥤ B) (n : ℕ) (i : Fin (n + 1)) :
    literalCoordinate q n i ⋙ q = literalAugmentation q n := by
  have h := congrArg Cat.Hom.toFunctor
    (literalCoordinateHom_comp_cover q n i)
  simpa only [
    literalCoordinate,
    literalAugmentation,
    Cat.Hom.comp_toFunctor,
    coverArrow,
    Arrow.mk_hom,
    Functor.toCatHom_toFunctor,
    Cat.of_α
  ] using h

/-! ## Comparison with the literal Mathlib degree -/

set_option backward.isDefEq.respectTransparency false in
/-- The Cat-level cone equation used to construct the comparison map. -/
theorem concreteCone_commutes
    (q : U ⥤ B) (n : ℕ) (i : Fin (n + 1)) :
    Functor.toCatHom (coordinateFunctor q n i) ≫
        (coverArrow q).hom =
      Functor.toCatHom (baseFunctor q n) := by
  apply Cat.Hom.ext
  simpa only [
    Cat.Hom.comp_toFunctor,
    coverArrow,
    Arrow.mk_hom,
    Functor.toCatHom_toFunctor,
    Cat.of_α
  ] using coordinateFunctor_comp_cover q n i

/-- The universal cone map at the Cat-morphism level. -/
def toLiteralHom (q : U ⥤ B) (n : ℕ) :
    Cat.of (ConcreteCechDegree q n) ⟶ cechDegree q n :=
  WidePullback.lift
    (Functor.toCatHom (baseFunctor q n))
    (fun i => Functor.toCatHom (coordinateFunctor q n i))
    (concreteCone_commutes q n)

/-- The universal cone map from the concrete common-base model to the
literal Mathlib Čech degree. -/
def toLiteralFunctor (q : U ⥤ B) (n : ℕ) :
    ConcreteCechDegree q n ⥤ cechDegree q n :=
  (toLiteralHom q n).toFunctor

/-- The comparison cone has the expected `i`th projection. -/
theorem toLiteralHom_comp_literalCoordinateHom
    (q : U ⥤ B) (n : ℕ) (i : Fin (n + 1)) :
    toLiteralHom q n ≫ literalCoordinateHom q n i =
      Functor.toCatHom (coordinateFunctor q n i) :=
  WidePullback.lift_π
    (fun _ : Fin (n + 1) => (coverArrow q).hom)
    (Functor.toCatHom (baseFunctor q n))
    (fun i => Functor.toCatHom (coordinateFunctor q n i))
    (concreteCone_commutes q n)
    i

/-- The comparison cone has the expected augmentation. -/
theorem toLiteralHom_comp_literalAugmentationHom
    (q : U ⥤ B) (n : ℕ) :
    toLiteralHom q n ≫ literalAugmentationHom q n =
      Functor.toCatHom (baseFunctor q n) :=
  WidePullback.lift_base
    (fun _ : Fin (n + 1) => (coverArrow q).hom)
    (Functor.toCatHom (baseFunctor q n))
    (fun i => Functor.toCatHom (coordinateFunctor q n i))
    (concreteCone_commutes q n)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem toLiteral_comp_literalCoordinate
    (q : U ⥤ B) (n : ℕ) (i : Fin (n + 1)) :
    toLiteralFunctor q n ⋙ literalCoordinate q n i =
      coordinateFunctor q n i := by
  have h := congrArg Cat.Hom.toFunctor
    (toLiteralHom_comp_literalCoordinateHom q n i)
  simpa only [
    toLiteralFunctor,
    literalCoordinate,
    Cat.of_α,
    Cat.Hom.comp_toFunctor,
    Functor.toCatHom_toFunctor
  ] using h

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem toLiteral_comp_literalAugmentation
    (q : U ⥤ B) (n : ℕ) :
    toLiteralFunctor q n ⋙ literalAugmentation q n =
      baseFunctor q n := by
  have h := congrArg Cat.Hom.toFunctor
    (toLiteralHom_comp_literalAugmentationHom q n)
  simpa only [
    toLiteralFunctor,
    literalAugmentation,
    Cat.of_α,
    Cat.Hom.comp_toFunctor,
    Functor.toCatHom_toFunctor
  ] using h

set_option backward.isDefEq.respectTransparency false in
set_option linter.defProp false in
/-- The exact common-base equality read from one literal coordinate. -/
def literalCoordinate_eq
    (q : U ⥤ B) (n : ℕ) (i : Fin (n + 1))
    (X : cechDegree q n) :
    q.obj ((literalCoordinate q n i).obj X) =
      (literalAugmentation q n).obj X := by
  change
    (literalCoordinate q n i ⋙ q).obj X =
      (literalAugmentation q n).obj X
  exact Functor.congr_obj
    (literalCoordinate_comp_cover q n i) X

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate arrow of a literal morphism lies over its common base
arrow. -/
theorem literalCoordinate_map_commutes
    (q : U ⥤ B) (n : ℕ) (i : Fin (n + 1))
    {X Y : cechDegree q n} (f : X ⟶ Y) :
    q.map ((literalCoordinate q n i).map f) ≫
        eqToHom (literalCoordinate_eq q n i Y) =
      eqToHom (literalCoordinate_eq q n i X) ≫
        (literalAugmentation q n).map f := by
  unfold literalCoordinate_eq
  change
    (literalCoordinate q n i ⋙ q).map f ≫
        eqToHom
          (Functor.congr_obj
            (literalCoordinate_comp_cover q n i) Y) =
      eqToHom
          (Functor.congr_obj
            (literalCoordinate_comp_cover q n i) X) ≫
        (literalAugmentation q n).map f
  rw [Functor.congr_hom
    (literalCoordinate_comp_cover q n i) f]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Read the common base and coordinates of an object or morphism in the
literal Mathlib degree. -/
def fromLiteralFunctor (q : U ⥤ B) (n : ℕ) :
    cechDegree q n ⥤ ConcreteCechDegree q n where
  obj X :=
    { base := (literalAugmentation q n).obj X
      coordinate := fun i => (literalCoordinate q n i).obj X
      coordinate_eq := fun i => literalCoordinate_eq q n i X }
  map {X Y} f :=
    { base := (literalAugmentation q n).map f
      coordinate := fun i => (literalCoordinate q n i).map f
      commutes := by
        intro i
        exact literalCoordinate_map_commutes q n i f }
  map_id := by
    intro X
    apply Hom.ext
    · change (literalAugmentation q n).map (𝟙 X) = 𝟙 _
      simp
    · intro i
      change (literalCoordinate q n i).map (𝟙 X) = 𝟙 _
      simp
  map_comp := by
    intro X Y Z f g
    apply Hom.ext
    · change
        (literalAugmentation q n).map (f ≫ g) =
          (literalAugmentation q n).map f ≫
            (literalAugmentation q n).map g
      simp
    · intro i
      change
        (literalCoordinate q n i).map (f ≫ g) =
          (literalCoordinate q n i).map f ≫
            (literalCoordinate q n i).map g
      simp

end ConcreteCechDegree

end VerificationKernel.Mechanics.Descent
