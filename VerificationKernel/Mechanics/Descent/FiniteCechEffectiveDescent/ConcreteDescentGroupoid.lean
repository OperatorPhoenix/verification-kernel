import VerificationKernel.Mechanics.Descent.FiniteCechEffectiveDescent.LowDegreeBase

/-!
# Concrete Čech descent groupoid

Defines strict common-base Čech descent data (`ConcreteCechDescentGroupoid`), compatible
invertible modifications, their `Category` and `Groupoid` instances, and the forgetful functor
`upstairsFunctor` to degree-zero cartesian sections.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B]

/-- The transport law pulled back to one strict common-base degree. -/
abbrev ConcreteDegreeTransport (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) (n : ℕ) :=
  E.pullback (ConcreteCechDegree.baseFunctor q n)

/-- Cartesian sections on one strict common-base degree. -/
abbrev ConcreteDegreeSection (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) (n : ℕ) :=
  CartesianSectionGroupoid (ConcreteDegreeTransport q E n)

/-- Descent data in the strict common-base presentation: a degree-zero cartesian section equipped
with natural overlap isomorphisms satisfying diagonal unit and triple cocycle equations. -/
structure ConcreteCechDescentGroupoid (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) where
  upstairs : ConcreteDegreeSection q E 0
  overlap :
    ∀ x : ConcreteDegreeOne q,
      upstairs.obj ((concretePairLeft q).obj x) ≅ upstairs.obj ((concretePairRight q).obj x)
  overlap_naturality :
    ∀ {x y : ConcreteDegreeOne q} (f : x ⟶ y),
      (E.transport f.base).map (overlap y).hom ≫
          (upstairs.comparison ((concretePairRight q).map f)).hom =
        (upstairs.comparison ((concretePairLeft q).map f)).hom ≫ (overlap x).hom
  diagonal_unit :
    ∀ x : ConcreteDegreeZero q, (overlap ((concreteDiagonal q).obj x)).hom = 𝟙 _
  triple_cocycle :
    ∀ x : ConcreteDegreeTwo q,
      (overlap ((concreteTripleFace01 q).obj x)).hom ≫
          (overlap ((concreteTripleFace12 q).obj x)).hom =
        (overlap ((concreteTripleFace02 q).obj x)).hom

namespace ConcreteCechDescentGroupoid

variable {q : U ⥤ B} {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}

/-- A compatible invertible modification of concrete descent data. -/
structure Hom (source target : ConcreteCechDescentGroupoid q E) where
  upstairs : source.upstairs ≅ target.upstairs
  overlap_compatibility :
    ∀ x : ConcreteDegreeOne q,
      (upstairs.hom.app ((concretePairLeft q).obj x)).hom ≫ (target.overlap x).hom =
        (source.overlap x).hom ≫ (upstairs.hom.app ((concretePairRight q).obj x)).hom

@[ext]
theorem Hom.ext {source target : ConcreteCechDescentGroupoid q E}
    (first second : Hom source target) (h : first.upstairs.hom = second.upstairs.hom) :
    first = second := by
  cases first; cases second
  cases Iso.ext h
  rfl

/-- Identity concrete descent modification. -/
def id (descent : ConcreteCechDescentGroupoid q E) : Hom descent descent where
  upstairs := Iso.refl _
  overlap_compatibility x := by
    change 𝟙 _ ≫ (descent.overlap x).hom = (descent.overlap x).hom ≫ 𝟙 _
    simp

/-- Composition of concrete descent modifications. -/
def comp {first second third : ConcreteCechDescentGroupoid q E}
    (eta : Hom first second) (theta : Hom second third) : Hom first third where
  upstairs := eta.upstairs ≪≫ theta.upstairs
  overlap_compatibility x := by
    change ((eta.upstairs.hom.app ((concretePairLeft q).obj x)).hom ≫
        (theta.upstairs.hom.app ((concretePairLeft q).obj x)).hom) ≫ (third.overlap x).hom =
      (first.overlap x).hom ≫ ((eta.upstairs.hom.app ((concretePairRight q).obj x)).hom ≫
        (theta.upstairs.hom.app ((concretePairRight q).obj x)).hom)
    rw [Category.assoc, theta.overlap_compatibility x, ← Category.assoc,
      eta.overlap_compatibility x, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Inverse concrete descent modification. -/
def inv {source target : ConcreteCechDescentGroupoid q E}
    (eta : Hom source target) : Hom target source where
  upstairs := eta.upstairs.symm
  overlap_compatibility x := by
    have leftInv :
        (eta.upstairs.symm.hom.app ((concretePairLeft q).obj x)).hom ≫
          (eta.upstairs.hom.app ((concretePairLeft q).obj x)).hom = 𝟙 _ :=
      congrArg (fun k => (k.app ((concretePairLeft q).obj x)).hom) eta.upstairs.inv_hom_id
    have rightInv :
        (eta.upstairs.symm.hom.app ((concretePairRight q).obj x)).hom ≫
          (eta.upstairs.hom.app ((concretePairRight q).obj x)).hom = 𝟙 _ :=
      congrArg (fun k => (k.app ((concretePairRight q).obj x)).hom) eta.upstairs.inv_hom_id
    apply (cancel_mono (eta.upstairs.hom.app ((concretePairRight q).obj x)).hom).1
    simp only [Category.assoc]
    rw [← eta.overlap_compatibility x, ← Category.assoc, leftInv, Category.id_comp,
      rightInv, Category.comp_id]

instance category : Category (ConcreteCechDescentGroupoid q E) where
  Hom := Hom
  id := id
  comp := comp
  id_comp _ := Hom.ext _ _ (by simp [id, comp])
  comp_id _ := Hom.ext _ _ (by simp [id, comp])
  assoc _ _ _ := Hom.ext _ _ (by simp [comp])

instance groupoid : Groupoid (ConcreteCechDescentGroupoid q E) where
  inv := inv
  inv_comp f := Hom.ext _ _ (by change f.upstairs.inv ≫ f.upstairs.hom = 𝟙 _; simp)
  comp_inv f := Hom.ext _ _ (by change f.upstairs.hom ≫ f.upstairs.inv = 𝟙 _; simp)

/-- Forget concrete descent data to its degree-zero cartesian section. -/
def upstairsFunctor : ConcreteCechDescentGroupoid q E ⥤ ConcreteDegreeSection q E 0 where
  obj descent := descent.upstairs
  map eta := eta.upstairs.hom
  map_id _ := rfl
  map_comp _ _ := rfl

end ConcreteCechDescentGroupoid

end VerificationKernel.Mechanics.Descent
