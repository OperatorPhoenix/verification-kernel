import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Selected-nerve degree-two cohomology with local coefficients

This file constructs the mathematically minimal abelian degree-two carrier
needed by F4 Unit 9.  Fix a small category `B` and a declared contravariant
band

`A : Bᵒᵖ ⥤ CommGrpCat`.

The cochains below are **unnormalized**: identity arrows and degenerate
composable strings remain among the indices.  A degree-one cochain assigns an
element of the coefficient group over the source of every arrow.  A
degree-two cochain does the same for every composable pair.  Its cocycle law is

`ω(f,g) * ω(f ≫ g,h) =
  A(f)(ω(g,h)) * ω(f,g ≫ h)`.

The literal degree-one coboundary is

`δb(f,g) = b(f) * A(f)(b(g)) * b(f ≫ g)⁻¹`.

We prove directly that every such coboundary satisfies the twisted cocycle
law, form `Z²` and `B²` as explicit subgroups, and define

`SelectedNerveH2 A = Z² / B²`.

This is only the degree-two quotient of the selected nerve of the declared
category and band.  It makes no cover-independence, refinement-invariance,
sheaf-cohomology, derived-functor, nonabelian-cohomology, or general
cohomology claim.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Obstruction.LocalCoefficientH2

universe u v w

variable {B : Type u} [Category.{v} B]

/-! ## Explicit selected-nerve indices -/

/-- An arrow, packaged with its source and target. -/
structure ArrowIndex (B : Type u) [Category.{v} B] where
  source : B
  target : B
  hom : source ⟶ target

/-- A composable pair `source ⟶ middle ⟶ target`. -/
structure PairIndex (B : Type u) [Category.{v} B] where
  source : B
  middle : B
  target : B
  first : source ⟶ middle
  second : middle ⟶ target

/-- A composable triple `zero ⟶ one ⟶ two ⟶ three`. -/
structure TripleIndex (B : Type u) [Category.{v} B] where
  zero : B
  one : B
  two : B
  three : B
  first : zero ⟶ one
  second : one ⟶ two
  third : two ⟶ three

namespace PairIndex

/-- The first arrow of a composable pair. -/
def firstArrow (pair : PairIndex B) : ArrowIndex B where
  source := pair.source
  target := pair.middle
  hom := pair.first

/-- The second arrow of a composable pair. -/
def secondArrow (pair : PairIndex B) : ArrowIndex B where
  source := pair.middle
  target := pair.target
  hom := pair.second

/-- The composite arrow of a composable pair. -/
def compositeArrow (pair : PairIndex B) : ArrowIndex B where
  source := pair.source
  target := pair.target
  hom := pair.first ≫ pair.second

end PairIndex

namespace TripleIndex

/-- The pair formed by the first two arrows. -/
def firstPair (triple : TripleIndex B) : PairIndex B where
  source := triple.zero
  middle := triple.one
  target := triple.two
  first := triple.first
  second := triple.second

/-- The pair formed by the last two arrows. -/
def lastPair (triple : TripleIndex B) : PairIndex B where
  source := triple.one
  middle := triple.two
  target := triple.three
  first := triple.second
  second := triple.third

/-- The pair `(first ≫ second, third)`. -/
def leftAssociatedPair (triple : TripleIndex B) : PairIndex B where
  source := triple.zero
  middle := triple.two
  target := triple.three
  first := triple.first ≫ triple.second
  second := triple.third

/-- The pair `(first, second ≫ third)`. -/
def rightAssociatedPair (triple : TripleIndex B) : PairIndex B where
  source := triple.zero
  middle := triple.one
  target := triple.three
  first := triple.first
  second := triple.second ≫ triple.third

end TripleIndex

/-! ## Unnormalized cochains and the twisted cocycle equation -/

variable (A : Bᵒᵖ ⥤ CommGrpCat.{w})

/-- Unnormalized multiplicative degree-one cochains.

The dependent-arrow presentation is equivalent to a dependent function on
`ArrowIndex B`, but keeps the source coefficient fiber definitionally visible
to Lean's group operations.
-/
abbrev OneCochain :=
  ∀ {source target : B}, (source ⟶ target) →
    A.obj (Opposite.op source)

/-- Unnormalized multiplicative degree-two cochains.

As for `OneCochain`, the explicit dependent binders are the type-theoretic
presentation of functions on `PairIndex B`.
-/
abbrev TwoCochain :=
  ∀ {source middle target : B},
    (source ⟶ middle) → (middle ⟶ target) →
      A.obj (Opposite.op source)

namespace OneCochain

/-- Evaluate a degree-one cochain on a packaged arrow index. -/
def onArrow (b : OneCochain A) (arrow : ArrowIndex B) :
    A.obj (Opposite.op arrow.source) :=
  b arrow.hom

end OneCochain

namespace TwoCochain

/-- Evaluate a degree-two cochain on a packaged composable-pair index. -/
def onPair (ω : TwoCochain A) (pair : PairIndex B) :
    A.obj (Opposite.op pair.source) :=
  ω pair.first pair.second

end TwoCochain

/-- Contravariant coefficient transport along one base arrow. -/
def pullback
    {source target : B} (f : source ⟶ target) :
    A.obj (Opposite.op target) →* A.obj (Opposite.op source) :=
  (A.map f.op).hom

/-- The literal multiplicative degree-one coboundary. -/
def coboundary₁ (b : OneCochain A) : TwoCochain A :=
  fun f g =>
    b f * pullback A f (b g) * (b (f ≫ g))⁻¹

/-- The twisted degree-two cocycle equation for the declared local
coefficient transport. -/
def IsTwoCocycle (ω : TwoCochain A) : Prop :=
  ∀ {zero one two three : B}
      (f : zero ⟶ one) (g : one ⟶ two) (h : two ⟶ three),
    ω f g * ω (f ≫ g) h =
      pullback A f (ω g h) * ω f (g ≫ h)

/-- The cocycle equation evaluated on one packaged composable triple. -/
theorem IsTwoCocycle.onTriple
    {ω : TwoCochain A} (hω : IsTwoCocycle A ω)
    (triple : TripleIndex B) :
    (show A.obj (Opposite.op triple.zero) from
        TwoCochain.onPair A ω triple.firstPair) *
      (show A.obj (Opposite.op triple.zero) from
        TwoCochain.onPair A ω triple.leftAssociatedPair) =
      pullback A triple.first
          (show A.obj (Opposite.op triple.one) from
            TwoCochain.onPair A ω triple.lastPair) *
        (show A.obj (Opposite.op triple.zero) from
          TwoCochain.onPair A ω triple.rightAssociatedPair) :=
  hω triple.first triple.second triple.third

/-! ## Coboundaries are cocycles -/

/-- Contravariant coefficient transport respects composition pointwise. -/
theorem pullback_comp
    {x y z : B} (f : x ⟶ y) (g : y ⟶ z)
    (a : A.obj (Opposite.op z)) :
    pullback A f (pullback A g a) =
      pullback A (f ≫ g) a := by
  change A.map f.op (A.map g.op a) = A.map (f ≫ g).op a
  rw [← Functor.map_comp_apply]
  rfl

/-- The selected-nerve identity `δ²δ¹ = 1`, stated as the twisted cocycle
equation for the literal degree-one coboundary. -/
theorem coboundary₁_isTwoCocycle
    (b : OneCochain A) :
    IsTwoCocycle A (coboundary₁ A b) := by
  intro x y z w f g h
  simp only [coboundary₁, map_mul, map_inv]
  rw [pullback_comp A f g]
  simp [Category.assoc, mul_comm, mul_left_comm, mul_assoc]

/-! ## The groups `Z²`, `B²`, and their quotient -/

/-- The degree-one coboundary as a homomorphism of commutative cochain
groups. -/
def coboundary₁Hom : OneCochain A →* TwoCochain A where
  toFun := coboundary₁ A
  map_one' := by
    funext x y z f g
    simp [coboundary₁]
  map_mul' := by
    intro b c
    funext x y z f g
    simp only [coboundary₁, Pi.mul_apply, map_mul, mul_inv_rev]
    ac_rfl

/-- The subgroup `Z²` cut out by the twisted cocycle equation. -/
def TwoCocycles : Subgroup (TwoCochain A) where
  carrier := {ω | IsTwoCocycle A ω}
  one_mem' := by
    intro x y z w f g h
    simp
  mul_mem' := by
    intro ω η hω hη x y z w f g h
    change
      (ω f g * η f g) * (ω (f ≫ g) h * η (f ≫ g) h) =
        pullback A f (ω g h * η g h) *
          (ω f (g ≫ h) * η f (g ≫ h))
    calc
      _ = (ω f g * ω (f ≫ g) h) *
          (η f g * η (f ≫ g) h) := by
            ac_rfl
      _ = (pullback A f (ω g h) * ω f (g ≫ h)) *
          (pullback A f (η g h) * η f (g ≫ h)) := by
            rw [hω f g h, hη f g h]
      _ = _ := by
            rw [map_mul]
            ac_rfl
  inv_mem' := by
    intro ω hω x y z w f g h
    change
      (ω f g)⁻¹ * (ω (f ≫ g) h)⁻¹ =
        pullback A f ((ω g h)⁻¹) * (ω f (g ≫ h))⁻¹
    simpa only [mul_inv_rev, map_inv, mul_comm] using
      congrArg Inv.inv (hω f g h)

/-- The degree-one coboundary with codomain restricted to `Z²`. -/
def coboundaryIntoTwoCocycles :
    OneCochain A →* TwoCocycles A :=
  (coboundary₁Hom A).codRestrict
    (TwoCocycles A)
    (fun b => coboundary₁_isTwoCocycle A b)

/-- The subgroup `B² ⊆ Z²` of literal degree-one coboundaries. -/
def TwoCoboundaries : Subgroup (TwoCocycles A) :=
  (coboundaryIntoTwoCocycles A).range

/-- The explicit selected-nerve degree-two quotient `Z² / B²`. -/
abbrev SelectedNerveH2 :=
  TwoCocycles A ⧸ TwoCoboundaries A

/-- Projection of a selected-nerve two-cocycle to its degree-two class. -/
def selectedNerveH2Class
    (ω : TwoCocycles A) :
    SelectedNerveH2 A :=
  QuotientGroup.mk' (TwoCoboundaries A) ω

/-- A selected-nerve degree-two class is the identity exactly when its
cocycle has a literal degree-one primitive. -/
theorem selectedNerveH2Class_eq_one_iff
    (ω : TwoCocycles A) :
    selectedNerveH2Class A ω = 1 ↔
      ∃ b : OneCochain A,
        coboundaryIntoTwoCocycles A b = ω := by
  change
    (ω : SelectedNerveH2 A) = 1 ↔
      ∃ b : OneCochain A,
        coboundaryIntoTwoCocycles A b = ω
  rw [QuotientGroup.eq_one_iff]
  exact MonoidHom.mem_range

/-- Underlying-cochain form of `selectedNerveH2Class_eq_one_iff`. -/
theorem selectedNerveH2Class_eq_one_iff_exists_coboundary₁
    (ω : TwoCocycles A) :
    selectedNerveH2Class A ω = 1 ↔
      ∃ b : OneCochain A,
        (coboundary₁ A b : TwoCochain A) =
          (ω.1 : TwoCochain A) := by
  rw [selectedNerveH2Class_eq_one_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact
      ⟨b, congrArg
        (fun z : TwoCocycles A => (z.1 : TwoCochain A)) hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb⟩

end VerificationKernel.Mechanics.Obstruction.LocalCoefficientH2
