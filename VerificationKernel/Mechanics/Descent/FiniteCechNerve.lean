import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.CategoryTheory.Category.Cat.Limit

/-!
# A finite groupoid cover and its full Čech nerve

This file is the formation surface for Unit 8 descent.  It records a
*selected* finite cover functor between groupoids, including object
surjectivity and unique arrow lifts, and applies Mathlib's all-degree
`CategoryTheory.Arrow.cechNerve` construction to the categorical morphism
`q.toCatHom`.

The named objects and maps in degrees zero, one, and two are convenience
accessors for downstream descent formulas.  They are only the 2-truncated
interface of the full Mathlib simplicial object; they do not replace it.

Exact formation boundary: the input is a supplied finite groupoid cover.
This file does not construct a cover from atlas data, prove a general
effective-descent theorem, introduce a Grothendieck topology, or assert any
later obstruction, monodromy, or global-section result.

Mathlib's limit construction for `Cat` used here is available for
`Cat.{u, u}`.  Consequently the source and target groupoids are small in one
common universe: both their objects and their morphisms live in `Type u`.
-/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe u

namespace VerificationKernel.Mechanics.Descent

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B]

/-! ## Selected unique lifts -/

/-- A lift of an outgoing base arrow, with the lifted target identified
exactly with the requested target.

The equality is retained as data because a functor need not make its object
map definitionally surjective. -/
structure OutgoingLift
    (q : U ⥤ B)
    {u : U} {b : B}
    (f : q.obj u ⟶ b) where
  target : U
  target_eq : q.obj target = b
  hom : u ⟶ target
  map_hom : q.map hom ≫ eqToHom target_eq = f

/-- A lift of an incoming base arrow, retained explicitly as the
opposite-orientation interface for downstream restriction maps.

For groupoids this orientation can be recovered from outgoing lifts by
inversion.  Keeping it in the selected cover avoids imposing a particular
derived choice on later files. -/
structure IncomingLift
    (q : U ⥤ B)
    {u : U} {b : B}
    (f : b ⟶ q.obj u) where
  source : U
  source_eq : q.obj source = b
  hom : source ⟶ u
  map_hom : eqToHom source_eq ≫ f = q.map hom

/-- A supplied finite effective cover of groupoids.

Finiteness means supplied exhaustive object and Hom rosters on both
groupoids.  `Unique` packages a chosen lift together with uniqueness, so the
cover contains actual lift data rather than a merely truncated existence
claim. -/
structure SelectedFiniteEffectiveCover
    (q : U ⥤ B) where
  sourceObjectFintype : Fintype U
  targetObjectFintype : Fintype B
  sourceHomFintype : ∀ X Y : U, Fintype (X ⟶ Y)
  targetHomFintype : ∀ X Y : B, Fintype (X ⟶ Y)
  objectSurjective : Function.Surjective q.obj
  outgoingLift :
    ∀ (u : U) (b : B) (f : q.obj u ⟶ b),
      Unique (OutgoingLift q f)
  incomingLift :
    ∀ (u : U) (b : B) (f : b ⟶ q.obj u),
      Unique (IncomingLift q f)

namespace SelectedFiniteEffectiveCover

variable {q : U ⥤ B} (cover : SelectedFiniteEffectiveCover q)

/-- The selected outgoing lift carried by the unique-lift datum. -/
def selectedOutgoingLift
    (u : U) (b : B) (f : q.obj u ⟶ b) :
    OutgoingLift q f :=
  (cover.outgoingLift u b f).default

/-- Every outgoing lift is the selected one. -/
theorem outgoingLift_eq_selected
    (u : U) (b : B) (f : q.obj u ⟶ b)
    (lift : OutgoingLift q f) :
    lift = cover.selectedOutgoingLift u b f :=
  (cover.outgoingLift u b f).uniq lift

/-- The selected incoming lift carried by the retained unique-lift datum. -/
def selectedIncomingLift
    (u : U) (b : B) (f : b ⟶ q.obj u) :
    IncomingLift q f :=
  (cover.incomingLift u b f).default

/-- Every incoming lift is the selected one. -/
theorem incomingLift_eq_selected
    (u : U) (b : B) (f : b ⟶ q.obj u)
    (lift : IncomingLift q f) :
    lift = cover.selectedIncomingLift u b f :=
  (cover.incomingLift u b f).uniq lift

end SelectedFiniteEffectiveCover

/-! ## The full Mathlib Čech nerve -/

/-- The cover functor regarded as an arrow in the category of small
categories. -/
def coverArrow (q : U ⥤ B) : Arrow Cat.{u, u} :=
  Arrow.mk q.toCatHom

/-- The full, all-degree Mathlib Čech nerve of `q.toCatHom`. -/
def cechNerve (q : U ⥤ B) : SimplicialObject Cat.{u, u} :=
  (coverArrow q).cechNerve

/-- The full augmented Mathlib Čech nerve of `q.toCatHom`. -/
def augmentedCechNerve (q : U ⥤ B) :
    SimplicialObject.Augmented Cat.{u, u} :=
  (coverArrow q).augmentedCechNerve

/-! ## Explicit degree-zero, degree-one, and degree-two interface -/

/-- Degree `n` of the full Čech nerve. -/
abbrev cechDegree (q : U ⥤ B) (n : ℕ) : Cat.{u, u} :=
  (cechNerve q).obj (Opposite.op ⦋n⦌)

/-- The degree-zero Čech object. -/
abbrev degreeZero (q : U ⥤ B) : Cat.{u, u} :=
  cechDegree q 0

/-- The degree-one, or pair-overlap, Čech object. -/
abbrev degreeOne (q : U ⥤ B) : Cat.{u, u} :=
  cechDegree q 1

/-- The degree-two, or triple-overlap, Čech object. -/
abbrev degreeTwo (q : U ⥤ B) : Cat.{u, u} :=
  cechDegree q 2

/-- The `i`th wide-pullback projection in degree `n`, directly to the
source groupoid. -/
def degreeProjection
    (q : U ⥤ B) (n : ℕ) (i : Fin (n + 1)) :
    cechDegree q n ⟶ Cat.of U :=
  WidePullback.π _ i

/-- The degree-zero augmentation to the base groupoid. -/
def degreeZeroAugmentation (q : U ⥤ B) :
    degreeZero q ⟶ Cat.of B :=
  (augmentedCechNerve q).hom.app (Opposite.op ⦋0⦌)

/-- The left endpoint of a pair overlap (`δ 1`). -/
def pairLeft (q : U ⥤ B) :
    degreeOne q ⟶ degreeZero q :=
  (cechNerve q).δ (1 : Fin 2)

/-- The right endpoint of a pair overlap (`δ 0`). -/
def pairRight (q : U ⥤ B) :
    degreeOne q ⟶ degreeZero q :=
  (cechNerve q).δ (0 : Fin 2)

/-- The diagonal pair obtained by repeating the unique degree-zero
coordinate (`σ 0`). -/
def diagonal (q : U ⥤ B) :
    degreeZero q ⟶ degreeOne q :=
  (cechNerve q).σ (0 : Fin 1)

/-- The `(1,2)` pair face of a triple overlap (`δ 0`). -/
def tripleFace12 (q : U ⥤ B) :
    degreeTwo q ⟶ degreeOne q :=
  (cechNerve q).δ (0 : Fin 3)

/-- The `(0,2)` pair face of a triple overlap (`δ 1`). -/
def tripleFace02 (q : U ⥤ B) :
    degreeTwo q ⟶ degreeOne q :=
  (cechNerve q).δ (1 : Fin 3)

/-- The `(0,1)` pair face of a triple overlap (`δ 2`). -/
def tripleFace01 (q : U ⥤ B) :
    degreeTwo q ⟶ degreeOne q :=
  (cechNerve q).δ (2 : Fin 3)

end VerificationKernel.Mechanics.Descent
