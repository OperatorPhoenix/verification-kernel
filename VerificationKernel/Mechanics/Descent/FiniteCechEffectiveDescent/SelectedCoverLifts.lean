import VerificationKernel.Mechanics.Descent.FiniteCechEffectiveDescent.GlobalRestriction

/-!
# Selected cover lifts and selected-point naturality

Constructs chosen cover representatives (`selectedObject`), unique outgoing arrow lifts
(`selectedBaseLift`, `identityBaseLift`, `continuedBaseLift`, `compositeBaseLiftCandidate`),
their strict degree-zero/one/two presentations, and the selected-point overlap naturality and
triple cocycle equations.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B]

namespace SelectedFiniteEffectiveCover

variable {q : U ⥤ B} (cover : SelectedFiniteEffectiveCover q)

/-- One selected cover object over each base object. -/
def selectedObject (b : B) : U := (cover.objectSurjective b).choose

/-- The selected object's exact base equality. -/
theorem map_selectedObject (b : B) : q.obj (cover.selectedObject b) = b :=
  (cover.objectSurjective b).choose_spec

/-- The selected outgoing lift of a base arrow starting at `selectedObject source`. -/
def selectedBaseLift {source target : B} (f : source ⟶ target) :
    OutgoingLift q (eqToHom (cover.map_selectedObject source) ≫ f) :=
  cover.selectedOutgoingLift (cover.selectedObject source) target
    (eqToHom (cover.map_selectedObject source) ≫ f)

/-- The literal identity lift at a selected cover object. -/
def identityBaseLift (b : B) :
    OutgoingLift q (eqToHom (cover.map_selectedObject b) ≫ 𝟙 b) where
  target := cover.selectedObject b
  target_eq := cover.map_selectedObject b
  hom := 𝟙 _
  map_hom := by simp

/-- Unique-lift normalization identifies `selectedBaseLift (𝟙 b)` with `identityBaseLift b`. -/
theorem selectedBaseLift_id (b : B) :
    cover.selectedBaseLift (𝟙 b) = cover.identityBaseLift b :=
  (cover.outgoingLift_eq_selected (cover.selectedObject b) b
    (eqToHom (cover.map_selectedObject b) ≫ 𝟙 b) (cover.identityBaseLift b)).symm

/-- Continue a selected lift of `f` by lifting `g` from its actual target. -/
def continuedBaseLift {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    OutgoingLift q (eqToHom (cover.selectedBaseLift f).target_eq ≫ g) :=
  cover.selectedOutgoingLift (cover.selectedBaseLift f).target c
    (eqToHom (cover.selectedBaseLift f).target_eq ≫ g)

/-- Composite of `selectedBaseLift f` and `continuedBaseLift f g` packaged as a lift of `f ≫ g`. -/
def compositeBaseLiftCandidate {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    OutgoingLift q (eqToHom (cover.map_selectedObject a) ≫ (f ≫ g)) where
  target := (cover.continuedBaseLift f g).target
  target_eq := (cover.continuedBaseLift f g).target_eq
  hom := (cover.selectedBaseLift f).hom ≫ (cover.continuedBaseLift f g).hom
  map_hom := by
    rw [q.map_comp, Category.assoc, (cover.continuedBaseLift f g).map_hom, ← Category.assoc,
      (cover.selectedBaseLift f).map_hom]
    simp only [Category.assoc]

/-- Unique outgoing lifting identifies the composite candidate with `selectedBaseLift (f ≫ g)`. -/
theorem compositeBaseLiftCandidate_eq_selected {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    cover.compositeBaseLiftCandidate f g = cover.selectedBaseLift (f ≫ g) :=
  cover.outgoingLift_eq_selected (cover.selectedObject a) c
    (eqToHom (cover.map_selectedObject a) ≫ (f ≫ g)) (cover.compositeBaseLiftCandidate f g)

/-- The selected strict degree-zero chart over one base object. -/
abbrev selectedConcreteZero (b : B) : ConcreteDegreeZero q :=
  concreteZero q b (cover.selectedObject b) (cover.map_selectedObject b)

/-- The actual target chart of a supplied lift out of `selectedConcreteZero source`. -/
abbrev liftTargetZero {source target : B} (f : source ⟶ target)
    (lift : OutgoingLift q (eqToHom (cover.map_selectedObject source) ≫ f)) :
    ConcreteDegreeZero q :=
  concreteZero q target lift.target lift.target_eq

/-- Concrete overlap comparing a lift target with the separately selected target chart. -/
abbrev liftPair {source target : B} (f : source ⟶ target)
    (lift : OutgoingLift q (eqToHom (cover.map_selectedObject source) ≫ f)) :
    ConcreteDegreeOne q :=
  concretePair q target lift.target lift.target_eq
    (cover.selectedObject target) (cover.map_selectedObject target)

/-- The actual target chart of `selectedBaseLift f`. -/
abbrev selectedLiftTargetZero {source target : B} (f : source ⟶ target) : ConcreteDegreeZero q :=
  cover.liftTargetZero f (cover.selectedBaseLift f)

/-- The concrete overlap associated to `selectedBaseLift f`. -/
abbrev selectedLiftPair {source target : B} (f : source ⟶ target) : ConcreteDegreeOne q :=
  cover.liftPair f (cover.selectedBaseLift f)

@[simp] theorem liftPair_left {source target : B} (f : source ⟶ target)
    (lift : OutgoingLift q (eqToHom (cover.map_selectedObject source) ≫ f)) :
    (concretePairLeft q).obj (cover.liftPair f lift) = cover.liftTargetZero f lift := rfl

@[simp] theorem liftPair_right {source target : B} (f : source ⟶ target)
    (lift : OutgoingLift q (eqToHom (cover.map_selectedObject source) ≫ f)) :
    (concretePairRight q).obj (cover.liftPair f lift) = cover.selectedConcreteZero target := rfl

@[simp] theorem selectedLiftPair_left {source target : B} (f : source ⟶ target) :
    (concretePairLeft q).obj (cover.selectedLiftPair f) = cover.selectedLiftTargetZero f := rfl

@[simp] theorem selectedLiftPair_right {source target : B} (f : source ⟶ target) :
    (concretePairRight q).obj (cover.selectedLiftPair f) = cover.selectedConcreteZero target := rfl

/-- The overlap from `selectedConcreteZero x.base` to an arbitrary degree-zero chart `x`. -/
def selectedPointPair (x : ConcreteDegreeZero q) : ConcreteDegreeOne q :=
  concretePair q x.base (cover.selectedObject x.base) (cover.map_selectedObject x.base)
    (x.coordinate (0 : Fin 1)) (x.coordinate_eq (0 : Fin 1))

@[simp] theorem selectedPointPair_left (x : ConcreteDegreeZero q) :
    (concretePairLeft q).obj (cover.selectedPointPair x) = cover.selectedConcreteZero x.base := rfl

@[simp] theorem selectedPointPair_right (x : ConcreteDegreeZero q) :
    (concretePairRight q).obj (cover.selectedPointPair x) = x :=
  concreteCechDegree_ext _ _ rfl fun i => by fin_cases i; rfl

/-- Equality of upstairs objects induced by the degree-zero single-coordinate eta law. -/
theorem selectedPointRightObjectEq {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) (x : ConcreteDegreeZero q) :
    descent.upstairs.obj ((concretePairRight q).obj (cover.selectedPointPair x)) =
      descent.upstairs.obj x := by
  have h := congrArg
    (fun y : ConcreteDegreeZero q =>
      (⟨y, descent.upstairs.obj y⟩ :
        Σ z : ConcreteDegreeZero q, (ConcreteDegreeTransport q E 0).Fiber z))
    (cover.selectedPointPair_right x)
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- The descent overlap from the selected chart to an arbitrary degree-zero chart `x`. -/
def selectedPointOverlap {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) (x : ConcreteDegreeZero q) :
    descent.upstairs.obj (cover.selectedConcreteZero x.base) ≅ descent.upstairs.obj x :=
  descent.overlap (cover.selectedPointPair x) ≪≫ eqToIso (cover.selectedPointRightObjectEq descent x)

/-- A supplied lift packaged as a morphism between strict degree-zero charts. -/
abbrev liftZeroHom {source target : B} (f : source ⟶ target)
    (lift : OutgoingLift q (eqToHom (cover.map_selectedObject source) ≫ f)) :
    cover.selectedConcreteZero source ⟶ cover.liftTargetZero f lift where
  base := f
  coordinate := fun _ => lift.hom
  commutes _ := lift.map_hom

/-- The selected lifted arrow as a strict degree-zero chart morphism. -/
abbrev selectedLiftZeroHom {source target : B} (f : source ⟶ target) :
    cover.selectedConcreteZero source ⟶ cover.selectedLiftTargetZero f :=
  cover.liftZeroHom f (cover.selectedBaseLift f)

/-- Target pair comparing `selectedBaseLift h.base` with an arbitrary degree-zero chart arrow `h`. -/
abbrev selectedPointNaturalityTargetPair {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    ConcreteDegreeOne q :=
  concretePair q y.base (cover.selectedBaseLift h.base).target
    (cover.selectedBaseLift h.base).target_eq
    (y.coordinate (0 : Fin 1)) (y.coordinate_eq (0 : Fin 1))

@[simp] theorem selectedPointNaturalityTargetPair_left {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    (concretePairLeft q).obj (cover.selectedPointNaturalityTargetPair h) =
      cover.selectedLiftTargetZero h.base := rfl

@[simp] theorem selectedPointNaturalityTargetPair_right {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    (concretePairRight q).obj (cover.selectedPointNaturalityTargetPair h) = y :=
  concreteCechDegree_ext _ _ rfl fun i => by fin_cases i; rfl

/-- Pair morphism carrying the selected-point overlap along an arbitrary chart arrow `h`. -/
abbrev selectedPointNaturalityPairHom {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    cover.selectedPointPair x ⟶ cover.selectedPointNaturalityTargetPair h where
  base := h.base
  coordinate i := Fin.cases (cover.selectedBaseLift h.base).hom (fun _ => h.coordinate (0 : Fin 1)) i
  commutes i := by
    fin_cases i
    · exact (cover.selectedBaseLift h.base).map_hom
    · exact h.commutes (0 : Fin 1)

@[simp] theorem selectedPointNaturalityPairHom_left {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    (concretePairLeft q).map (cover.selectedPointNaturalityPairHom h) =
      cover.selectedLiftZeroHom h.base :=
  ConcreteCechDegree.Hom.ext _ _ rfl fun _ => rfl

/-- Triple `(lift target, selected target, arbitrary target)` governing selected-point cocycle. -/
abbrev selectedPointCocycleTriple {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    ConcreteDegreeTwo q :=
  concreteTriple q y.base (cover.selectedBaseLift h.base).target
    (cover.selectedBaseLift h.base).target_eq
    (cover.selectedObject y.base) (cover.map_selectedObject y.base)
    (y.coordinate (0 : Fin 1)) (y.coordinate_eq (0 : Fin 1))

@[simp] theorem selectedPointCocycleTriple_face01 {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    (concreteTripleFace01 q).obj (cover.selectedPointCocycleTriple h) =
      cover.selectedLiftPair h.base := rfl

@[simp] theorem selectedPointCocycleTriple_face12 {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    (concreteTripleFace12 q).obj (cover.selectedPointCocycleTriple h) =
      cover.selectedPointPair y := rfl

@[simp] theorem selectedPointCocycleTriple_face02 {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    (concreteTripleFace02 q).obj (cover.selectedPointCocycleTriple h) =
      cover.selectedPointNaturalityTargetPair h := rfl

/-- Overlap naturality on the selected-point pair morphism. -/
theorem overlap_naturality_selectedPoint {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    (E.transport h.base).map (descent.overlap (cover.selectedPointNaturalityTargetPair h)).hom ≫
        (descent.upstairs.comparison
          ((concretePairRight q).map (cover.selectedPointNaturalityPairHom h))).hom =
      (descent.upstairs.comparison (cover.selectedLiftZeroHom h.base)).hom ≫
        (descent.overlap (cover.selectedPointPair x)).hom := by
  have nat := descent.overlap_naturality (cover.selectedPointNaturalityPairHom h)
  cases cover.selectedPointNaturalityPairHom_left h
  exact nat

/-- The selected-point triple cocycle. -/
theorem overlap_cocycle_selectedPoint {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    (descent.overlap (cover.selectedLiftPair h.base)).hom ≫
        (descent.overlap (cover.selectedPointPair y)).hom =
      (descent.overlap (cover.selectedPointNaturalityTargetPair h)).hom :=
  descent.triple_cocycle (cover.selectedPointCocycleTriple h)

end SelectedFiniteEffectiveCover

end VerificationKernel.Mechanics.Descent
