import VerificationKernel.Mechanics.Descent.FiniteCechEffectiveDescent.SelectedCoverLifts

/-!
# Overlap cocycle transport and composite lift geometry

Establishes selected-point compatibility cocycles and interchange, degree-zero eta transport of
comparison squares (`selectedPointComparison_transport`), identity-lift diagonal normalization,
and the composite-lift pair/triple structures (`compositeNaturalityPairHom`,
`compositeCocycleTriple`, `continuedLiftZeroHom`).
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B]

namespace SelectedFiniteEffectiveCover

variable {q : U ⥤ B} (cover : SelectedFiniteEffectiveCover q)

/-- Triple `(selected base point, left point, right point)` attached to an arbitrary overlap. -/
abbrev selectedPointCompatibilityTriple (pair : ConcreteDegreeOne q) : ConcreteDegreeTwo q :=
  concreteTriple q pair.base
    (cover.selectedObject pair.base) (cover.map_selectedObject pair.base)
    (pair.coordinate (0 : Fin 2)) (pair.coordinate_eq (0 : Fin 2))
    (pair.coordinate (1 : Fin 2)) (pair.coordinate_eq (1 : Fin 2))

@[simp] theorem selectedPointCompatibilityTriple_face01 (pair : ConcreteDegreeOne q) :
    (concreteTripleFace01 q).obj (cover.selectedPointCompatibilityTriple pair) =
      cover.selectedPointPair ((concretePairLeft q).obj pair) := rfl

@[simp] theorem selectedPointCompatibilityTriple_face12 (pair : ConcreteDegreeOne q) :
    (concreteTripleFace12 q).obj (cover.selectedPointCompatibilityTriple pair) = pair :=
  concreteCechDegree_ext _ _ rfl fun i => by fin_cases i <;> rfl

@[simp] theorem selectedPointCompatibilityTriple_face02 (pair : ConcreteDegreeOne q) :
    (concreteTripleFace02 q).obj (cover.selectedPointCompatibilityTriple pair) =
      cover.selectedPointPair ((concretePairRight q).obj pair) := rfl

/-- Cocycle triangle expressing compatibility of selected-point components with any overlap. -/
theorem overlap_cocycle_selectedPointCompatibility
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) (pair : ConcreteDegreeOne q) :
    (descent.overlap (cover.selectedPointPair ((concretePairLeft q).obj pair))).hom ≫
        (descent.overlap pair).hom =
      (descent.overlap (cover.selectedPointPair ((concretePairRight q).obj pair))).hom := by
  cases pair with
  | mk pairBase pairCoordinate pairCoordinateEq =>
      obtain ⟨l, r, rfl⟩ : ∃ l r : U, pairCoordinate = fun i => Fin.cases l (fun _ => r) i :=
        ⟨pairCoordinate 0, pairCoordinate 1, funext fun i => by fin_cases i <;> rfl⟩
      let np : ConcreteDegreeOne q :=
        { base := pairBase, coordinate := fun i => Fin.cases l (fun _ => r) i,
          coordinate_eq := pairCoordinateEq }
      have cocycle := descent.triple_cocycle (cover.selectedPointCompatibilityTriple np)
      cases cover.selectedPointCompatibilityTriple_face01 np
      cases cover.selectedPointCompatibilityTriple_face12 np
      cases cover.selectedPointCompatibilityTriple_face02 np
      exact cocycle

set_option backward.isDefEq.respectTransparency false in
/-- Naturality and the triple cocycle combine into the raw selected-point interchange. -/
theorem overlap_interchange_selectedPoint
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    (E.transport h.base).map (descent.overlap (cover.selectedPointPair y)).hom ≫
        (descent.upstairs.comparison
          ((concretePairRight q).map (cover.selectedPointNaturalityPairHom h))).hom =
      (E.transport h.base).map (descent.overlap (cover.selectedLiftPair h.base)).inv ≫
          (descent.upstairs.comparison (cover.selectedLiftZeroHom h.base)).hom ≫
            (descent.overlap (cover.selectedPointPair x)).hom := by
  apply (cancel_epi ((E.transport h.base).map (descent.overlap (cover.selectedLiftPair h.base)).hom)).1
  rw [← Category.assoc, ← Functor.map_comp, cover.overlap_cocycle_selectedPoint descent h,
    cover.overlap_naturality_selectedPoint descent h, ← Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id, (E.transport h.base).map_id, Category.id_comp]

/-- The literal right projection of the selected-point pair morphism. -/
abbrev selectedPointNaturalityRightHom {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    (concretePairRight q).obj (cover.selectedPointPair x) ⟶
      (concretePairRight q).obj (cover.selectedPointNaturalityTargetPair h) :=
  (concretePairRight q).map (cover.selectedPointNaturalityPairHom h)

set_option backward.isDefEq.respectTransparency false in
/-- Degree-zero eta equalities transport the raw right-projection comparison to `h`. -/
theorem selectedPointComparison_transport
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {x y : ConcreteDegreeZero q} (h : x ⟶ y) :
    (E.transport h.base).map (eqToHom (cover.selectedPointRightObjectEq descent y)) ≫
        (descent.upstairs.comparison h).hom =
      (descent.upstairs.comparison (cover.selectedPointNaturalityRightHom h)).hom ≫
        eqToHom (cover.selectedPointRightObjectEq descent x) := by
  rcases x with ⟨xBase, xCoord, xEq⟩
  rcases y with ⟨yBase, yCoord, yEq⟩
  obtain ⟨xp, rfl⟩ : ∃ xp : U, xCoord = fun _ => xp :=
    ⟨xCoord 0, funext fun i => by fin_cases i; rfl⟩
  obtain ⟨yp, rfl⟩ : ∃ yp : U, yCoord = fun _ => yp :=
    ⟨yCoord 0, funext fun i => by fin_cases i; rfl⟩
  rcases h with ⟨hBase, hCoord, hComm⟩
  obtain ⟨hp, rfl⟩ : ∃ hp : xp ⟶ yp, hCoord = fun _ => hp :=
    ⟨hCoord 0, funext fun i => by fin_cases i; rfl⟩
  simp [selectedPointNaturalityRightHom, selectedPointNaturalityPairHom,
    selectedPointNaturalityTargetPair, selectedPointPair]
  congr 1

@[simp] theorem selectedLiftTargetZero_id (b : B) :
    cover.selectedLiftTargetZero (𝟙 b) = cover.selectedConcreteZero b :=
  concreteCechDegree_ext _ _ rfl fun _ => congrArg OutgoingLift.target (cover.selectedBaseLift_id b)

@[simp] theorem selectedLiftPair_id (b : B) :
    cover.selectedLiftPair (𝟙 b) = (concreteDiagonal q).obj (cover.selectedConcreteZero b) :=
  concreteCechDegree_ext _ _ rfl fun i => by
    fin_cases i
    · exact congrArg OutgoingLift.target (cover.selectedBaseLift_id b)
    · rfl

/-- The overlap built from the literal identity lift is the concrete diagonal. -/
@[simp] theorem identityLiftPair (b : B) :
    cover.liftPair (𝟙 b) (cover.identityBaseLift b) =
      (concreteDiagonal q).obj (cover.selectedConcreteZero b) := rfl

/-- The literal identity lift induces the literal identity chart arrow. -/
@[simp] theorem identityLiftZeroHom (b : B) :
    cover.liftZeroHom (𝟙 b) (cover.identityBaseLift b) = 𝟙 (cover.selectedConcreteZero b) :=
  ConcreteCechDegree.Hom.ext _ _ rfl fun _ => rfl

/-- Target pair for overlap naturality in a composite `f ≫ g`. -/
abbrev compositeNaturalityTargetPair {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : ConcreteDegreeOne q :=
  concretePair q c
    (cover.continuedBaseLift f g).target (cover.continuedBaseLift f g).target_eq
    (cover.selectedBaseLift g).target (cover.selectedBaseLift g).target_eq

@[simp] theorem compositeNaturalityTargetPair_left {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (concretePairLeft q).obj (cover.compositeNaturalityTargetPair f g) =
      cover.liftTargetZero (f ≫ g) (cover.compositeBaseLiftCandidate f g) := rfl

@[simp] theorem compositeNaturalityTargetPair_right {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (concretePairRight q).obj (cover.compositeNaturalityTargetPair f g) =
      cover.selectedLiftTargetZero g := rfl

/-- Pair morphism carrying overlap naturality across the second arrow of a composite. -/
abbrev compositeNaturalityPairHom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    cover.selectedLiftPair f ⟶ cover.compositeNaturalityTargetPair f g where
  base := g
  coordinate i := Fin.cases (cover.continuedBaseLift f g).hom (fun _ => (cover.selectedBaseLift g).hom) i
  commutes i := by
    fin_cases i
    · exact (cover.continuedBaseLift f g).map_hom
    · exact (cover.selectedBaseLift g).map_hom

/-- Strict triple used in the gluing composition proof. -/
abbrev compositeCocycleTriple {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : ConcreteDegreeTwo q :=
  concreteTriple q c
    (cover.continuedBaseLift f g).target (cover.continuedBaseLift f g).target_eq
    (cover.selectedBaseLift g).target (cover.selectedBaseLift g).target_eq
    (cover.selectedObject c) (cover.map_selectedObject c)

@[simp] theorem compositeCocycleTriple_face01 {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (concreteTripleFace01 q).obj (cover.compositeCocycleTriple f g) =
      cover.compositeNaturalityTargetPair f g := rfl

@[simp] theorem compositeCocycleTriple_face12 {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (concreteTripleFace12 q).obj (cover.compositeCocycleTriple f g) =
      cover.selectedLiftPair g := rfl

@[simp] theorem compositeCocycleTriple_face02 {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (concreteTripleFace02 q).obj (cover.compositeCocycleTriple f g) =
      cover.liftPair (f ≫ g) (cover.compositeBaseLiftCandidate f g) := rfl

/-- The continued lift as a strict degree-zero chart morphism. -/
abbrev continuedLiftZeroHom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    cover.selectedLiftTargetZero f ⟶
      cover.liftTargetZero (f ≫ g) (cover.compositeBaseLiftCandidate f g) where
  base := g
  coordinate := fun _ => (cover.continuedBaseLift f g).hom
  commutes _ := (cover.continuedBaseLift f g).map_hom

/-- The two lifted chart arrows compose to the chart arrow of the composite lift candidate. -/
theorem selectedLiftZeroHom_comp_continued {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    cover.selectedLiftZeroHom f ≫ cover.continuedLiftZeroHom f g =
      cover.liftZeroHom (f ≫ g) (cover.compositeBaseLiftCandidate f g) :=
  ConcreteCechDegree.Hom.ext _ _ rfl fun _ => rfl

@[simp] theorem compositeNaturalityPairHom_left {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (concretePairLeft q).map (cover.compositeNaturalityPairHom f g) =
      cover.continuedLiftZeroHom f g :=
  ConcreteCechDegree.Hom.ext _ _ rfl fun _ => rfl

@[simp] theorem compositeNaturalityPairHom_right {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (concretePairRight q).map (cover.compositeNaturalityPairHom f g) =
      cover.selectedLiftZeroHom g :=
  ConcreteCechDegree.Hom.ext _ _ rfl fun _ => rfl

end SelectedFiniteEffectiveCover

end VerificationKernel.Mechanics.Descent
