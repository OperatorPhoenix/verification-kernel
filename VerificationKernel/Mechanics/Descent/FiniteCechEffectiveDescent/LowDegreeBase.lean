import VerificationKernel.Mechanics.Descent.CartesianSectionRestriction
import VerificationKernel.Mechanics.Descent.FiniteCechConcreteDegree

/-!
# Strict low-degree common-base Čech presentation

Coordinate-reindexing functors (`concreteCechReindex`, `concretePairLeft`, `concretePairRight`,
`concreteDiagonal`, `concreteCechSelectPair`, and the three triple faces) and explicit degree
`0, 1, 2` constructors retaining a literal common base object.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B]
  {q : U ⥤ B} {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}

/-- Reindex a concrete Čech tuple by selecting coordinates while retaining the common base. -/
abbrev concreteCechReindex (q : U ⥤ B) {sourceDegree targetDegree : ℕ}
    (coordinateMap : Fin (targetDegree + 1) → Fin (sourceDegree + 1)) :
    ConcreteCechDegree q sourceDegree ⥤ ConcreteCechDegree q targetDegree where
  obj X :=
    { base := X.base
      coordinate := fun i => X.coordinate (coordinateMap i)
      coordinate_eq := fun i => X.coordinate_eq (coordinateMap i) }
  map f :=
    { base := f.base
      coordinate := fun i => f.coordinate (coordinateMap i)
      commutes := fun i => f.commutes (coordinateMap i) }
  map_id _ := ConcreteCechDegree.Hom.ext _ _ rfl fun _ => rfl
  map_comp _ _ := ConcreteCechDegree.Hom.ext _ _ rfl fun _ => rfl

/-- Concrete degree zero. -/
abbrev ConcreteDegreeZero (q : U ⥤ B) := ConcreteCechDegree q 0

/-- Concrete pair overlap. -/
abbrev ConcreteDegreeOne (q : U ⥤ B) := ConcreteCechDegree q 1

/-- Concrete triple overlap. -/
abbrev ConcreteDegreeTwo (q : U ⥤ B) := ConcreteCechDegree q 2

/-- Extensionality for concrete Čech tuples. -/
theorem concreteCechDegree_ext {n : ℕ} (first second : ConcreteCechDegree q n)
    (base : first.base = second.base)
    (coordinate : ∀ i, first.coordinate i = second.coordinate i) :
    first = second := by
  cases first; cases second; dsimp at base coordinate
  subst base
  have h : _ = _ := funext coordinate
  subst h
  rfl

@[simp]
theorem concreteCechDegree_id_base (X : ConcreteCechDegree q n) :
    (𝟙 X : X ⟶ X).base = 𝟙 X.base := rfl

@[simp]
theorem concreteCechDegree_comp_base {X Y Z : ConcreteCechDegree q n}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).base = f.base ≫ g.base := rfl

/-- First projection from a concrete pair overlap. -/
abbrev concretePairLeft (q : U ⥤ B) : ConcreteDegreeOne q ⥤ ConcreteDegreeZero q where
  obj X := { base := X.base, coordinate := fun _ => X.coordinate 0, coordinate_eq := fun _ => X.coordinate_eq 0 }
  map f := { base := f.base, coordinate := fun _ => f.coordinate 0, commutes := fun _ => f.commutes 0 }
  map_id _ := ConcreteCechDegree.Hom.ext _ _ rfl fun _ => rfl
  map_comp _ _ := ConcreteCechDegree.Hom.ext _ _ rfl fun _ => rfl

/-- Second projection from a concrete pair overlap. -/
abbrev concretePairRight (q : U ⥤ B) : ConcreteDegreeOne q ⥤ ConcreteDegreeZero q where
  obj X := { base := X.base, coordinate := fun _ => X.coordinate 1, coordinate_eq := fun _ => X.coordinate_eq 1 }
  map f := { base := f.base, coordinate := fun _ => f.coordinate 1, commutes := fun _ => f.commutes 1 }
  map_id _ := ConcreteCechDegree.Hom.ext _ _ rfl fun _ => rfl
  map_comp _ _ := ConcreteCechDegree.Hom.ext _ _ rfl fun _ => rfl

/-- Diagonal from a concrete chart to its self-overlap. -/
def concreteDiagonal (q : U ⥤ B) : ConcreteDegreeZero q ⥤ ConcreteDegreeOne q where
  obj X :=
    { base := X.base
      coordinate := fun i => Fin.cases (X.coordinate 0) (fun _ => X.coordinate 0) i
      coordinate_eq := fun i => Fin.cases (X.coordinate_eq 0) (fun _ => X.coordinate_eq 0) i }
  map f :=
    { base := f.base
      coordinate := fun i => Fin.cases (f.coordinate 0) (fun _ => f.coordinate 0) i
      commutes := fun i => Fin.cases (f.commutes 0) (fun _ => f.commutes 0) i }
  map_id _ := ConcreteCechDegree.Hom.ext _ _ rfl fun i => by fin_cases i <;> rfl
  map_comp _ _ := ConcreteCechDegree.Hom.ext _ _ rfl fun i => by fin_cases i <;> rfl

/-- Select an ordered pair of coordinates while retaining the common base literally. -/
abbrev concreteCechSelectPair (q : U ⥤ B) {n : ℕ} (first second : Fin (n + 1)) :
    ConcreteCechDegree q n ⥤ ConcreteDegreeOne q where
  obj X :=
    { base := X.base
      coordinate := fun i => Fin.cases (X.coordinate first) (fun _ => X.coordinate second) i
      coordinate_eq := fun i => Fin.cases (X.coordinate_eq first) (fun _ => X.coordinate_eq second) i }
  map f :=
    { base := f.base
      coordinate := fun i => Fin.cases (f.coordinate first) (fun _ => f.coordinate second) i
      commutes := fun i => Fin.cases (f.commutes first) (fun _ => f.commutes second) i }
  map_id _ := ConcreteCechDegree.Hom.ext _ _ rfl fun i => by fin_cases i <;> rfl
  map_comp _ _ := ConcreteCechDegree.Hom.ext _ _ rfl fun i => by fin_cases i <;> rfl

/-- The `(0,1)` face of a concrete triple overlap. -/
abbrev concreteTripleFace01 (q : U ⥤ B) : ConcreteDegreeTwo q ⥤ ConcreteDegreeOne q :=
  concreteCechSelectPair q (0 : Fin 3) (1 : Fin 3)

/-- The `(1,2)` face of a concrete triple overlap. -/
abbrev concreteTripleFace12 (q : U ⥤ B) : ConcreteDegreeTwo q ⥤ ConcreteDegreeOne q :=
  concreteCechSelectPair q (1 : Fin 3) (2 : Fin 3)

/-- The `(0,2)` face of a concrete triple overlap. -/
abbrev concreteTripleFace02 (q : U ⥤ B) : ConcreteDegreeTwo q ⥤ ConcreteDegreeOne q :=
  concreteCechSelectPair q (0 : Fin 3) (2 : Fin 3)

@[simp] theorem concretePairLeft_comp_base :
    concretePairLeft q ⋙ ConcreteCechDegree.baseFunctor q 0 =
      ConcreteCechDegree.baseFunctor q 1 := rfl

@[simp] theorem concretePairRight_comp_base :
    concretePairRight q ⋙ ConcreteCechDegree.baseFunctor q 0 =
      ConcreteCechDegree.baseFunctor q 1 := rfl

@[simp] theorem concreteDiagonal_comp_base :
    concreteDiagonal q ⋙ ConcreteCechDegree.baseFunctor q 1 =
      ConcreteCechDegree.baseFunctor q 0 := rfl

@[simp] theorem concreteTripleFace01_comp_base :
    concreteTripleFace01 q ⋙ ConcreteCechDegree.baseFunctor q 1 =
      ConcreteCechDegree.baseFunctor q 2 := rfl

@[simp] theorem concreteTripleFace12_comp_base :
    concreteTripleFace12 q ⋙ ConcreteCechDegree.baseFunctor q 1 =
      ConcreteCechDegree.baseFunctor q 2 := rfl

@[simp] theorem concreteTripleFace02_comp_base :
    concreteTripleFace02 q ⋙ ConcreteCechDegree.baseFunctor q 1 =
      ConcreteCechDegree.baseFunctor q 2 := rfl

@[simp] theorem concreteTriple_source :
    concreteTripleFace02 q ⋙ concretePairLeft q =
      concreteTripleFace01 q ⋙ concretePairLeft q := rfl

@[simp] theorem concreteTriple_middle :
    concreteTripleFace01 q ⋙ concretePairRight q =
      concreteTripleFace12 q ⋙ concretePairLeft q := rfl

@[simp] theorem concreteTriple_target :
    concreteTripleFace12 q ⋙ concretePairRight q =
      concreteTripleFace02 q ⋙ concretePairRight q := rfl

/-- A concrete degree-zero chart with an explicitly named common base. -/
abbrev concreteZero (q : U ⥤ B) (b : B) (u : U) (hu : q.obj u = b) : ConcreteDegreeZero q where
  base := b
  coordinate := fun _ => u
  coordinate_eq := fun _ => hu

/-- A concrete pair with an explicitly named common base. -/
abbrev concretePair (q : U ⥤ B) (b : B)
    (u₀ : U) (hu₀ : q.obj u₀ = b) (u₁ : U) (hu₁ : q.obj u₁ = b) : ConcreteDegreeOne q where
  base := b
  coordinate := fun i => Fin.cases u₀ (fun _ => u₁) i
  coordinate_eq := fun i => Fin.cases hu₀ (fun _ => hu₁) i

/-- A concrete triple with an explicitly named common base. -/
abbrev concreteTriple (q : U ⥤ B) (b : B)
    (u₀ : U) (hu₀ : q.obj u₀ = b) (u₁ : U) (hu₁ : q.obj u₁ = b) (u₂ : U) (hu₂ : q.obj u₂ = b) :
    ConcreteDegreeTwo q where
  base := b
  coordinate := fun i => Fin.cases u₀ (fun j => Fin.cases u₁ (fun _ => u₂) j) i
  coordinate_eq := fun i => Fin.cases hu₀ (fun j => Fin.cases hu₁ (fun _ => hu₂) j) i

@[simp] theorem concretePair_left (b : B)
    (u₀ : U) (hu₀ : q.obj u₀ = b) (u₁ : U) (hu₁ : q.obj u₁ = b) :
    (concretePairLeft q).obj (concretePair q b u₀ hu₀ u₁ hu₁) = concreteZero q b u₀ hu₀ := rfl

@[simp] theorem concretePair_right (b : B)
    (u₀ : U) (hu₀ : q.obj u₀ = b) (u₁ : U) (hu₁ : q.obj u₁ = b) :
    (concretePairRight q).obj (concretePair q b u₀ hu₀ u₁ hu₁) = concreteZero q b u₁ hu₁ := rfl

@[simp] theorem concreteTriple_face01 (b : B)
    (u₀ : U) (hu₀ : q.obj u₀ = b) (u₁ : U) (hu₁ : q.obj u₁ = b) (u₂ : U) (hu₂ : q.obj u₂ = b) :
    (concreteTripleFace01 q).obj (concreteTriple q b u₀ hu₀ u₁ hu₁ u₂ hu₂) =
      concretePair q b u₀ hu₀ u₁ hu₁ :=
  concreteCechDegree_ext _ _ rfl fun i => by fin_cases i <;> rfl

@[simp] theorem concreteTriple_face12 (b : B)
    (u₀ : U) (hu₀ : q.obj u₀ = b) (u₁ : U) (hu₁ : q.obj u₁ = b) (u₂ : U) (hu₂ : q.obj u₂ = b) :
    (concreteTripleFace12 q).obj (concreteTriple q b u₀ hu₀ u₁ hu₁ u₂ hu₂) =
      concretePair q b u₁ hu₁ u₂ hu₂ := rfl

@[simp] theorem concreteTriple_face02 (b : B)
    (u₀ : U) (hu₀ : q.obj u₀ = b) (u₁ : U) (hu₁ : q.obj u₁ = b) (u₂ : U) (hu₂ : q.obj u₂ = b) :
    (concreteTripleFace02 q).obj (concreteTriple q b u₀ hu₀ u₁ hu₁ u₂ hu₂) =
      concretePair q b u₀ hu₀ u₂ hu₂ :=
  concreteCechDegree_ext _ _ rfl fun i => by fin_cases i <;> rfl

end VerificationKernel.Mechanics.Descent
