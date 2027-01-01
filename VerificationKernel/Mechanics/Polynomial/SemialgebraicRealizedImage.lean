import VerificationKernel.Mechanics.Polynomial.FutureAlgebra
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.ModelTheory.Algebra.Ring.Definability

/-!
# Guarded real-definable realized images

Assistant-level encoding of `FMF-LOCAL-020`.

The machine-level `D-SEMI` guard used here is finite-dimensional
first-order definability over the real ring with real parameters.  The frozen
identification of this guard with classical semialgebraicity is the external
Tarski--Seidenberg step; no quantifier-elimination theorem is claimed here.

An explicit finite basis presents the future quotient in finite real
coordinates.  The operational carrier remains the effective quotient
`CrystalState`.  In particular, no operation is transported through an
inverse of a realized-range map and no source representative is selected.

Canonicality means the terminal/coarsest universal property.  It does not
mean a canonical basis, a shortest coordinate list, or a shortest defining
formula.
-/

noncomputable section

universe uState

namespace VerificationKernel.Mechanics.Polynomial.Semialgebraic

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

local instance compatibleRealRing : FirstOrder.Ring.CompatibleRing ℝ :=
  FirstOrder.Ring.compatibleRingOfRing ℝ

/-! ## Finite-dimensional real-definable presentations -/

/-- Ring-definability with arbitrary real parameters.  A witnessing
first-order formula is finite, so only finitely many parameters occur in any
particular witness. -/
def RealDefinable {ι : Type*} (s : Set (ι → ℝ)) : Prop :=
  (Set.univ : Set ℝ).Definable FirstOrder.Language.ring s

/-- A finite-dimensional injective coordinate presentation whose realized
coordinate range is real-ring-definable. -/
structure RealDefinablePresentation (α : Type uState) where
  dimension : Nat
  coordinate : α → Fin dimension → ℝ
  coordinate_injective : Function.Injective coordinate
  definable_range : RealDefinable (Set.range coordinate)

/-- The full affine presentation of `ℝⁿ`. -/
def affinePresentation (n : Nat) :
    RealDefinablePresentation (Fin n → ℝ) where
  dimension := n
  coordinate := id
  coordinate_injective := Function.injective_id
  definable_range := by
    rw [Set.range_id]
    exact Set.definable_univ

/-- Coordinate graph of a map between finite presentations. -/
def coordinateGraph
    {α β : Type uState}
    (A : RealDefinablePresentation α)
    (B : RealDefinablePresentation β)
    (f : α → β) :
    Set ((Fin A.dimension ⊕ Fin B.dimension) → ℝ) :=
  Set.range fun x =>
    Sum.elim (A.coordinate x) (B.coordinate (f x))

/-- A map is guarded-real-definable when its coordinate graph is
ring-definable. -/
def RealDefinableMap
    {α β : Type uState}
    (A : RealDefinablePresentation α)
    (B : RealDefinablePresentation β)
    (f : α → β) : Prop :=
  RealDefinable (coordinateGraph A B f)

/-- Coordinate range of a map into a presented carrier. -/
def coordinateRange
    {α β : Type uState}
    (B : RealDefinablePresentation β)
    (f : α → β) :
    Set (Fin B.dimension → ℝ) :=
  Set.range fun x => B.coordinate (f x)

/-- A definable graph has definable output range by finite existential
projection. -/
theorem RealDefinableMap.definable_coordinateRange
    {α β : Type uState}
    {A : RealDefinablePresentation α}
    {B : RealDefinablePresentation β}
    {f : α → β}
    (hf : RealDefinableMap A B f) :
    RealDefinable (coordinateRange B f) := by
  have hproject :
      RealDefinable
        ((fun v :
            (Fin A.dimension ⊕ Fin B.dimension) → ℝ =>
              v ∘ Sum.inr) '' coordinateGraph A B f) :=
    hf.image_comp Sum.inr
  convert hproject using 1
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact
      ⟨Sum.elim (A.coordinate x) (B.coordinate (f x)),
        ⟨⟨x, rfl⟩, rfl⟩⟩
  · intro hy
    change
      ∃ v, v ∈ coordinateGraph A B f ∧
        (fun w => w ∘ Sum.inr) v = y at hy
    obtain ⟨v, hvGraph, hvy⟩ := hy
    rcases hvGraph with ⟨x, hx⟩
    subst y
    rw [← hx]
    exact ⟨x, rfl⟩

/-- The realized paired output range of two maps with the same source. -/
def pairedCoordinateRange
    {α β γ : Type uState}
    (B : RealDefinablePresentation β)
    (C : RealDefinablePresentation γ)
    (f : α → β)
    (g : α → γ) :
    Set ((Fin B.dimension ⊕ Fin C.dimension) → ℝ) :=
  Set.range fun x =>
    Sum.elim (B.coordinate (f x)) (C.coordinate (g x))

/-- Two definable maps with a common injectively presented source have a
definable paired output range. -/
theorem RealDefinableMap.definable_pairedCoordinateRange
    {α β γ : Type uState}
    {A : RealDefinablePresentation α}
    {B : RealDefinablePresentation β}
    {C : RealDefinablePresentation γ}
    {f : α → β}
    {g : α → γ}
    (hf : RealDefinableMap A B f)
    (hg : RealDefinableMap A C g) :
    RealDefinable (pairedCoordinateRange B C f g) := by
  let ab :
      (Fin A.dimension ⊕ Fin B.dimension) →
        (Fin A.dimension ⊕
          (Fin B.dimension ⊕ Fin C.dimension))
    | .inl i => .inl i
    | .inr j => .inr (.inl j)
  let ac :
      (Fin A.dimension ⊕ Fin C.dimension) →
        (Fin A.dimension ⊕
          (Fin B.dimension ⊕ Fin C.dimension))
    | .inl i => .inl i
    | .inr k => .inr (.inr k)
  let common :
      Set ((Fin A.dimension ⊕
        (Fin B.dimension ⊕ Fin C.dimension)) → ℝ) :=
    {v |
      v ∘ ab ∈ coordinateGraph A B f ∧
      v ∘ ac ∈ coordinateGraph A C g}
  have hcommon : RealDefinable common := by
    exact
      (hf.preimage_comp ab).inter
        (hg.preimage_comp ac)
  have hcommon_eq :
      common =
        Set.range (fun x =>
          Sum.elim (A.coordinate x)
            (Sum.elim (B.coordinate (f x))
              (C.coordinate (g x)))) := by
    ext v
    constructor
    · intro hv
      rcases hv.1 with ⟨x, hx⟩
      rcases hv.2 with ⟨y, hy⟩
      have hxy : x = y := by
        apply A.coordinate_injective
        funext i
        have hxi := congrFun hx (Sum.inl i)
        have hyi := congrFun hy (Sum.inl i)
        exact hxi.trans hyi.symm
      subst y
      refine ⟨x, ?_⟩
      funext q
      cases q with
      | inl i =>
          have hxi := congrFun hx (Sum.inl i)
          simpa [Function.comp_apply, ab] using hxi
      | inr q =>
          cases q with
          | inl j =>
              have hxj := congrFun hx (Sum.inr j)
              simpa [Function.comp_apply, ab] using hxj
          | inr k =>
              have hyk := congrFun hy (Sum.inr k)
              simpa [Function.comp_apply, ac] using hyk
    · rintro ⟨x, rfl⟩
      constructor
      · refine ⟨x, ?_⟩
        funext q
        cases q <;> rfl
      · refine ⟨x, ?_⟩
        funext q
        cases q <;> rfl
  have htriple :
      RealDefinable
        (Set.range (fun x =>
          Sum.elim (A.coordinate x)
            (Sum.elim (B.coordinate (f x))
              (C.coordinate (g x))))) := by
    rw [← hcommon_eq]
    exact hcommon
  have hproject :
      RealDefinable
        ((fun v :
            (Fin A.dimension ⊕
              (Fin B.dimension ⊕ Fin C.dimension)) → ℝ =>
              v ∘ Sum.inr) ''
          Set.range (fun x =>
            Sum.elim (A.coordinate x)
              (Sum.elim (B.coordinate (f x))
                (C.coordinate (g x))))) :=
    htriple.image_comp Sum.inr
  convert hproject using 1
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact
      ⟨Sum.elim (A.coordinate x)
          (Sum.elim (B.coordinate (f x))
            (C.coordinate (g x))),
        ⟨⟨x, rfl⟩, rfl⟩⟩
  · intro hv
    change
      ∃ w,
        w ∈
          Set.range (fun x =>
            Sum.elim (A.coordinate x)
              (Sum.elim (B.coordinate (f x))
                (C.coordinate (g x)))) ∧
        (fun q => q ∘ Sum.inr) w = v at hv
    obtain ⟨w, hwGraph, hwv⟩ := hv
    rcases hwGraph with ⟨x, hx⟩
    subst v
    rw [← hx]
    exact ⟨x, rfl⟩

/-! ## Explicit finite future coordinates -/

variable
    (P : PolynomialMechanics ℝ)
    (G : GeneratorRoster (totalDoctrine P))

/-- Evaluation of one future-module element at a source state. -/
def futureModuleEvaluation
    (x : P.State) :
    futureModule P G →ₗ[ℝ] ℝ where
  toFun f := ((f.1 : P.functionAlgebra) : P.State → ℝ) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite feature map supplied by an explicit basis of the future module. -/
def basisFeatureMap
    {r : Nat}
    (b : Module.Basis (Fin r) ℝ (futureModule P G))
    (x : P.State) :
    Fin r → ℝ :=
  fun i => futureModuleEvaluation P G x (b i)

/-- Equality of finite basis coordinates is exactly equality on the whole
future module. -/
theorem basisFeatureMap_eq_iff_moduleFiber
    {r : Nat}
    (b : Module.Basis (Fin r) ℝ (futureModule P G))
    (x y : P.State) :
    basisFeatureMap P G b x = basisFeatureMap P G b y ↔
      ModuleFiber P G x y := by
  constructor
  · intro h f
    have heval :
        futureModuleEvaluation P G x =
          futureModuleEvaluation P G y := by
      apply b.ext
      intro i
      exact congrFun h i
    exact LinearMap.congr_fun heval f
  · intro h
    funext i
    exact h (b i)

/-- The explicit finite feature map has exactly the complete-future
fibers. -/
theorem basisFeatureMap_eq_iff_futureEquivalent
    {r : Nat}
    (b : Module.Basis (Fin r) ℝ (futureModule P G))
    (x y : P.State) :
    basisFeatureMap P G b x = basisFeatureMap P G b y ↔
      FutureEquivalent (typedSystem P G) PUnit.unit x y := by
  rw [basisFeatureMap_eq_iff_moduleFiber,
    futureEquivalent_iff_moduleFiber]

/-- An explicit finite future basis together with the guarded
real-definability of its feature map.  Supplying the basis is intentional:
no basis is selected by choice. -/
structure FiniteDefinableFutureBasis
    (source : RealDefinablePresentation P.State) where
  rank : Nat
  basis : Module.Basis (Fin rank) ℝ (futureModule P G)
  feature_definable :
    RealDefinableMap source (affinePresentation rank)
      (basisFeatureMap P G basis)

/-! ## The effective quotient in finite realized coordinates -/

variable
    (source : RealDefinablePresentation P.State)

/-- The finite feature map descended directly through the complete-future
quotient.  This is a quotient lift, not transport through a range inverse. -/
def crystalBasisFeatureMap
    (F : FiniteDefinableFutureBasis P G source) :
    CrystalState (typedSystem P G) PUnit.unit →
      Fin F.rank → ℝ :=
  Quotient.lift
    (basisFeatureMap P G F.basis)
    (fun x y hxy =>
      (basisFeatureMap_eq_iff_futureEquivalent
        P G F.basis x y).2 hxy)

@[simp] theorem crystalBasisFeatureMap_factorization
    (F : FiniteDefinableFutureBasis P G source)
    (x : P.State) :
    crystalBasisFeatureMap P G source F
        (crystalQuotient (typedSystem P G) PUnit.unit x) =
      basisFeatureMap P G F.basis x :=
  rfl

/-- The quotient coordinate map is injective because its coordinates have
exactly the complete-future fibers. -/
theorem crystalBasisFeatureMap_injective
    (F : FiniteDefinableFutureBasis P G source) :
    Function.Injective
      (crystalBasisFeatureMap P G source F) := by
  intro q q' hqq'
  revert hqq'
  refine Quotient.inductionOn q ?_
  intro x
  refine Quotient.inductionOn q' ?_
  intro y hxy
  apply Quotient.sound
  exact
    (basisFeatureMap_eq_iff_futureEquivalent
      P G F.basis x y).1 hxy

/-- The quotient coordinate range is exactly the literal realized feature
image of the source carrier. -/
theorem crystalBasisFeatureMap_range_eq
    (F : FiniteDefinableFutureBasis P G source) :
    Set.range (crystalBasisFeatureMap P G source F) =
      Set.range (basisFeatureMap P G F.basis) := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    refine Quotient.inductionOn q ?_
    intro x
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact
      ⟨crystalQuotient (typedSystem P G) PUnit.unit x, rfl⟩

/-- The literal finite-basis realized feature image is guarded
real-definable. -/
theorem basisFeatureImage_definable
    (F : FiniteDefinableFutureBasis P G source) :
    RealDefinable
      (Set.range (basisFeatureMap P G F.basis)) := by
  have h :=
    F.feature_definable.definable_coordinateRange
  simpa [coordinateRange, affinePresentation] using h

/-- The canonical quotient equipped with its injective finite feature
coordinates.  Its realized coordinate set is exactly `Φ_G(X)`. -/
def crystalFeaturePresentation
    (F : FiniteDefinableFutureBasis P G source) :
    RealDefinablePresentation
      (CrystalState (typedSystem P G) PUnit.unit) where
  dimension := F.rank
  coordinate := crystalBasisFeatureMap P G source F
  coordinate_injective :=
    crystalBasisFeatureMap_injective P G source F
  definable_range := by
    rw [crystalBasisFeatureMap_range_eq P G source F]
    exact basisFeatureImage_definable P G source F

/-- The canonical quotient projection is definable in the exact finite
feature presentation. -/
theorem crystalProjection_definable
    (F : FiniteDefinableFutureBasis P G source) :
    RealDefinableMap source
      (crystalFeaturePresentation P G source F)
      (crystalQuotient (typedSystem P G) PUnit.unit) := by
  simpa [RealDefinableMap, coordinateGraph,
    crystalFeaturePresentation, affinePresentation] using
      F.feature_definable

/-! ## Guarded terminality -/

/-- An effective deterministic realized quotient together with a finite
real-definable presentation of its state map from the fixed source.

The target operations and observations are already part of the bundled
deterministic-system quotient.  The additional field is exactly the geometric
guard needed for morphisms in the realized definable category. -/
structure PresentedRealizedQuotient where
  quotient :
    DeterministicRealizedQuotient (typedSystem P G)
  presentation :
    RealDefinablePresentation
      (quotient.target.State PUnit.unit)
  projection_definable :
    RealDefinableMap source presentation
      (quotient.projection.toState PUnit.unit)

/-- The graph of the canonical terminal factor is the source image
`{(ψ(x), Φ_G(x)) | x ∈ X}`.  Finite existential projection therefore makes
the factor definable. -/
theorem realizedQuotientTerminalFactor_definable
    (F : FiniteDefinableFutureBasis P G source)
    (Z : PresentedRealizedQuotient P G source) :
    RealDefinableMap Z.presentation
      (crystalFeaturePresentation P G source F)
      ((realizedQuotientTerminalFactor Z.quotient).toState
        PUnit.unit) := by
  let ψ :
      P.State → Z.quotient.target.State PUnit.unit :=
    Z.quotient.projection.toState PUnit.unit
  let Φ : P.State → Fin F.rank → ℝ :=
    basisFeatureMap P G F.basis
  have hpair :
      RealDefinable
        (pairedCoordinateRange Z.presentation
          (affinePresentation F.rank) ψ Φ) :=
    Z.projection_definable.definable_pairedCoordinateRange
      F.feature_definable
  have hgraph :
      coordinateGraph Z.presentation
          (crystalFeaturePresentation P G source F)
          ((realizedQuotientTerminalFactor Z.quotient).toState
            PUnit.unit) =
        pairedCoordinateRange Z.presentation
          (affinePresentation F.rank) ψ Φ := by
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      rcases Z.quotient.effective.surjective PUnit.unit z with
        ⟨x, rfl⟩
      refine ⟨x, ?_⟩
      funext q
      cases q with
      | inl i =>
          rfl
      | inr i =>
          change
            Φ x i =
              crystalBasisFeatureMap P G source F
                (realizedQuotientTerminalState Z.quotient
                  PUnit.unit (ψ x)) i
          rw [realizedQuotientTerminalState_projection]
          rfl
    · rintro ⟨x, rfl⟩
      refine ⟨ψ x, ?_⟩
      funext q
      cases q with
      | inl i =>
          rfl
      | inr i =>
          change
            crystalBasisFeatureMap P G source F
                (realizedQuotientTerminalState Z.quotient
                  PUnit.unit (ψ x)) i =
              Φ x i
          rw [realizedQuotientTerminalState_projection]
          rfl
  change
    RealDefinable
      (coordinateGraph Z.presentation
        (crystalFeaturePresentation P G source F)
        ((realizedQuotientTerminalFactor Z.quotient).toState
          PUnit.unit))
  rw [hgraph]
  change
    RealDefinable
      (pairedCoordinateRange Z.presentation
        (affinePresentation F.rank) ψ Φ)
  exact hpair

/-- Guarded terminal/coarsest realized-image theorem.

For every effective deterministic realized quotient with a finite
real-definable source projection, the already-canonical terminal factor is
real-definable in the finite feature presentation, commutes with the source
projection, and is unique. -/
theorem crystalFeature_terminal_presentedQuotient
    (F : FiniteDefinableFutureBasis P G source)
    (Z : PresentedRealizedQuotient P G source) :
    ∃ h : Hom Z.quotient.target
        (crystalSystem (typedSystem P G)),
      RealDefinableMap Z.presentation
          (crystalFeaturePresentation P G source F)
          (h.toState PUnit.unit) ∧
      Hom.comp h Z.quotient.projection =
          crystalProjection (typedSystem P G) ∧
      ∀ h' : Hom Z.quotient.target
          (crystalSystem (typedSystem P G)),
        Hom.comp h' Z.quotient.projection =
            crystalProjection (typedSystem P G) →
          h' = h := by
  refine
    ⟨realizedQuotientTerminalFactor Z.quotient,
      realizedQuotientTerminalFactor_definable
        P G source F Z,
      realizedQuotientTerminalFactor_comp Z.quotient, ?_⟩
  intro h' hh'
  exact
    realizedQuotientTerminalFactor_unique
      Z.quotient h' hh'

end VerificationKernel.Mechanics.Polynomial.Semialgebraic
