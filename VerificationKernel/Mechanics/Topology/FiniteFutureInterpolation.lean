import VerificationKernel.Mechanics.Topology.CompleteBoundedFutureLaw.GrammarAndFutureClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Exact interpolation on finite realized future profiles

Different real-valued algebra characters can be separated by an affine
rescaling of any observable on which they disagree. Products of these
pairwise separators interpolate every function on a finite set of characters.
For the bounded-future grammar this gives exact future polynomials on a
finite realized profile image, even if the space of raw states is infinite.
-/

noncomputable section

open scoped BigOperators

namespace VerificationKernel.Mechanics.Topology.FiniteFutureInterpolation

/-- Finite real-valued characters admit exact interpolation inside the
original algebra. This includes the empty set of characters. -/
theorem interpolate_finite_characters {P A : Type*} [Fintype P] [CommRing A] [Algebra ℝ A]
    (e : P → A →ₐ[ℝ] ℝ) (hinj : Function.Injective e) (v : P → ℝ) :
    ∃ a : A, ∀ x, e x a = v x := by
  classical
  have factor (p q : P) : ∃ a : A, e p a = 1 ∧ (q ≠ p → e q a = 0) := by
    by_cases h : q = p
    · exact ⟨1, map_one _, fun hne => (hne h).elim⟩
    obtain ⟨a, ha⟩ : ∃ a : A, e p a ≠ e q a := by
      by_contra! hagree
      exact h (hinj (AlgHom.ext fun a => (hagree a).symm))
    refine ⟨algebraMap ℝ A ((e p a - e q a)⁻¹) * (a - algebraMap ℝ A (e q a)), ?_, ?_⟩
    · simp [sub_ne_zero.mpr ha]
    · simp
  choose a hone hzero using factor
  refine ⟨∑ p, algebraMap ℝ A (v p) * ∏ q, a p q, fun x => ?_⟩
  simp only [map_sum, map_mul, map_prod, AlgHom.commutes, Algebra.algebraMap_self_apply]
  rw [Finset.sum_eq_single x]
  · simp [hone]
  · intro p _ hpx
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (hzero p x hpx.symm), mul_zero]
  · simp

open VerificationKernel.Mechanics.Topology.CompleteBoundedFutureLaw

variable (G : TotalTypedGrammar) (O : BoundedRealOutputs G) (c : G.Color)

/-- The profile of literal word-output observations realized by one state. -/
def futureProfile (x : G.State c) (a : FutureAtom G O c) : ℝ :=
  futureAtomFunction G O a (discretize x)

private theorem raw_respects_profiles
    (f : rawFutureAlgebra G O c) {x y : G.State c}
    (hxy : futureProfile G O c x = futureProfile G O c y) :
    f.1 (discretize x) = f.1 (discretize y) := by
  obtain ⟨p, hp⟩ := rawFutureAlgebra_has_polynomial G O f.2
  rw [← hp]
  clear hp
  induction p with
  | constant r => simp [BoundedContinuousFunction.algebraMap_apply]
  | atom a => exact congrFun hxy a
  | add p q hp hq => exact congrArg₂ (· + ·) hp hq
  | mul p q hp hq => exact congrArg₂ (· * ·) hp hq

private def evalRaw (x : G.State c) : rawFutureAlgebra G O c →ₐ[ℝ] ℝ where
  toFun f := f.1 (discretize x)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' r := by simp [BoundedContinuousFunction.algebraMap_apply]

/-- The realized profiles, with repeated states identified. -/
abbrev Profiles := Set.range (futureProfile G O c)

private def representative (p : Profiles G O c) : G.State c := Classical.choose p.property

private theorem profile_representative (p : Profiles G O c) :
    futureProfile G O c (representative G O c p) = p.val := Classical.choose_spec p.property

/-- Evaluation at a realized profile is a real character of the raw algebra. -/
def profileCharacter (p : Profiles G O c) : rawFutureAlgebra G O c →ₐ[ℝ] ℝ :=
  evalRaw G O c (representative G O c p)

theorem profileCharacter_at_state (x : G.State c) (f : rawFutureAlgebra G O c) :
    profileCharacter G O c ⟨futureProfile G O c x, x, rfl⟩ f = f.1 (discretize x) :=
  raw_respects_profiles G O c f (profile_representative G O c _)

/-- Distinct profiles define distinct characters already on the original future atoms. -/
theorem profileCharacter_injective : Function.Injective (profileCharacter G O c) := by
  intro p q h
  apply Subtype.ext
  rw [← profile_representative G O c p, ← profile_representative G O c q]
  funext a
  let atom : rawFutureAlgebra G O c := ⟨futureAtomFunction G O a, Algebra.subset_adjoin ⟨a, rfl⟩⟩
  exact congrArg (fun k : rawFutureAlgebra G O c →ₐ[ℝ] ℝ => k atom) h

/-- Every real class function on finite realized future profiles is exactly
the evaluation of a future polynomial, with no boundedness assumption on
the given function and no finiteness assumption on the raw states. -/
theorem exists_future_polynomial_of_finite_profiles
    (hfinite : (Set.range (futureProfile G O c)).Finite)
    (v : G.State c → ℝ)
    (hclass : ∀ x y, futureProfile G O c x = futureProfile G O c y → v x = v y) :
    ∃ p : FuturePolynomial G O c, ∀ x, FuturePolynomial.eval G O p (discretize x) = v x := by
  classical
  letI : Fintype (Profiles G O c) := hfinite.fintype
  obtain ⟨f, hf⟩ := interpolate_finite_characters
    (P := Profiles G O c) (A := rawFutureAlgebra G O c)
    (profileCharacter G O c) (profileCharacter_injective G O c) (fun p => v (representative G O c p))
  obtain ⟨poly, hpoly⟩ := rawFutureAlgebra_has_polynomial G O f.2
  refine ⟨poly, fun x => ?_⟩
  let p : Profiles G O c := ⟨futureProfile G O c x, x, rfl⟩
  rw [hpoly, ← profileCharacter_at_state G O c x f]
  exact (hf p).trans (hclass _ _ (profile_representative G O c p))

/-- At finite realized profile image the raw bounded-future algebra is
already closed for the uniform norm. -/
theorem raw_eq_completed_of_finite_profiles
    (hfinite : (Set.range (futureProfile G O c)).Finite) :
    rawFutureAlgebra G O c = completedFutureAlgebra G O c := by
  apply le_antisymm (rawFutureAlgebra G O c).le_topologicalClosure
  intro f hf
  have hclass (x y : G.State c) (hxy : futureProfile G O c x = futureProfile G O c y) :
      f (discretize x) = f (discretize y) := by
    let E := {g : BoundedContinuousFunction (WithDiscreteTopology (G.State c)) ℝ |
      g (discretize x) = g (discretize y)}
    have hclosed : IsClosed E :=
      isClosed_eq (continuous_eval_const _) (continuous_eval_const _)
    apply closure_minimal (t := E) _ hclosed hf
    exact fun g hg => raw_respects_profiles G O c ⟨g, hg⟩ hxy
  obtain ⟨p, hp⟩ := exists_future_polynomial_of_finite_profiles G O c hfinite
    (fun x => f (discretize x)) hclass
  have hpf : FuturePolynomial.eval G O p = f :=
    BoundedContinuousFunction.ext fun x => hp (undiscretize x)
  rw [← hpf]
  exact futurePolynomial_mem_raw G O p

/-- On a finite profile image, joint evaluation identifies the raw algebra with
the *entire* direct product of one copy of the reals per realized profile. -/
def rawProfileAlgebraEquiv (h : (Profiles G O c).Finite) :
    rawFutureAlgebra G O c ≃ₐ[ℝ] (Profiles G O c → ℝ) := by
  classical
  letI : Fintype (Profiles G O c) := h.fintype
  let joint : rawFutureAlgebra G O c →ₐ[ℝ] (Profiles G O c → ℝ) := AlgHom.pi (profileCharacter G O c)
  apply AlgEquiv.ofBijective joint
  constructor
  · intro f g hfg
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro x
    let y := undiscretize x
    exact (profileCharacter_at_state G O c y f).symm.trans
      ((congrFun hfg ⟨futureProfile G O c y, y, rfl⟩).trans (profileCharacter_at_state G O c y g))
  · intro v
    obtain ⟨f, hf⟩ := interpolate_finite_characters (P := Profiles G O c) (A := rawFutureAlgebra G O c)
      (profileCharacter G O c) (profileCharacter_injective G O c) v
    exact ⟨f, funext hf⟩

/-- Finite-dimensionality of the raw algebra is equivalent to finiteness of the
realized profile image. The converse uses independence of algebra characters. -/
theorem finite_profiles_iff_finite_raw :
    (Profiles G O c).Finite ↔ Module.Finite ℝ (rawFutureAlgebra G O c) := by
  constructor
  · intro h
    letI : Fintype (Profiles G O c) := h.fintype
    let e := (rawProfileAlgebraEquiv G O c h).symm
    exact Module.Finite.of_surjective e.toLinearEquiv.toLinearMap e.surjective
  · intro h
    letI := h
    letI : Module.Free ℝ (rawFutureAlgebra G O c) := Module.Free.of_divisionRing ℝ (rawFutureAlgebra G O c)
    letI : Finite (rawFutureAlgebra G O c →ₐ[ℝ] ℝ) := Finite.algHom ℝ (rawFutureAlgebra G O c) ℝ
    exact Set.finite_coe_iff.mp (Finite.of_injective _ (profileCharacter_injective G O c))

/-- The real vector-space dimension is exactly the number of distinct realized
profiles. A single scalar observation may generate many dimensions through powers. -/
theorem raw_finrank_eq_profile_card (h : (Profiles G O c).Finite) :
    Module.finrank ℝ (rawFutureAlgebra G O c) = Nat.card (Profiles G O c) := by
  letI : Fintype (Profiles G O c) := h.fintype
  rw [(rawProfileAlgebraEquiv G O c h).toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- Every real character is evaluation at a unique realized profile in the
finite case. In particular the character space acquires no extra points. -/
theorem profileCharacter_bijective (h : (Profiles G O c).Finite) :
    Function.Bijective (profileCharacter G O c) := by
  letI := (finite_profiles_iff_finite_raw G O c).mp h
  letI : Module.Free ℝ (rawFutureAlgebra G O c) := Module.Free.of_divisionRing ℝ (rawFutureAlgebra G O c)
  letI : Finite (rawFutureAlgebra G O c →ₐ[ℝ] ℝ) := Finite.algHom ℝ (rawFutureAlgebra G O c) ℝ
  have hinj := profileCharacter_injective G O c
  apply (Nat.bijective_iff_injective_and_card _).2
  refine ⟨hinj, le_antisymm (Nat.card_le_card_of_injective _ hinj) ?_⟩
  rw [← raw_finrank_eq_profile_card G O c h]
  exact card_algHom_le_finrank ℝ (rawFutureAlgebra G O c) ℝ

end VerificationKernel.Mechanics.Topology.FiniteFutureInterpolation
