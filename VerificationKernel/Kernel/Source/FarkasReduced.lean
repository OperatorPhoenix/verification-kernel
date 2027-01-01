import VerificationKernel.Kernel.Source.CompleteRecords
import VerificationKernel.Kernel.Numerics.NativeAlgebra

/-! The reduced contract's EMPTY certificate (Plan 3, PLAN_3R S-C4.3; lane P3F, 2026-11-22). An ASSEMBLY (PLAN_3R Amendment 2):
`weighted_exclusion` (Source/CompleteRecords.lean 816) with row `k` read as `(G z)_k + b_k`, and `left_null_conserves`
(Numerics/NativeAlgebra.lean 163) to turn the weights' premise `λ G = 0` into `λ · (b + G z) = λ · b`. The multipliers may be
nominated numerically (a float LP, the Gordan engine's support solve, a dual's ray); these exact premises are what a replay checks
(geometry/exact_affine_feasibility.verify). -/

namespace VerificationKernel.Mechanics.Recovered.SourceConstraintSearch

/-- **No point meets every reduced row** (P3F-FARKAS-RECT): nonnegative weights `lam` on the `K` rows of `G z + b ≥ 0` that
cancel every variable (`lam G = 0`) and leave a negative constant (`lam · b < 0`) exclude every `z`, for any number `n` of
variables. -/
theorem farkas_rect (K n : ℕ) (G : Matrix (Fin K) (Fin n) ℝ) (b lam : Fin K → ℝ) (hpos : ∀ k, 0 ≤ lam k)
    (hker : Matrix.vecMul lam G = 0) (hneg : lam ⬝ᵥ b < 0) :
    ¬ ∃ z : Fin n → ℝ, ∀ k, 0 ≤ G.mulVec z k + b k := by
  rintro ⟨z, hz⟩
  have cert : Exclusion (fun x : Fin n → ℝ => ∀ k, 0 ≤ G.mulVec x k + b k) Set.univ :=
    weighted_exclusion Finset.univ _ Set.univ (fun k x => G.mulVec x k + b k) lam
      (fun i _ => hpos i) (fun x _ hx i _ => hx i)
      (fun x _ => by
        have h := VerificationKernel.Mechanics.Recovered.left_null_conserves G lam b x hker
        have e : ∑ i, lam i * (G.mulVec x i + b i) = lam ⬝ᵥ (b + G.mulVec x) := by
          rw [dotProduct]
          exact Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, add_comm])
        rw [e, h]
        exact hneg)
  exact cert.sound z (Set.mem_univ z) hz

/-- **The square statement as collided** (P3R-FARKAS-REDUCED): `farkas_rect` at `n = K`. -/
theorem farkas_reduced (K : ℕ) (G : Matrix (Fin K) (Fin K) ℝ) (b lam : Fin K → ℝ) (hpos : ∀ k, 0 ≤ lam k)
    (hker : Matrix.vecMul lam G = 0) (hneg : lam ⬝ᵥ b < 0) :
    ¬ ∃ z : Fin K → ℝ, ∀ k, 0 ≤ G.mulVec z k + b k :=
  farkas_rect K K G b lam hpos hker hneg

/-- A planted case that must fail: weights that do not cancel the variable certify nothing. One row `z ≥ 0` (`G = 1`, `b = 0`)
is met by `z = 0`, although `lam = 1` is nonnegative; and with `b = -1` (the row `z - 1 ≥ 0`, met by `z = 1`) the constant is
negative, but `lam G = 1 ≠ 0`. -/
theorem farkas_needs_cancellation :
    (∃ z : Fin 1 → ℝ, ∀ k, 0 ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec z k + (0 : Fin 1 → ℝ) k) ∧
    (∃ z : Fin 1 → ℝ, ∀ k, 0 ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec z k + (fun _ => (-1 : ℝ)) k) ∧
    (fun _ => (1 : ℝ)) ⬝ᵥ (fun _ => (-1 : ℝ) : Fin 1 → ℝ) < 0 ∧
    Matrix.vecMul (fun _ => (1 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := by
  refine ⟨⟨0, fun k => by simp⟩, ⟨fun _ => 1, fun k => by fin_cases k; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]⟩, by simp [dotProduct], ?_⟩
  intro h
  have := congrFun h 0
  simp [Matrix.vecMul, dotProduct] at this

/-- A closed instance (class toy): the one row `0 z - 1 ≥ 0` is empty, certified by the weight `1`. -/
theorem farkas_reduced_toy :
    ¬ ∃ z : Fin 1 → ℝ, ∀ k, 0 ≤ (0 : Matrix (Fin 1) (Fin 1) ℝ).mulVec z k + (fun _ => (-1 : ℝ)) k :=
  farkas_reduced 1 0 (fun _ => -1) (fun _ => 1) (fun _ => zero_le_one) (by simp) (by simp [dotProduct])

/-! The collided statements (plan3f/statements.json), each the theorem above. -/

/-- P3R-FARKAS-REDUCED -/
example (K : ℕ) (G : Matrix (Fin K) (Fin K) ℝ) (b lam : Fin K → ℝ) (hpos : ∀ k, 0 ≤ lam k) (hker : Matrix.vecMul lam G = 0) (hneg : lam ⬝ᵥ b < 0) : ¬ ∃ z : Fin K → ℝ, ∀ k, 0 ≤ G.mulVec z k + b k :=
  farkas_reduced K G b lam hpos hker hneg

/-- P3F-FARKAS-RECT -/
example (K n : ℕ) (G : Matrix (Fin K) (Fin n) ℝ) (b lam : Fin K → ℝ) (hpos : ∀ k, 0 ≤ lam k) (hker : Matrix.vecMul lam G = 0) (hneg : lam ⬝ᵥ b < 0) : ¬ ∃ z : Fin n → ℝ, ∀ k, 0 ≤ G.mulVec z k + b k :=
  farkas_rect K n G b lam hpos hker hneg

end VerificationKernel.Mechanics.Recovered.SourceConstraintSearch

#print axioms VerificationKernel.Mechanics.Recovered.SourceConstraintSearch.farkas_rect
#print axioms VerificationKernel.Mechanics.Recovered.SourceConstraintSearch.farkas_reduced
#print axioms VerificationKernel.Mechanics.Recovered.SourceConstraintSearch.farkas_needs_cancellation
#print axioms VerificationKernel.Mechanics.Recovered.SourceConstraintSearch.farkas_reduced_toy
