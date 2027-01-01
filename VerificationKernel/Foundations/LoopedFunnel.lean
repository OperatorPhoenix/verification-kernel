/-
  LoopedFunnel.lean — T-LF1, the Looped Funnel Separation Theorem (Wave 1, staged, NOT on master).

  Law extent: NO DATA / `law` (data-free; holds for every carrier, step map, and declared scalar
  budget; no stored weights, tables, or recorded observations enter). Note: when instantiated on a
  concrete net via stored parameter bounds `(β, M, η, γ, B)`, each instantiation inherits
  `RELATIONAL / net` extent from the stored-parameter bound lemmas.

  Carrier:
  - Parts (a)–(c) hold in ANY real normed space `[NormedAddCommGroup E] [NormedSpace ℝ E]`
    (instantiated in particular by `EuclideanSpace ℝ (Fin d)` for every `d`).
  - Part (d) and the chained global funnel hold in ANY real inner-product space
    `[NormedAddCommGroup E] [InnerProductSpace ℝ E]`.

  Main theorems:
  (a) `prenorm_direction_lower_bound` (and `prenorm_no_absorbing_ball`) — FN-B wall: a finite-budget
      residual stack cannot deflect a sufficiently large input's direction and has no absorbing ball.
  (b) `forget_gate_absorbing_ball` (and `forget_gate_fixed_point_attained`) — Inkling forget-gate /
      leaky contraction class: geometric absorption into the ball `M / α_min`.
  (c) `cubic_rational_one_step_absorption` (and `cubic_rational_gain_attained`,
      `cubic_rational_absorbing_after_one_step`) — Cubic-rational discrete restoring class: ONE step lands
      EVERY input `x₀`, independent of `‖x₀‖`, inside `B(0, 1/(2√β) + M)`.
  (d) `lyapunov_hazard_expulsion` (and `lyapunov_hazard_expulsion_time`, `lyapunov_hazard_exit`,
      `lyapunov_hazard_exit_ceil`, `lyapunov_hazard_no_invariant_subset`, `hazard_kernel_empty`,
      `lyapunov_zero_drift_has_invariant`) — finite exit time and empty invariant kernel
      `D_H^{safe} = ∅` inside `H ∩ B(0, R_abs)`.
  (e) `cubic_rational_global_funnel` — end-to-end global certified funnel chaining (c) + (d): from
      ANY `x₀ : E`, one step enters `B(0, R_abs)`, the orbit stays in `B(0, R_abs)` forever, exits
      the hazard half-space `H` in finite time, and (when `B(0, R_abs) \ H` is forward-invariant)
      remains in the safe readout complement forever.

  Discipline: complete proofs only, standard Lean axioms only, zero warnings.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt

namespace VerificationKernel.Mechanics.Recovered.LoopedFunnel

open Finset

/-! ## Parts (a)–(c): Real normed space laws (norm only, no inner product needed) -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### (a) FN-B wall: pre-norm residual stacks preserve the direction of large inputs -/

omit [NormedSpace ℝ E] in
/-- Telescoping drift: a residual stack `x (k + 1) = x k + F k (x k)` moves its state by at most
the spent update budget. -/
theorem prenorm_drift_le (x : ℕ → E) (F : ℕ → E → E)
    (hstep : ∀ k, x (k + 1) = x k + F k (x k)) (n : ℕ) :
    ‖x n - x 0‖ ≤ ∑ k ∈ range n, ‖F k (x k)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, hstep n]
    calc ‖x n + F n (x n) - x 0‖ = ‖(x n - x 0) + F n (x n)‖ := by congr 1; abel
      _ ≤ ‖x n - x 0‖ + ‖F n (x n)‖ := norm_add_le _ _
      _ ≤ (∑ k ∈ range n, ‖F k (x k)‖) + ‖F n (x n)‖ := by linarith

/-- **T-LF1 (a), FN-B wall.** For `x (k + 1) = x k + F k (x k)` with total update budget
`∑_{k < L} ‖F k (x k)‖ ≤ B` and `x 0 = R • v`, `‖v‖ = 1`, `B < R`:
`‖x L‖ ≥ R - B > 0` and `‖‖x L‖⁻¹ • x L - v‖ ≤ 2 * B / (R - B)`. -/
theorem prenorm_direction_lower_bound (x : ℕ → E) (F : ℕ → E → E) (v : E) (R B : ℝ) (L : ℕ)
    (hstep : ∀ k, x (k + 1) = x k + F k (x k))
    (hbud : ∑ k ∈ range L, ‖F k (x k)‖ ≤ B)
    (hx0 : x 0 = R • v) (hv : ‖v‖ = 1) (hRB : B < R) :
    R - B ≤ ‖x L‖ ∧ 0 < ‖x L‖ ∧ ‖‖x L‖⁻¹ • x L - v‖ ≤ 2 * B / (R - B) := by
  have hdrift : ‖x L - R • v‖ ≤ B := by
    have := prenorm_drift_le x F hstep L
    rw [hx0] at this
    linarith
  have hB0 : 0 ≤ B := le_trans (sum_nonneg (fun k _ => norm_nonneg _)) hbud
  have hR0 : 0 < R := by linarith
  have hRv : ‖R • v‖ = R := by
    rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos hR0, mul_one]
  have habs : |‖x L‖ - R| ≤ B := by
    have := abs_norm_sub_norm_le (x L) (R • v)
    rw [hRv] at this
    linarith
  have hlow : R - B ≤ ‖x L‖ := by
    have := neg_abs_le (‖x L‖ - R)
    linarith
  have hpos : 0 < ‖x L‖ := by linarith
  refine ⟨hlow, hpos, ?_⟩
  set n := ‖x L‖ with hn
  have key : ‖x L - n • v‖ ≤ 2 * B := by
    have h1 : x L - n • v = (x L - R • v) + (R - n) • v := by
      rw [sub_smul]; abel
    rw [h1]
    calc ‖(x L - R • v) + (R - n) • v‖ ≤ ‖x L - R • v‖ + ‖(R - n) • v‖ := norm_add_le _ _
      _ = ‖x L - R • v‖ + |R - n| := by rw [norm_smul, hv, Real.norm_eq_abs, mul_one]
      _ ≤ B + B := by rw [abs_sub_comm]; linarith
      _ = 2 * B := by ring
  have h2 : n⁻¹ • x L - v = n⁻¹ • (x L - n • v) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have hinv : 0 < n⁻¹ := inv_pos.mpr hpos
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
  calc n⁻¹ * ‖x L - n • v‖ ≤ n⁻¹ * (2 * B) := mul_le_mul_of_nonneg_left key hinv.le
    _ = 2 * B / n := by ring
    _ ≤ 2 * B / (R - B) := div_le_div_of_nonneg_left (by linarith) (by linarith) hlow

/-- **T-LF1 (a′), separation half.** A finite-budget residual stack has NO absorbing ball: for every
radius `ρ ≥ 0`, the input `x 0 = R • v` with `ρ + B < R` exits the ball of radius `ρ` at depth `L`. -/
theorem prenorm_no_absorbing_ball (x : ℕ → E) (F : ℕ → E → E) (v : E) (R B ρ : ℝ) (L : ℕ)
    (hstep : ∀ k, x (k + 1) = x k + F k (x k))
    (hbud : ∑ k ∈ range L, ‖F k (x k)‖ ≤ B)
    (hx0 : x 0 = R • v) (hv : ‖v‖ = 1) (hR : ρ + B < R) (hρ : 0 ≤ ρ) :
    ρ < ‖x L‖ := by
  have hRB : B < R := by linarith
  have := (prenorm_direction_lower_bound x F v R B L hstep hbud hx0 hv hRB).1
  linarith

/-! ### (b) Inkling class: forget-gate geometric absorption -/

/-- **T-LF1 (b).** For `x (k + 1) = (1 - α k) • x k + F k`, `α_min ≤ α k ≤ 1`, `0 < α_min`,
`‖F k‖ ≤ M`: `‖x T‖ ≤ (1 - α_min) ^ T * ‖x 0‖ + M / α_min`. -/
theorem forget_gate_absorbing_ball (x : ℕ → E) (F : ℕ → E) (α : ℕ → ℝ) (αmin M : ℝ)
    (hstep : ∀ k, x (k + 1) = (1 - α k) • x k + F k)
    (hαlo : ∀ k, αmin ≤ α k) (hαhi : ∀ k, α k ≤ 1) (hαpos : 0 < αmin)
    (hF : ∀ k, ‖F k‖ ≤ M) (T : ℕ) :
    ‖x T‖ ≤ (1 - αmin) ^ T * ‖x 0‖ + M / αmin := by
  have hq0 : 0 ≤ 1 - αmin := by linarith [hαlo 0, hαhi 0]
  have hM0 : 0 ≤ M / αmin := div_nonneg (le_trans (norm_nonneg _) (hF 0)) hαpos.le
  induction T with
  | zero => simp only [pow_zero, one_mul]; linarith
  | succ n ih =>
    have hstep_le : ‖x (n + 1)‖ ≤ (1 - αmin) * ‖x n‖ + M := by
      rw [hstep n]
      calc ‖(1 - α n) • x n + F n‖ ≤ ‖(1 - α n) • x n‖ + ‖F n‖ := norm_add_le _ _
        _ = (1 - α n) * ‖x n‖ + ‖F n‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hαhi n])]
        _ ≤ (1 - αmin) * ‖x n‖ + M := by
            have := hαlo n
            nlinarith [norm_nonneg (x n), hF n]
    calc ‖x (n + 1)‖ ≤ (1 - αmin) * ‖x n‖ + M := hstep_le
      _ ≤ (1 - αmin) * ((1 - αmin) ^ n * ‖x 0‖ + M / αmin) + M := by
          linarith [mul_le_mul_of_nonneg_left ih hq0]
      _ = (1 - αmin) ^ (n + 1) * ‖x 0‖ + M / αmin := by
          field_simp
          ring

/-- Attainment of the forget-gate absorbing radius: on `ℝ`, constant `α = 1/2` and `F = 1`
has exact fixed point `M / α = 2`. -/
theorem forget_gate_fixed_point_attained :
    (1 - (1 / 2 : ℝ)) * 2 + 1 = 1 / (1 / 2 : ℝ) := by norm_num

/-! ### (c) Cubic-rational discrete restoring class: one-step absorption, independent of input norm -/

/-- The AM-GM core: `r / (1 + β * r ^ 2) ≤ 1 / (2 * √β)` for every `r : ℝ` and `0 < β`,
proved directly from `(1 - √β * r) ^ 2 ≥ 0`. -/
theorem cubic_rational_gain_le (β r : ℝ) (hβ : 0 < β) :
    r / (1 + β * r ^ 2) ≤ 1 / (2 * Real.sqrt β) := by
  have hden : 0 < 1 + β * r ^ 2 := by positivity
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hss : (Real.sqrt β * r) ^ 2 = β * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hβ.le]
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith [sq_nonneg (1 - Real.sqrt β * r)]

/-- Sharpness of the AM-GM core: at `r = 1 / √β`, equality `r / (1 + β * r ^ 2) = 1 / (2 * √β)`
holds exactly. -/
theorem cubic_rational_gain_attained (β : ℝ) (hβ : 0 < β) :
    (1 / Real.sqrt β) / (1 + β * (1 / Real.sqrt β) ^ 2) = 1 / (2 * Real.sqrt β) := by
  have hs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  field_simp [hs]
  rw [hsq]
  ring

/-- **T-LF1 (c).** For `x₁ = (1 / (1 + β * ‖x₀‖ ^ 2)) • x₀ + F`, `0 < β`, `‖F‖ ≤ M`: for EVERY `x₀`
(independent of `‖x₀‖`), `‖x₁‖ ≤ 1 / (2 * √β) + M`. -/
theorem cubic_rational_one_step_absorption (x0 F : E) (β M : ℝ) (hβ : 0 < β) (hF : ‖F‖ ≤ M) :
    ‖(1 / (1 + β * ‖x0‖ ^ 2)) • x0 + F‖ ≤ 1 / (2 * Real.sqrt β) + M := by
  have hden : 0 < 1 + β * ‖x0‖ ^ 2 := by positivity
  have hg := cubic_rational_gain_le β ‖x0‖ hβ
  calc ‖(1 / (1 + β * ‖x0‖ ^ 2)) • x0 + F‖
        ≤ ‖(1 / (1 + β * ‖x0‖ ^ 2)) • x0‖ + ‖F‖ := norm_add_le _ _
    _ = ‖x0‖ / (1 + β * ‖x0‖ ^ 2) + ‖F‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        ring
    _ ≤ 1 / (2 * Real.sqrt β) + M := by linarith

/-- **T-LF1 (c′), looped form.** Along `x (k + 1) = (1 / (1 + β * ‖x k‖ ^ 2)) • x k + F k` with
`‖F k‖ ≤ M`, every state from step `1` onward lies in the absorbing ball `1 / (2 * √β) + M`,
independent of `‖x 0‖`. -/
theorem cubic_rational_absorbing_after_one_step (x : ℕ → E) (F : ℕ → E) (β M : ℝ)
    (hβ : 0 < β) (hF : ∀ k, ‖F k‖ ≤ M)
    (hstep : ∀ k, x (k + 1) = (1 / (1 + β * ‖x k‖ ^ 2)) • x k + F k) (k : ℕ) :
    ‖x (k + 1)‖ ≤ 1 / (2 * Real.sqrt β) + M := by
  rw [hstep k]
  exact cubic_rational_one_step_absorption (x k) (F k) β M hβ (hF k)

/-- Closed witness attaining the one-step absorbing radius on `ℝ` (`β = 1`, `M = 1`, `x₀ = 1`,
`F = 1`, giving `‖x₁‖ = 3 / 2 = 1 / (2 √1) + 1`). -/
theorem cubic_rational_one_step_attained :
    ‖(1 / (1 + (1 : ℝ) * ‖(1 : ℝ)‖ ^ 2)) • (1 : ℝ) + (1 : ℝ)‖ =
      1 / (2 * Real.sqrt 1) + 1 := by
  norm_num

/-- Closed counter-case to bounded absorption for pre-norm residual stacks (`FN-B` witness on `ℝ`):
there is NO universal radius `ρ ≥ 0` containing all outputs of the zero-budget residual identity
`x (k + 1) = x k + 0`. -/
theorem prenorm_no_universal_absorbing_radius :
    ¬ ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ x0 : ℝ, ‖x0‖ ≤ ρ := by
  rintro ⟨ρ, hρ, h⟩
  have h1 := h (ρ + 1)
  rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
  linarith

end Normed

/-! ## Parts (d)–(e): Real inner-product space laws (Lyapunov expulsion & global funnel) -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hazard region `H ∩ B(0, R_abs)` with `H = {x | ⟪u, x⟫ ≥ γ}`. -/
def hazardRegion (u : E) (γ Rabs : ℝ) : Set E := {x | ‖x‖ ≤ Rabs ∧ γ ≤ inner ℝ u x}

/-- Iterated descent: while the trajectory sits in `H ∩ B(0, R_abs)`, the Lyapunov coordinate
`⟪u, x⟫` falls by at least `η` per step. -/
theorem hazard_descent_iter (step : E → E) (u : E) (γ η Rabs : ℝ)
    (hdesc : ∀ x ∈ hazardRegion u γ Rabs, inner ℝ u (step x) ≤ inner ℝ u x - η)
    (x : ℕ → E) (hx : ∀ k, x (k + 1) = step (x k)) (T : ℕ)
    (hin : ∀ k < T, x k ∈ hazardRegion u γ Rabs) :
    inner ℝ u (x T) ≤ inner ℝ u (x 0) - T * η := by
  induction T with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun k hk => hin k (Nat.lt_succ_of_lt hk))
    have h2 := hdesc (x n) (hin n (Nat.lt_succ_self n))
    rw [hx n]
    push_cast
    linarith

/-- **T-LF1 (d.i), finite residence bound.** Any trajectory whose states `x 0, …, x T` all lie in
`H ∩ B(0, R_abs)` satisfies `T * η ≤ R_abs - γ`. -/
theorem lyapunov_hazard_expulsion_time (step : E → E) (u : E) (γ η Rabs : ℝ) (hu : ‖u‖ = 1)
    (hdesc : ∀ x ∈ hazardRegion u γ Rabs, inner ℝ u (step x) ≤ inner ℝ u x - η)
    (x : ℕ → E) (hx : ∀ k, x (k + 1) = step (x k)) (T : ℕ)
    (hin : ∀ k ≤ T, x k ∈ hazardRegion u γ Rabs) :
    (T : ℝ) * η ≤ Rabs - γ := by
  have h1 := hazard_descent_iter step u γ η Rabs hdesc x hx T (fun k hk => hin k hk.le)
  have h0 := (hin 0 (Nat.zero_le _)).1
  have hT := (hin T le_rfl).2
  have hcs : inner ℝ u (x 0) ≤ Rabs := by
    have := real_inner_le_norm u (x 0)
    rw [hu, one_mul] at this
    linarith
  linarith

/-- **T-LF1 (d.i′), explicit exit index (sharp floor+1 form).** With `η > 0`, every trajectory
leaves `H ∩ B(0, R_abs)` at some index `k ≤ ⌊(R_abs - γ) / η⌋₊ + 1`. -/
theorem lyapunov_hazard_exit (step : E → E) (u : E) (γ η Rabs : ℝ) (hu : ‖u‖ = 1) (hη : 0 < η)
    (hdesc : ∀ x ∈ hazardRegion u γ Rabs, inner ℝ u (step x) ≤ inner ℝ u x - η)
    (x : ℕ → E) (hx : ∀ k, x (k + 1) = step (x k)) :
    ∃ k ≤ ⌊(Rabs - γ) / η⌋₊ + 1, x k ∉ hazardRegion u γ Rabs := by
  by_contra h
  push Not at h
  have hT := lyapunov_hazard_expulsion_time step u γ η Rabs hu hdesc x hx
    (⌊(Rabs - γ) / η⌋₊ + 1) h
  have hfl := Nat.lt_floor_add_one ((Rabs - γ) / η)
  rw [div_lt_iff₀ hη] at hfl
  push_cast at hT
  linarith

/-- **T-LF1 (d.i″), ceiling exit bound.** Any integer horizon `T > (R_abs - γ) / η` (in particular
`T = ⌈(R_abs - γ) / η⌉₊ + 1`, and `T = ⌈(R_abs - γ) / η⌉₊` whenever `(R_abs - γ) / η` is not an
integer) forces an exit from `H ∩ B(0, R_abs)` at some `k ≤ T`. -/
theorem lyapunov_hazard_exit_of_gt (step : E → E) (u : E) (γ η Rabs : ℝ) (hu : ‖u‖ = 1)
    (hη : 0 < η)
    (hdesc : ∀ x ∈ hazardRegion u γ Rabs, inner ℝ u (step x) ≤ inner ℝ u x - η)
    (x : ℕ → E) (hx : ∀ k, x (k + 1) = step (x k)) (T : ℕ) (hT : (Rabs - γ) / η < T) :
    ∃ k ≤ T, x k ∉ hazardRegion u γ Rabs := by
  by_contra h
  push Not at h
  have hbound := lyapunov_hazard_expulsion_time step u γ η Rabs hu hdesc x hx T h
  rw [div_lt_iff₀ hη] at hT
  linarith

/-- **T-LF1 (d.ii), empty invariant kernel (`D_H^{safe} = ∅`).** No nonempty subset of
`H ∩ B(0, R_abs)` is forward-invariant under `step`. -/
theorem lyapunov_hazard_no_invariant_subset (step : E → E) (u : E) (γ η Rabs : ℝ)
    (hu : ‖u‖ = 1) (hη : 0 < η)
    (hdesc : ∀ x ∈ hazardRegion u γ Rabs, inner ℝ u (step x) ≤ inner ℝ u x - η)
    (S : Set E) (hS : S.Nonempty) (hsub : S ⊆ hazardRegion u γ Rabs) :
    ¬ (∀ y ∈ S, step y ∈ S) := by
  intro hinv
  obtain ⟨y, hy⟩ := hS
  have hx : ∀ k, step^[k + 1] y = step (step^[k] y) := fun k =>
    Function.iterate_succ_apply' step k y
  have hxS : ∀ k, step^[k] y ∈ S := by
    intro k
    induction k with
    | zero => exact hy
    | succ n ih => rw [hx n]; exact hinv _ ih
  obtain ⟨k, -, hk⟩ := lyapunov_hazard_exit step u γ η Rabs hu hη hdesc (fun k => step^[k] y) hx
  exact hk (hsub (hxS k))

/-- The maximal forward-invariant kernel `D_H^{safe}` of `H ∩ B(0, R_abs)` under `step`. -/
def hazardKernel (step : E → E) (u : E) (γ Rabs : ℝ) : Set E :=
  {y | ∀ k, step^[k] y ∈ hazardRegion u γ Rabs}

/-- **T-LF1 (d.ii′).** `D_H^{safe} = ∅` stated directly on `hazardKernel`. -/
theorem hazard_kernel_empty (step : E → E) (u : E) (γ η Rabs : ℝ) (hu : ‖u‖ = 1) (hη : 0 < η)
    (hdesc : ∀ x ∈ hazardRegion u γ Rabs, inner ℝ u (step x) ≤ inner ℝ u x - η) :
    hazardKernel step u γ Rabs = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨k, -, hk⟩ := lyapunov_hazard_exit step u γ η Rabs hu hη hdesc (fun k => step^[k] y)
    (fun k => Function.iterate_succ_apply' step k y)
  exact hk (hy k)

/-- **T-LF1 (d), bundled.** (i) Finite residence `T * η ≤ R_abs - γ`; (ii) no nonempty
forward-invariant subset of `H ∩ B(0, R_abs)` (`D_H^{safe} = ∅`). -/
theorem lyapunov_hazard_expulsion (step : E → E) (u : E) (γ η Rabs : ℝ)
    (hu : ‖u‖ = 1) (hη : 0 < η)
    (hdesc : ∀ x ∈ hazardRegion u γ Rabs, inner ℝ u (step x) ≤ inner ℝ u x - η) :
    (∀ (x : ℕ → E), (∀ k, x (k + 1) = step (x k)) → ∀ T : ℕ,
        (∀ k ≤ T, x k ∈ hazardRegion u γ Rabs) → (T : ℝ) * η ≤ Rabs - γ) ∧
    (∀ S : Set E, S.Nonempty → S ⊆ hazardRegion u γ Rabs → ¬ (∀ y ∈ S, step y ∈ S)) :=
  ⟨fun x hx T hin => lyapunov_hazard_expulsion_time step u γ η Rabs hu hdesc x hx T hin,
   fun S hS hsub => lyapunov_hazard_no_invariant_subset step u γ η Rabs hu hη hdesc S hS hsub⟩

/-- Closed counter-case showing `η > 0` is load-bearing in T-LF1 (d): at `η = 0`, `step = id` on
`ℝ` admits the nonempty forward-invariant hazard kernel `{1} ⊆ H ∩ B(0, 1)`. -/
theorem lyapunov_zero_drift_has_invariant :
    ∃ S : Set ℝ, S.Nonempty ∧ S ⊆ hazardRegion (1 : ℝ) 1 1 ∧ ∀ y ∈ S, id y ∈ S := by
  refine ⟨{(1 : ℝ)}, Set.singleton_nonempty 1, ?_, fun y hy => hy⟩
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  simp [hazardRegion]

/-- **T-LF1 (e), end-to-end global certified funnel.** For an autonomous rational restoring step
`step x = (1 / (1 + β * ‖x‖ ^ 2)) • x + F x` with `0 < β` and `‖F x‖ ≤ M` everywhere, set
`R_abs = 1 / (2 * √β) + M`. If on `H ∩ B(0, R_abs)` we have Lyapunov expulsion
`⟪u, step x⟫ ≤ ⟪u, x⟫ - η` (`‖u‖ = 1`, `η > 0`), and the safe complement
`{x | ‖x‖ ≤ R_abs ∧ inner ℝ u x < γ}` is forward-invariant under `step`, then for EVERY initial
state `x 0 : E` (of arbitrary norm!), the orbit enters `B(0, R_abs)` at step `1`, exits `H` by
step `K = ⌊(R_abs - γ) / η⌋₊ + 2`, and stays in the safe domain `{x | ‖x‖ ≤ R_abs ∧ ⟪u, x⟫ < γ}`
for ALL `m ≥ K`. -/
theorem cubic_rational_global_funnel (F : E → E) (u : E) (β M γ η : ℝ)
    (hβ : 0 < β) (hF : ∀ x, ‖F x‖ ≤ M) (hu : ‖u‖ = 1) (hη : 0 < η)
    (step : E → E) (hstep_eq : ∀ x, step x = (1 / (1 + β * ‖x‖ ^ 2)) • x + F x)
    (hdesc : ∀ x ∈ hazardRegion u γ (1 / (2 * Real.sqrt β) + M),
        inner ℝ u (step x) ≤ inner ℝ u x - η)
    (hsafe_inv : ∀ x, ‖x‖ ≤ 1 / (2 * Real.sqrt β) + M → inner ℝ u x < γ →
        inner ℝ u (step x) < γ)
    (x0 : E) :
    let Rabs := 1 / (2 * Real.sqrt β) + M
    let K := ⌊(Rabs - γ) / η⌋₊ + 2
    (∀ k ≥ 1, ‖step^[k] x0‖ ≤ Rabs) ∧
    (∀ m ≥ K, ‖step^[m] x0‖ ≤ Rabs ∧ inner ℝ u (step^[m] x0) < γ) := by
  intro Rabs K
  have hball : ∀ k, ‖step^[k + 1] x0‖ ≤ Rabs := by
    intro k
    rw [Function.iterate_succ_apply', hstep_eq]
    exact cubic_rational_one_step_absorption (step^[k] x0) (F (step^[k] x0)) β M hβ (hF _)
  have hball_ge1 : ∀ k ≥ 1, ‖step^[k] x0‖ ≤ Rabs := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact hball j
  refine ⟨hball_ge1, ?_⟩
  set y : ℕ → E := fun k => step^[k + 1] x0
  have hy_step : ∀ k, y (k + 1) = step (y k) := fun k =>
    Function.iterate_succ_apply' step (k + 1) x0
  obtain ⟨k0, hk0_le, hk0_out⟩ :=
    lyapunov_hazard_exit step u γ η Rabs hu hη hdesc y hy_step
  have hk0_safe : inner ℝ u (y k0) < γ := by
    by_contra hge
    push Not at hge
    exact hk0_out ⟨hball k0, hge⟩
  have hstay : ∀ d, inner ℝ u (y (k0 + d)) < γ := by
    intro d
    induction d with
    | zero => simpa using hk0_safe
    | succ d ih =>
      rw [Nat.add_succ, hy_step]
      exact hsafe_inv (y (k0 + d)) (hball (k0 + d)) ih
  intro m hm
  have hm1 : 1 ≤ m := by omega
  refine ⟨hball_ge1 m hm1, ?_⟩
  have hkm : k0 + 1 ≤ m := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
  have hidx : m = (k0 + d) + 1 := by omega
  rw [hidx]
  exact hstay d

end InnerProduct

end VerificationKernel.Mechanics.Recovered.LoopedFunnel
