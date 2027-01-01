import VerificationKernel.Kernel.Algebra.FiniteChanges
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Linear Dynamics

Iterate the affine update and bound its memory and stability under the declared spectral conditions.
-/

section

/-!
## Spectral stability, the degree-2 Jury conditions, and the memory bound

Assistant-level encoding of the analytic half of the recovered-computation unit
`RC-G-LINEAR-RECURRENCE`
(`reviews/recovered-computation-2026-10-31/lemmas_reconciled.json`; the algebraic
half is `Recurrence.lean`).

* (b) **spectral stability**: in a complex Banach algebra (a matrix algebra
  under any submultiplicative norm with `‖1‖ = 1`), `‖A^n‖ → 0` iff the
  spectral radius is below one (`tendsto_norm_pow_iff_spectralRadius_lt_one`),
  from Gelfand's formula; so `δξ_n = A^n δξ_0` is asymptotically stable for
  every start exactly when `ρ(A) < 1`.  `ρ(A) ≤ ‖A‖` is Mathlib's
  `spectrum.spectralRadius_le_nnnorm`.  A large norm does not imply
  instability: `nonnormal_transient` doubles a unit vector in one step and is
  zero from step two.
* (e) **degree 2**: `λ² - h₀ λ - h₁` (real `h₀`, `h₁`) has both roots in the open
  unit disk iff `1 - h₀ - h₁ > 0`, `1 + h₀ - h₁ > 0` and `1 + h₁ > 0`
  (`schur_two_iff`); its companion matrix has that characteristic polynomial
  (`companion_two_det`), and a real `2 × 2` matrix is Schur stable iff
  `1 - tr + det > 0`, `1 + tr + det > 0` and `1 - det > 0` (`schur_matrix_two_iff`).
* (d) **the memory bound**: if `‖B‖ ≤ b < 1` and the forcing is bounded by
  `G`, the fiber block obeys `‖r_n‖ ≤ b^n ‖r_0‖ + G (1 - b^n) / (1 - b)`, and a
  continuous read `β` of it is bounded by `‖β‖` times that
  (`fiber_norm_le`, `memory_read_le`).
-/

namespace VerificationKernel.Mechanics.Recovered

open Filter Finset Topology
open scoped ENNReal NNReal

section Spectral

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

/-- **Spectral stability** (`RC-G-LINEAR-RECURRENCE` (b)).  In a complex Banach
algebra, the powers of `a` tend to zero in norm iff its spectral radius is
below one. -/
theorem tendsto_norm_pow_iff_spectralRadius_lt_one (a : A) :
    Tendsto (fun n : ℕ => ‖a ^ n‖) atTop (𝓝 0) ↔ spectralRadius ℂ a < 1 := by
  constructor
  · intro h
    obtain ⟨N, hN, hN1⟩ := ((h.eventually (eventually_lt_nhds zero_lt_one)).and
      (eventually_ge_atTop 1)).exists
    have h1 : spectralRadius ℂ a ^ N ≤ spectralRadius ℂ (a ^ N) :=
      spectrum.spectralRadius_pow_le a N (by omega)
    have h2 : spectralRadius ℂ (a ^ N) ≤ ‖a ^ N‖₊ := spectrum.spectralRadius_le_nnnorm (a ^ N)
    have h3 : (‖a ^ N‖₊ : ℝ≥0∞) < 1 := by
      rw [ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
      exact hN
    have h4 : spectralRadius ℂ a ^ N < 1 := (h1.trans h2).trans_lt h3
    by_contra hge
    rw [not_lt] at hge
    exact absurd h4 (not_lt.2 (one_le_pow₀ hge))
  · intro h
    obtain ⟨r, hρr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
    have hg := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius a
    have hev : ∀ᶠ n : ℕ in atTop, ‖a ^ n‖ ≤ (r : ℝ) ^ n := by
      filter_upwards [hg.eventually (eventually_lt_nhds hρr), eventually_ge_atTop 1] with n hn hn1
      have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
      rw [one_div, ENNReal.rpow_inv_lt_iff hpos, ENNReal.rpow_natCast, ← ENNReal.coe_pow,
        ENNReal.coe_lt_coe] at hn
      have := NNReal.coe_lt_coe.2 hn
      rw [coe_nnnorm, NNReal.coe_pow] at this
      exact this.le
    have hr : (r : ℝ) < 1 := by exact_mod_cast ENNReal.coe_lt_one_iff.1 hr1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr)
      (Eventually.of_forall fun n => norm_nonneg _) hev

end Spectral

/-- **A large norm does not imply instability** (`RC-G-LINEAR-RECURRENCE` (b)):
the nilpotent `!![0, 2; 0, 0]` sends the unit vector `(0, 1)` to `(2, 0)` and
its square is zero, so every orbit vanishes from step two (spectral radius 0)
after a transient of gain 2. -/
theorem nonnormal_transient :
    (!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ^ 2 = 0 ∧
      Matrix.mulVec (!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ![0, 1] = ![2, 0] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

section Jury

/-- **The degree-2 Schur–Jury test** (`RC-G-LINEAR-RECURRENCE` (e)).  For real
`h₀`, `h₁`, every complex root of `λ² - h₀ λ - h₁` lies in the open unit disk
iff `1 - h₀ - h₁ > 0`, `1 + h₀ - h₁ > 0` and `1 + h₁ > 0`. -/
theorem schur_two_iff (h₀ h₁ : ℝ) :
    (∀ z : ℂ, z ^ 2 - h₀ * z - h₁ = 0 → ‖z‖ < 1) ↔
      (0 < 1 - h₀ - h₁ ∧ 0 < 1 + h₀ - h₁ ∧ 0 < 1 + h₁) := by
  constructor
  · intro H
    rcases le_or_gt 0 (h₀ ^ 2 + 4 * h₁) with hD | hD
    · -- two real roots `(h₀ ± s) / 2`
      set s := Real.sqrt (h₀ ^ 2 + 4 * h₁)
      have hs : s ^ 2 = h₀ ^ 2 + 4 * h₁ := Real.sq_sqrt hD
      have root : ∀ r : ℝ, r ^ 2 - h₀ * r - h₁ = 0 → |r| < 1 := by
        intro r hr
        have h := H r (by exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hr)
        rwa [Complex.norm_real, Real.norm_eq_abs] at h
      have hr₁ := root ((h₀ + s) / 2) (by linear_combination hs / 4)
      have hr₂ := root ((h₀ - s) / 2) (by linear_combination hs / 4)
      obtain ⟨a₁, b₁⟩ := abs_lt.1 hr₁
      obtain ⟨a₂, b₂⟩ := abs_lt.1 hr₂
      refine ⟨?_, ?_, ?_⟩
      · have e : 1 - h₀ - h₁ = (1 - (h₀ + s) / 2) * (1 - (h₀ - s) / 2) := by
          linear_combination hs / 4
        rw [e]
        exact mul_pos (by linarith) (by linarith)
      · have e : 1 + h₀ - h₁ = (1 + (h₀ + s) / 2) * (1 + (h₀ - s) / 2) := by
          linear_combination hs / 4
        rw [e]
        exact mul_pos (by linarith) (by linarith)
      · have e : 1 + h₁ = 1 - (h₀ + s) / 2 * ((h₀ - s) / 2) := by
          linear_combination (-1 / 4 : ℝ) * hs
        have hm : |(h₀ + s) / 2 * ((h₀ - s) / 2)| < 1 := by
          rw [abs_mul]
          exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) hr₁ hr₂.le
        rw [e]
        linarith [(abs_lt.1 hm).2]
    · -- a conjugate pair `h₀ / 2 ± i s / 2`
      set s := Real.sqrt (-(h₀ ^ 2 + 4 * h₁))
      have hs : s ^ 2 = -(h₀ ^ 2 + 4 * h₁) := Real.sq_sqrt (by linarith)
      have hz := H ⟨h₀ / 2, s / 2⟩ (by
        apply Complex.ext
        · simp only [pow_two, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_re]
          linear_combination (-1 / 4 : ℝ) * hs
        · simp only [pow_two, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_im]
          ring)
      have hn : ‖(⟨h₀ / 2, s / 2⟩ : ℂ)‖ ^ 2 = -h₁ := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        linear_combination hs / 4
      have hnorm : ‖(⟨h₀ / 2, s / 2⟩ : ℂ)‖ ^ 2 < 1 := by
        have h0 := norm_nonneg (⟨h₀ / 2, s / 2⟩ : ℂ)
        nlinarith
      refine ⟨?_, ?_, ?_⟩
      · nlinarith [sq_nonneg (1 - h₀ / 2)]
      · nlinarith [sq_nonneg (1 + h₀ / 2)]
      · linarith
  · rintro ⟨c₁, c₂, c₃⟩ z hz
    have hre : z.re ^ 2 - z.im ^ 2 - h₀ * z.re - h₁ = 0 := by
      have h := congrArg Complex.re hz
      simp only [pow_two, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re] at h
      linear_combination h
    have him : z.im * (2 * z.re - h₀) = 0 := by
      have h := congrArg Complex.im hz
      simp only [pow_two, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im] at h
      linear_combination h
    have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    suffices hsq : z.re ^ 2 + z.im ^ 2 < 1 by
      by_contra hge
      rw [not_lt] at hge
      nlinarith [norm_nonneg z]
    rcases mul_eq_zero.1 him with hy | hx
    · rw [hy] at hre ⊢
      have hlt : z.re < 1 := by
        by_contra h
        rw [not_lt] at h
        nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ z.re + 1 - h₀ by linarith)]
      have hgt : -1 < z.re := by
        by_contra h
        rw [not_lt] at h
        nlinarith [mul_nonneg (show 0 ≤ -(z.re + 1) by linarith)
          (show 0 ≤ -(z.re - 1 - h₀) by linarith)]
      nlinarith
    · have hx' : h₀ = 2 * z.re := by linarith
      rw [hx'] at hre
      linarith

/-- The `2 × 2` companion matrix of `λ² - h₀ λ - h₁` has that characteristic
polynomial. -/
theorem companion_two_det {R : Type*} [CommRing R] (h₀ h₁ z : R) :
    (z • (1 : Matrix (Fin 2) (Fin 2) R) - !![h₀, h₁; 1, 0]).det = z ^ 2 - h₀ * z - h₁ := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- **The real `2 × 2` Schur test** (`RC-G-LINEAR-RECURRENCE` (e)).  Every
complex eigenvalue of a real `2 × 2` matrix lies in the open unit disk iff
`1 - tr + det > 0`, `1 + tr + det > 0` and `1 - det > 0`. -/
theorem schur_matrix_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map (fun t : ℝ => (t : ℂ))).det = 0 →
        ‖z‖ < 1) ↔
      (0 < 1 - A.trace + A.det ∧ 0 < 1 + A.trace + A.det ∧ 0 < 1 - A.det) := by
  have key : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map (fun t : ℝ => (t : ℂ))).det =
      z ^ 2 - ((A.trace : ℝ) : ℂ) * z - ((-A.det : ℝ) : ℂ) := by
    intro z
    rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp
    ring
  simp_rw [key]
  rw [schur_two_iff]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

end Jury

section Memory

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **The fiber block's geometric bound** (`RC-G-LINEAR-RECURRENCE` (d)).  With
`‖B‖ ≤ b` and the forcing bounded by `G`,
`‖r_n‖ ≤ b^n ‖r_0‖ + G ∑_{i<n} b^i`. -/
theorem fiber_norm_le_sum (B : E →L[𝕜] E) (r g : ℕ → E) {b G : ℝ} (hb : 0 ≤ b) (hB : ‖B‖ ≤ b)
    (hg : ∀ n, ‖g n‖ ≤ G) (hr : ∀ n, r (n + 1) = B (r n) + g n) (n : ℕ) :
    ‖r n‖ ≤ b ^ n * ‖r 0‖ + G * ∑ i ∈ range n, b ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hBr : ‖B (r n)‖ ≤ b * ‖r n‖ :=
        (B.le_opNorm (r n)).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
      have hsum : ∑ i ∈ range (n + 1), b ^ i = b * ∑ i ∈ range n, b ^ i + 1 := by
        rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
        exact congrArg (· + 1) (Finset.sum_congr rfl fun i _ => pow_succ' b i)
      calc ‖r (n + 1)‖ ≤ ‖B (r n)‖ + ‖g n‖ := by rw [hr n]; exact norm_add_le _ _
        _ ≤ b * (b ^ n * ‖r 0‖ + G * ∑ i ∈ range n, b ^ i) + G :=
            add_le_add (hBr.trans (mul_le_mul_of_nonneg_left ih hb)) (hg n)
        _ = b ^ (n + 1) * ‖r 0‖ + G * ∑ i ∈ range (n + 1), b ^ i := by rw [hsum]; ring

/-- The closed form for `b < 1`: `‖r_n‖ ≤ b^n ‖r_0‖ + G (1 - b^n) / (1 - b)`. -/
theorem fiber_norm_le (B : E →L[𝕜] E) (r g : ℕ → E) {b G : ℝ} (hb : 0 ≤ b) (hb1 : b < 1)
    (hB : ‖B‖ ≤ b) (hg : ∀ n, ‖g n‖ ≤ G) (hr : ∀ n, r (n + 1) = B (r n) + g n) (n : ℕ) :
    ‖r n‖ ≤ b ^ n * ‖r 0‖ + G * ((1 - b ^ n) / (1 - b)) := by
  have h := fiber_norm_le_sum B r g hb hB hg hr n
  rwa [geom_sum_eq hb1.ne, ← neg_div_neg_eq, neg_sub, neg_sub] at h

/-- **The memory term's bound**: a continuous read `β` of the fiber block is
bounded by `‖β‖ [b^n ‖r_0‖ + G (1 - b^n) / (1 - b)]`; in the reconciliation
`G = ‖c‖ A_max + ‖b_⊥‖` bounds the forcing `c a_j + b_⊥`. -/
theorem memory_read_le (β : E →L[𝕜] 𝕜) (B : E →L[𝕜] E) (r g : ℕ → E) {b G : ℝ} (hb : 0 ≤ b)
    (hb1 : b < 1) (hB : ‖B‖ ≤ b) (hg : ∀ n, ‖g n‖ ≤ G) (hr : ∀ n, r (n + 1) = B (r n) + g n)
    (n : ℕ) : ‖β (r n)‖ ≤ ‖β‖ * (b ^ n * ‖r 0‖ + G * ((1 - b ^ n) / (1 - b))) :=
  (β.le_opNorm (r n)).trans
    (mul_le_mul_of_nonneg_left (fiber_norm_le B r g hb hb1 hB hg hr n) (norm_nonneg _))

end Memory

end VerificationKernel.Mechanics.Recovered

end

section

/-!
## Linear and affine recurrences: solution, fixed points, lifts

Assistant-level encoding of the algebraic half of the recovered-computation
unit `RC-G-LINEAR-RECURRENCE`
(`reviews/recovered-computation-2026-10-31/lemmas_reconciled.json`; the
formalization queue's item 4).  The state lives in any module `M` over any ring
`R` (matrices acting on vectors, linear endomorphisms, or scalars), so the
coefficients need not commute.  The transition `Φ(n, m) = A (n-1) ⋯ A m` is
`transition` of `Composition.lean` (`RC-G-TELE`).

* (a) **variation of constants**: `ζ_{n+1} = A_n ζ_n + b_n` gives
  `ζ_n = Φ(n, 0) ζ_0 + ∑_{j<n} Φ(n, j+1) b_j` (`variation_of_constants`), and
  the autonomous form with powers (`variation_of_constants_const`);
* (b) the **fixed point** and the error law `ξ_n - ξ* = A^n (ξ_0 - ξ*)`
  (`fixedPoint_error`), with `ξ* = (I - A)⁻¹ b` the unique fixed point when
  `I - A` is invertible (`fixedPoint_of_inverse`, `fixedPoint_unique`);
* (c) **lifts**: a lag-`(W+1)` recurrence is first order on the stacked state
  under the block companion step (`lag_lift`), and a `k`-periodic affine law is
  the one-lap map `ζ_{(i+1)k} = M₀ ζ_{ik} + c₀` with the monodromy
  `M₀ = Φ(k, 0)` (`periodic_one_lap`);
* (d) **block elimination**: eliminating an autonomous fiber block leaves the
  scalar law with its exact memory term (`block_elimination`).

The spectral half of (b), the degree-2 Jury conditions (e) and the geometric
bound on (d)'s memory term are in `Stability.lean`; (f) is not encoded.
-/

namespace VerificationKernel.Mechanics.Recovered

open Finset

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **Variation of constants** (`RC-G-LINEAR-RECURRENCE` (a)). Only the
actual prefix is required; no continuation past the claimed horizon is assumed. -/
theorem variation_of_constants (A : ℕ → R) (b z : ℕ → M) (n : ℕ)
    (hz : ∀ j < n, z (j + 1) = A j • z j + b j) :
    z n = transition A n 0 • z 0 + ∑ j ∈ range n, transition A n (j + 1) • b j := by
  induction n with
  | zero => simp
  | succ n ih =>
      have prev := ih (fun j hj => hz j (by omega))
      have hterm : ∀ j ∈ range n, transition A (n + 1) (j + 1) • b j =
          A n • (transition A n (j + 1) • b j) := by
        intro j hj
        rw [transition_succ_left A (by simp at hj; omega), mul_smul]
      rw [hz n (by omega), prev, Finset.sum_range_succ, transition_self, one_smul,
        transition_succ_left A (Nat.zero_le n), mul_smul, Finset.sum_congr rfl hterm,
        ← Finset.smul_sum, smul_add]
      abel

/-- The autonomous form: `ζ_n = A^n ζ_0 + ∑_{j<n} A^(n-1-j) b_j`. -/
theorem variation_of_constants_const (A : R) (b z : ℕ → M)
    (hz : ∀ n, z (n + 1) = A • z n + b n) (n : ℕ) :
    z n = A ^ n • z 0 + ∑ j ∈ range n, A ^ (n - (j + 1)) • b j := by
  have h := variation_of_constants (fun _ => A) b z n (fun j _ => hz j)
  simp only [transition_const, Nat.sub_zero] at h
  exact h

/-- **The fixed point's error law** (`RC-G-LINEAR-RECURRENCE` (b)): about a
fixed point `ξ* = A ξ* + b`, the error evolves by the powers of `A`. -/
theorem fixedPoint_error (A : R) (b : M) (z : ℕ → M) (hz : ∀ n, z (n + 1) = A • z n + b)
    {zs : M} (hzs : zs = A • zs + b) (n : ℕ) : z n - zs = A ^ n • (z 0 - zs) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc z (n + 1) - zs = (A • z n + b) - (A • zs + b) := by rw [hz n, ← hzs]
        _ = A • (z n - zs) := by rw [smul_sub]; abel
        _ = A ^ (n + 1) • (z 0 - zs) := by rw [ih, ← mul_smul, pow_succ']

/-- **The fixed point from the resolvent**: if `u` is a two-sided inverse of
`1 - A`, then `u b` is a fixed point. -/
theorem fixedPoint_of_inverse (A u : R) (b : M) (hu : (1 - A) * u = 1) :
    u • b = A • (u • b) + b := by
  have h : (1 - A) • (u • b) = b := by rw [← mul_smul, hu, one_smul]
  rw [sub_smul, one_smul] at h
  calc u • b = A • (u • b) + (u • b - A • (u • b)) := by abel
    _ = A • (u • b) + b := by rw [h]

/-- ... and it is the only one. -/
theorem fixedPoint_unique (A u : R) (b zs : M) (hu : u * (1 - A) = 1)
    (hzs : zs = A • zs + b) : zs = u • b := by
  have h : (1 - A) • zs = b := by
    rw [sub_smul, one_smul]
    nth_rewrite 1 [hzs]
    abel
  rw [← h, ← mul_smul, hu, one_smul]

section Lift

variable {W : ℕ}

/-- The stacked state of a sequence, newest first: block `r` holds
`e (n + W - r)`. -/
def stackState (e : ℕ → M) (W n : ℕ) : Fin (W + 1) → M := fun r => e (n + W - r)

/-- The block companion step: the first block row applies the lag sum, the
other rows shift down by one. -/
def companionStep (H : Fin (W + 1) → R) (X : Fin (W + 1) → M) : Fin (W + 1) → M :=
  fun r => if h : r.val = 0 then ∑ r', H r' • X r' else X ⟨r.val - 1, by omega⟩

/-- **The lag lift** (`RC-G-LINEAR-RECURRENCE` (c)).  A lag-`(W+1)` recurrence
`e_{n+W+1} = ∑_{r ≤ W} H_{n,r} e_{n+W-r}` is first order on the stacked state
under the block companion step. -/
theorem lag_lift (H : ℕ → Fin (W + 1) → R) (e : ℕ → M)
    (he : ∀ n, e (n + W + 1) = ∑ r : Fin (W + 1), H n r • e (n + W - r)) (n : ℕ) :
    stackState e W (n + 1) = companionStep (H n) (stackState e W n) := by
  funext r
  simp only [stackState, companionStep]
  split_ifs with h
  · rw [h, Nat.sub_zero, show n + 1 + W = n + W + 1 by omega, he n]
  · congr 1
    have := r.isLt
    omega

end Lift

/-- A `k`-periodic sequence is unchanged by a whole number of laps. -/
theorem periodic_shift {X : Type*} (f : ℕ → X) {k : ℕ} (hf : ∀ n, f (n + k) = f n) (i n : ℕ) :
    f (i * k + n) = f n := by
  induction i with
  | zero => simp
  | succ i ih => rw [show (i + 1) * k + n = i * k + n + k by ring, hf, ih]

/-- **The periodic one-lap map** (`RC-G-LINEAR-RECURRENCE` (c), Floquet).  If
the coefficients are `k`-periodic, one lap from `ik` to `(i+1)k` is the fixed
affine map with monodromy `M₀ = Φ(k, 0)` and offset `c₀ = ∑_{j<k} Φ(k, j+1) b_j`. -/
theorem periodic_one_lap (A : ℕ → R) (b z : ℕ → M) (k : ℕ) (hA : ∀ n, A (n + k) = A n)
    (hb : ∀ n, b (n + k) = b n) (hz : ∀ n, z (n + 1) = A n • z n + b n) (i : ℕ) :
    z ((i + 1) * k) = transition A k 0 • z (i * k) + ∑ j ∈ range k, transition A k (j + 1) • b j := by
  have hA' : (fun n => A (i * k + n)) = A := funext (periodic_shift A hA i)
  have h := variation_of_constants (fun n => A (i * k + n)) (fun n => b (i * k + n))
    (fun n => z (i * k + n)) k (fun n _ => by simp only [← add_assoc]; exact hz (i * k + n))
  rw [hA'] at h
  simp only [periodic_shift b hb i, add_zero] at h
  rw [show (i + 1) * k = i * k + k by ring]
  exact h

/-- **Block elimination** (`RC-G-LINEAR-RECURRENCE` (d)).  For the coupled law
`a_{n+1} = α a_n + b_d + β(r_n)`, `r_{n+1} = B r_n + g_n` with an additive read
`β`, the scalar law carries the exact memory term
`β(B^n r_0) + ∑_{j<n} β(B^(n-1-j) g_j)`; in the reconciliation `g_j = c a_j + b_⊥`. -/
theorem block_elimination {S : Type*} [Ring S] (α bd : S) (β : M →+ S) (B : R)
    (a : ℕ → S) (r g : ℕ → M) (ha : ∀ n, a (n + 1) = α * a n + bd + β (r n))
    (hr : ∀ n, r (n + 1) = B • r n + g n) (n : ℕ) :
    a (n + 1) = α * a n + bd + β (B ^ n • r 0) + ∑ j ∈ range n, β (B ^ (n - (j + 1)) • g j) := by
  rw [ha n, variation_of_constants_const B g r hr n, map_add, map_sum]
  abel

end VerificationKernel.Mechanics.Recovered

end
