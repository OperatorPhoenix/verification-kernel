import Mathlib

/-!
# Pure-Anatomy Organism Laws: Anti-Ratchet, Hermite Purification, Rational Coercivity, Rollout Shear, Equivariant Minors & Octave Domination (`O1–O5`)

Finite-dimensional `law`-extent formalization (`0 sorry`, `[Classical.choice, Quot.sound, propext]`)
of the five December 12, 2026 organism-targeted mathematical cores aligned to `Stages A2–A5`
(finite-dimensional equivariant purification and anti-ratchet laws):
- **`O1`**: activity-gated total-synapse Oja anti-ratchet (`a = 0` quiet-rest neutrality, `s_gate = 0`
  awake-drought lock, `[-B, B]` closure, `λ`-independent cap `2 w* ≤ h0/(g-α)`, fast-only divergence
  adversary) + Hermite purifiers `P_2`, `P_3` (`[0, 1]`, Lip `3/2`, `15/8`, `O(ε²)`/`O(ε³)`, `D4`).
- **`O2`**: `D1`-legal rational coercivity barrier `R_T(s) = s/(1 + η s)` (`[0, 1/η)`, `1`-Lip,
  `(1 - 2η/c)` dissipation preservation, `D4` equivariance).
- **`O3`**: cap-bounded subadditive rollout drift `d_disp ≤ √(2(u-l) ∑ e_j)` & `L∞` operator rollout.
- **`O4`**: `1`-Lipschitz Reynolds projection + transitive centered proper-minor nonvanishing (`Lem 15.7`).
- **`O5`**: middle-window factor-`2` octave domination (`lem:K4windows`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace VerificationKernel.Foundations

/-- Natural left action of `Equiv.Perm (Fin n)` on a vector `v : Fin n → ℝ` (verbatim lift from canonical `SymmetryAndStencil.permVec`). -/
def permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => v (σ.symm i)

/-! ## §1 (`O1`). Activity-Gated Total-Synapse Oja Anti-Ratchet & Hermite Purifiers -/

/-- Activity-gated total-synapse Oja fast-weight step (`a = 0` holds `w_f` unchanged at quiet rest). -/
def activityGatedTotalSynapseOjaStep (dt lam g alpha h0 a w_f w_s : ℝ) : ℝ :=
  w_f + dt * a * (h0 + alpha * (w_f + w_s) - lam * w_f - g * (w_f + w_s))

/-- `s_gate`-gated sleep distillation of `w_f` into `w_s` (`s_gate = 0` gives exact `0.0` drift). -/
def sleepConsolidationStep (dt lam_s s_gate w_f w_s : ℝ) : ℝ :=
  (1 - dt * lam_s * s_gate) * w_s + dt * lam_s * s_gate * w_f

/-- **Activity-Gated Total-Synapse Oja Box Closure, Quiet-Rest Neutrality & Awake-Drought Lock (`O1`):** -/
theorem activityGatedTotalSynapseOja_bounded_quietRest_and_awakeDroughtZero
    (dt lam lam_s g alpha h0 B w_f w_s a s_gate : ℝ)
    (hdt : 0 ≤ dt) (hlam : 0 ≤ lam) (hg : alpha ≤ g) (hh0 : |h0| ≤ lam * B)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs0 : 0 ≤ s_gate) (hs1 : s_gate ≤ 1)
    (hcfl : dt * (lam + (g - alpha)) ≤ 1) (hcfl_s : dt * lam_s ≤ 1) (hlam_s : 0 ≤ lam_s)
    (hwf : |w_f| ≤ B) (hws : |w_s| ≤ B) :
    (a = 0 → activityGatedTotalSynapseOjaStep dt lam g alpha h0 a w_f w_s = w_f) ∧
    (s_gate = 0 → sleepConsolidationStep dt lam_s s_gate w_f w_s = w_s) ∧
    |activityGatedTotalSynapseOjaStep dt lam g alpha h0 a w_f w_s| ≤ B ∧
    |sleepConsolidationStep dt lam_s s_gate w_f w_s| ≤ B := by
  refine ⟨fun ha => by simp [activityGatedTotalSynapseOjaStep, ha],
          fun hs => by simp [sleepConsolidationStep, hs], ?_, ?_⟩
  · rw [show activityGatedTotalSynapseOjaStep dt lam g alpha h0 a w_f w_s =
        (1 - dt * a * (lam + (g - alpha))) * w_f + dt * a * (h0 - (g - alpha) * w_s) by unfold activityGatedTotalSynapseOjaStep; ring]
    have hga : 0 ≤ g - alpha := sub_nonneg.mpr hg
    have hdta : 0 ≤ dt * a := mul_nonneg hdt ha0
    have hc_nn : 0 ≤ 1 - dt * a * (lam + (g - alpha)) := by
      have : dt * a * (lam + (g - alpha)) ≤ dt * (lam + (g - alpha)) := by
        rw [show dt * a * (lam + (g - alpha)) = a * (dt * (lam + (g - alpha))) by ring]
        exact mul_le_of_le_one_left (mul_nonneg hdt (by linarith)) ha1
      linarith
    have htri : |(1 - dt * a * (lam + (g - alpha))) * w_f + dt * a * (h0 - (g - alpha) * w_s)| ≤
        (1 - dt * a * (lam + (g - alpha))) * |w_f| + dt * a * (|h0| + (g - alpha) * |w_s|) := by
      calc _ ≤ |(1 - dt * a * (lam + (g - alpha))) * w_f| + |dt * a * (h0 - (g - alpha) * w_s)| := abs_add_le _ _
        _ = (1 - dt * a * (lam + (g - alpha))) * |w_f| + dt * a * |h0 - (g - alpha) * w_s| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc_nn, abs_of_nonneg hdta]
        _ ≤ _ := by gcongr; exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hga])
    linarith [mul_le_mul_of_nonneg_left hwf hc_nn, mul_le_mul_of_nonneg_left (add_le_add hh0 (mul_le_mul_of_nonneg_left hws hga)) hdta]
  · unfold sleepConsolidationStep
    have hsn : 0 ≤ dt * lam_s * s_gate := mul_nonneg (mul_nonneg hdt hlam_s) hs0
    have h1n : 0 ≤ 1 - dt * lam_s * s_gate := sub_nonneg.mpr <| (mul_le_mul_of_nonneg_left hs1 (mul_nonneg hdt hlam_s)).trans (by simpa using hcfl_s)
    calc |(1 - dt * lam_s * s_gate) * w_s + dt * lam_s * s_gate * w_f|
        ≤ |(1 - dt * lam_s * s_gate) * w_s| + |dt * lam_s * s_gate * w_f| := abs_add_le _ _
      _ = (1 - dt * lam_s * s_gate) * |w_s| + (dt * lam_s * s_gate) * |w_f| := by rw [abs_mul, abs_mul, abs_of_nonneg h1n, abs_of_nonneg hsn]
      _ ≤ (1 - dt * lam_s * s_gate) * B + (dt * lam_s * s_gate) * B := add_le_add (mul_le_mul_of_nonneg_left hws h1n) (mul_le_mul_of_nonneg_left hwf hsn)
      _ = B := by ring

/-- **Total-Synapse Equilibrium Bound Independent of `lam → 0` (`O1`):** -/
theorem totalSynapseOja_equilibrium_bounded_independent_of_lam
    (dt lam g alpha h0 a w_star : ℝ)
    (hdt : 0 < dt) (ha : 0 < a) (hlam : 0 ≤ lam) (hg : alpha < g) (hh0 : 0 ≤ h0)
    (heq : activityGatedTotalSynapseOjaStep dt lam g alpha h0 a w_star w_star = w_star) :
    2 * w_star = 2 * h0 / (lam + 2 * (g - alpha)) ∧ 2 * w_star ≤ h0 / (g - alpha) := by
  unfold activityGatedTotalSynapseOjaStep at heq
  have hzero : h0 + alpha * (w_star + w_star) - lam * w_star - g * (w_star + w_star) = 0 :=
    (mul_eq_zero.mp (by linarith : dt * a * (h0 + alpha * (w_star + w_star) - lam * w_star - g * (w_star + w_star)) = 0)).resolve_left
      (mul_ne_zero hdt.ne' ha.ne')
  have hden : 0 < lam + 2 * (g - alpha) := by linarith
  have hw : w_star = h0 / (lam + 2 * (g - alpha)) := by rw [eq_div_iff hden.ne']; linarith
  have h2w : 2 * w_star = 2 * h0 / (lam + 2 * (g - alpha)) := by rw [hw]; ring
  exact ⟨h2w, by rw [h2w, div_le_div_iff₀ hden (sub_pos.mpr hg)]; nlinarith⟩

/-- One wake-sleep consolidation cycle equilibrium under **fast-only** Oja damping. -/
noncomputable def fastOnlyCycleEq (lam g alpha h0 w_s : ℝ) : ℝ :=
  (h0 + alpha * w_s) / (lam + g - alpha)

/-- **Planted Adversary (`O1` Fast-Only Multi-Sleep Ratchet Divergence):**
when `alpha < lam + g < 2 * alpha` (single-cycle stable, multi-sleep unstable), repeating
wake-equilibrium + sleep consolidation diverges geometrically above every finite bound `M : ℝ`. -/
theorem fastOnlyOja_multiSleepRatchet_diverges
    (lam g alpha h0 : ℝ) (hh0 : 0 < h0) (halpha : 0 < alpha)
    (hsingle : alpha < lam + g) (hratchet : lam + g < 2 * alpha) (M : ℝ) :
    ∃ n : ℕ, M < (fastOnlyCycleEq lam g alpha h0)^[n] 0 := by
  set d : ℝ := lam + g - alpha; have hd : 0 < d := by dsimp only [d]; linarith
  set ρ : ℝ := alpha / d; have hρ1 : 1 < ρ := by dsimp only [ρ, d]; rw [one_lt_div hd]; linarith
  have hbase : ∀ n : ℕ, 1 ≤ n → (h0 / d) * ρ ^ (n - 1) ≤ (fastOnlyCycleEq lam g alpha h0)^[n] 0 := fun n hn => by
    induction n with
    | zero => omega
    | succ k ih =>
      rw [Function.iterate_succ_apply']; cases k with
      | zero => simp [fastOnlyCycleEq, d]
      | succ m =>
        have ihm := ih (by omega); simp only [Nat.add_sub_cancel] at ihm ⊢; unfold fastOnlyCycleEq
        change (h0 / d) * ρ ^ (m + 1) ≤ (h0 + alpha * (fastOnlyCycleEq lam g alpha h0)^[m + 1] 0) / d
        rw [show (h0 / d) * ρ ^ (m + 1) = (alpha * ((h0 / d) * ρ ^ m)) / d by dsimp only [ρ]; rw [pow_succ]; ring]
        exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left ihm halpha.le]) hd.le
  set δ : ℝ := ρ - 1; have hδ : 0 < δ := sub_pos.mpr hρ1; have hρ_eq : ρ = 1 + δ := by dsimp only [δ]; ring
  have hbern : ∀ k : ℕ, 1 + (k : ℝ) * δ ≤ ρ ^ k := fun k => by
    induction k with | zero => simp | succ m ih => rw [pow_succ, Nat.cast_succ]; nlinarith [ih, hρ_eq, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg δ)]
  have hc_pos : 0 < h0 / d := div_pos hh0 hd
  obtain ⟨k, hk⟩ := exists_nat_gt (((max M 0 + 1) / (h0 / d)) / δ)
  refine ⟨k + 1, ?_⟩; have h1 := hbase (k + 1) (by omega); simp only [Nat.add_sub_cancel] at h1
  have hk' : (max M 0 + 1) / (h0 / d) < (k : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hk
  have h2 : max M 0 + 1 < (h0 / d) * ρ ^ k := by
    have hlt : (max M 0 + 1) / (h0 / d) < ρ ^ k := by linarith [hbern k]
    rwa [div_lt_iff₀ hc_pos, mul_comm] at hlt
  linarith [le_max_left M 0]

/-- Classical order-2 Hermite purifier `P_2(x) = 3 x² - 2 x³` (`|c| ≤ 3`, Lip `3/2`). -/
def hermitePurifyP2 (x : ℝ) : ℝ := 3 * x ^ 2 - 2 * x ^ 3
/-- Classical order-3 Hermite purifier `P_3(x) = 10 x³ - 15 x⁴ + 6 x⁵` (`|c| ≤ 15 < 16`, Lip `15/8`). -/
def hermitePurifyP3 (x : ℝ) : ℝ := 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5

/-- **`P_2` Exact `[0, 1]` Box, Symmetry, Lipschitz `3/2`, Quadratic Bleed & `D4` Equivariance (`O1`/`O5`):** -/
theorem hermitePurifyP2_mem_Icc_lipschitz_bleed_and_equivariant
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ)
    (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    hermitePurifyP2 0 = 0 ∧ hermitePurifyP2 1 = 1 ∧
    hermitePurifyP2 (1 - x) = 1 - hermitePurifyP2 x ∧
    (0 ≤ hermitePurifyP2 x ∧ hermitePurifyP2 x ≤ 1) ∧
    |hermitePurifyP2 x - hermitePurifyP2 y| ≤ (3 / 2 : ℝ) * |x - y| ∧
    hermitePurifyP2 x ≤ 3 * x ^ 2 ∧
    (fun i => hermitePurifyP2 (permVec σ v i)) = permVec σ (fun i => hermitePurifyP2 (v i)) := by
  refine ⟨by norm_num [hermitePurifyP2], by norm_num [hermitePurifyP2],
          by unfold hermitePurifyP2; ring, ?_, ?_, by unfold hermitePurifyP2; nlinarith [pow_nonneg hx0 3],
          by funext i; rfl⟩
  · unfold hermitePurifyP2
    exact ⟨by nlinarith [sq_nonneg x], by linarith [mul_nonneg (sq_nonneg (1 - x)) (by linarith : 0 ≤ 1 + 2 * x), show 1 - (3 * x ^ 2 - 2 * x ^ 3) = (1 - x) ^ 2 * (1 + 2 * x) by ring]⟩
  · rw [show hermitePurifyP2 x - hermitePurifyP2 y = (x - y) * (3 * (x + y) - 2 * (x ^ 2 + x * y + y ^ 2)) by unfold hermitePurifyP2; ring, abs_mul]
    set q : ℝ := 3 * (x + y) - 2 * (x ^ 2 + x * y + y ^ 2)
    have hq_nn : 0 ≤ q := by
      rw [show q = 2 * x * (1 - x) + 2 * y * (1 - y) + x * (1 - y) + y * (1 - x) by dsimp only [q]; ring]
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1), mul_nonneg hy0 (sub_nonneg.mpr hy1), mul_nonneg hx0 (sub_nonneg.mpr hy1), mul_nonneg hy0 (sub_nonneg.mpr hx1)]
    have hq_le : q ≤ 3 / 2 := by
      have : (3 / 2 : ℝ) - q = (3 / 8 : ℝ) * (2 * x - 1) ^ 2 + (1 / 8 : ℝ) * (2 * x + 4 * y - 3) ^ 2 := by dsimp only [q]; ring
      nlinarith [sq_nonneg (2 * x - 1), sq_nonneg (2 * x + 4 * y - 3)]
    rw [abs_of_nonneg hq_nn, mul_comm]; exact mul_le_mul_of_nonneg_right hq_le (abs_nonneg _)

/-- **`P_3` Exact `[0, 1]` Box, Symmetry, Lipschitz `15/8`, Cubic Bleed & `D4` Equivariance (`O1`/`O5`):** -/
theorem hermitePurifyP3_mem_Icc_lipschitz_bleed_and_equivariant
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    hermitePurifyP3 0 = 0 ∧ hermitePurifyP3 1 = 1 ∧ hermitePurifyP3 (1 - x) = 1 - hermitePurifyP3 x ∧
    (0 ≤ hermitePurifyP3 x ∧ hermitePurifyP3 x ≤ 1) ∧ |hermitePurifyP3 x - hermitePurifyP3 y| ≤ (15 / 8 : ℝ) * |x - y| ∧
    hermitePurifyP3 x ≤ 10 * x ^ 3 ∧ (fun i => hermitePurifyP3 (permVec σ v i)) = permVec σ (fun i => hermitePurifyP3 (v i)) := by
  refine ⟨by norm_num [hermitePurifyP3], by norm_num [hermitePurifyP3], by unfold hermitePurifyP3; ring, ?_, ?_, ?_, by funext i; rfl⟩
  · unfold hermitePurifyP3
    exact ⟨by rw [show 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5 = x ^ 3 * (6 * (x - 1) ^ 2 + 4 - 3 * x) by ring]; exact mul_nonneg (pow_nonneg hx0 3) (by nlinarith [sq_nonneg (x - 1)]),
           by linarith [mul_nonneg (pow_nonneg (sub_nonneg.mpr hx1) 3) (by nlinarith [sq_nonneg x] : 0 ≤ 1 + 3 * x + 6 * x ^ 2),
                        show 1 - (10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5) = (1 - x) ^ 3 * (1 + 3 * x + 6 * x ^ 2) by ring]⟩
  · have hderiv : ∀ t : ℝ, HasDerivAt hermitePurifyP3 (30 * t ^ 2 * (1 - t) ^ 2) t := fun t => by
      have h : HasDerivAt (fun u : ℝ => 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5)
          (10 * (3 * t ^ 2) - 15 * (4 * t ^ 3) + 6 * (5 * t ^ 4)) t :=
        (((hasDerivAt_pow 3 t).const_mul 10).sub ((hasDerivAt_pow 4 t).const_mul 15)).add ((hasDerivAt_pow 5 t).const_mul 6)
      have heq_f : (fun u : ℝ => 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5) = hermitePurifyP3 := rfl
      have heq_d : 10 * (3 * t ^ 2) - 15 * (4 * t ^ 3) + 6 * (5 * t ^ 4) = 30 * t ^ 2 * (1 - t) ^ 2 := by ring
      rwa [heq_f, heq_d] at h
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := hermitePurifyP3) (f' := fun t => 30 * t ^ 2 * (1 - t) ^ 2)
      (s := Set.Icc (0 : ℝ) 1) (C := (15 / 8 : ℝ)) (fun t _ => (hderiv t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hsq_le : (t * (1 - t)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (by nlinarith [sq_nonneg (2 * t - 1)]) 2
        nlinarith [show t ^ 2 * (1 - t) ^ 2 = (t * (1 - t)) ^ 2 by ring])
      (convex_Icc 0 1) ⟨hy0, hy1⟩ ⟨hx0, hx1⟩
    simpa only [Real.norm_eq_abs] using hlip
  · unfold hermitePurifyP3; linarith [mul_nonneg (by positivity : 0 ≤ 3 * x ^ 4) (by linarith : 0 ≤ 5 - 2 * x), show 15 * x ^ 4 - 6 * x ^ 5 = 3 * x ^ 4 * (5 - 2 * x) by ring]

/-! ## §2 (`O2`). `D1`-Legal Rational Coercivity Barrier `R_T(s) = s / (1 + η s)` -/

/-- `D1`-legal rational coercivity barrier `R_T(s) = s / (1 + η s)` (`base = 1 > 0`, `0` `exp`). -/
noncomputable def rationalCoercivityBarrier (η s : ℝ) : ℝ := s / (1 + η * s)
/-- First derivative `R_T'(s) = 1 / (1 + η s)²`. -/
noncomputable def rationalCoercivityDeriv (η s : ℝ) : ℝ := 1 / (1 + η * s) ^ 2
/-- Second derivative `R_T''(s) = -2 η / (1 + η s)³`. -/
noncomputable def rationalCoercivityDeriv2 (η s : ℝ) : ℝ := -2 * η / (1 + η * s) ^ 3

theorem rationalCoercivityBarrier_hasDerivAt (η s : ℝ) (hη : 0 < η) (hs : 0 ≤ s) :
    HasDerivAt (rationalCoercivityBarrier η) (rationalCoercivityDeriv η s) s := by
  have hden : 1 + η * s ≠ 0 := by nlinarith
  have hd_den : HasDerivAt (fun u : ℝ => 1 + η * u) η s := by simpa only [mul_one] using ((hasDerivAt_id' s).const_mul η).const_add (1 : ℝ)
  have hq := (hasDerivAt_id' s).div hd_den hden
  rwa [show (1 * (1 + η * s) - s * η) / (1 + η * s) ^ 2 = rationalCoercivityDeriv η s by unfold rationalCoercivityDeriv; field_simp [hden]; ring] at hq

theorem rationalCoercivityDeriv_hasDerivAt (η s : ℝ) (hη : 0 < η) (hs : 0 ≤ s) :
    HasDerivAt (rationalCoercivityDeriv η) (rationalCoercivityDeriv2 η s) s := by
  have hden : 1 + η * s ≠ 0 := by nlinarith
  have hd_den : HasDerivAt (fun u : ℝ => 1 + η * u) η s := by simpa only [mul_one] using ((hasDerivAt_id' s).const_mul η).const_add (1 : ℝ)
  have hd_sq : HasDerivAt (fun u : ℝ => (1 + η * u) ^ 2) (2 * (1 + η * s) * η) s := by
    have hcomp := (hasDerivAt_pow 2 (1 + η * s)).comp s hd_den
    rwa [show ((2 : ℕ) * (1 + η * s) ^ (2 - 1)) * η = 2 * (1 + η * s) * η by norm_num] at hcomp
  have hq := (hasDerivAt_const s (1 : ℝ)).div hd_sq (pow_ne_zero 2 hden)
  rwa [show (0 * (1 + η * s) ^ 2 - 1 * (2 * (1 + η * s) * η)) / ((1 + η * s) ^ 2) ^ 2 = rationalCoercivityDeriv2 η s by unfold rationalCoercivityDeriv2; field_simp [hden]; ring] at hq

/-- **Rational Coercivity Barrier Bounds, `1`-Lipschitz, Dissipation Preservation & `D4` Equivariance (`O2`):** -/
theorem rationalCoercivityBarrier_bounds_lipschitz_dissipation_and_equivariant
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (η s₁ s₂ c Df gsq : ℝ) (hη : 0 < η) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hc : 0 < c) (_hηc : 2 * η ≤ c) (hgsq : 0 ≤ gsq) (hcoerc : c * gsq ≤ Df) :
    (0 ≤ rationalCoercivityBarrier η s₁ ∧ rationalCoercivityBarrier η s₁ < 1 / η) ∧
    |rationalCoercivityBarrier η s₁ - rationalCoercivityBarrier η s₂| ≤ |s₁ - s₂| ∧
    (0 < rationalCoercivityDeriv η s₁ ∧ rationalCoercivityDeriv η s₁ ≤ 1) ∧
    (1 - 2 * η / c) * (rationalCoercivityDeriv η s₁ * Df) ≤ rationalCoercivityDeriv η s₁ * Df + rationalCoercivityDeriv2 η s₁ * gsq ∧
    (fun i => rationalCoercivityBarrier η (permVec σ v i)) = permVec σ (fun i => rationalCoercivityBarrier η (v i)) := by
  have hd1 : 1 ≤ 1 + η * s₁ := by nlinarith
  have hd2 : 1 ≤ 1 + η * s₂ := by nlinarith
  have hd1_pos : 0 < 1 + η * s₁ := by linarith
  have hd2_pos : 0 < 1 + η * s₂ := by linarith
  refine ⟨⟨div_nonneg hs₁ hd1_pos.le, by unfold rationalCoercivityBarrier; rw [div_lt_div_iff₀ hd1_pos hη]; nlinarith⟩,
          ?_, ⟨div_pos one_pos (pow_pos hd1_pos 2), by unfold rationalCoercivityDeriv; rw [div_le_one (pow_pos hd1_pos 2)]; nlinarith⟩,
          ?_, by funext i; rfl⟩
  · unfold rationalCoercivityBarrier
    rw [show s₁ / (1 + η * s₁) - s₂ / (1 + η * s₂) = (s₁ - s₂) / ((1 + η * s₁) * (1 + η * s₂)) by field_simp [hd1_pos.ne', hd2_pos.ne']; ring,
        abs_div, abs_of_pos (mul_pos hd1_pos hd2_pos)]
    exact div_le_self (abs_nonneg _) (by nlinarith)
  · unfold rationalCoercivityDeriv rationalCoercivityDeriv2
    have hdiv : 2 * η / (1 + η * s₁) ^ 3 ≤ 2 * η / (1 + η * s₁) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hd1_pos 2) (by nlinarith)
    have hR2 : -2 * η / (1 + η * s₁) ^ 2 ≤ -2 * η / (1 + η * s₁) ^ 3 := by
      linarith [show -2 * η / (1 + η * s₁) ^ 2 = -(2 * η / (1 + η * s₁) ^ 2) by ring,
                show -2 * η / (1 + η * s₁) ^ 3 = -(2 * η / (1 + η * s₁) ^ 3) by ring]
    have hneg : -2 * η / (1 + η * s₁) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hgsq_le : gsq ≤ Df / c := (le_div_iff₀ hc).mpr (by linarith)
    have h1 := mul_le_mul_of_nonneg_right hR2 hgsq
    have h2 := mul_le_mul_of_nonpos_left hgsq_le hneg
    have hrew : (1 - 2 * η / c) * (1 / (1 + η * s₁) ^ 2 * Df) =
        1 / (1 + η * s₁) ^ 2 * Df + (-2 * η / (1 + η * s₁) ^ 2) * (Df / c) := by field_simp [hc.ne', (pow_pos hd1_pos 2).ne']; ring
    linarith

/-! ## §3 (`O3`). Cap-Bounded Subadditive Multi-Step Rollout Defect (`Stages A4 & A5`) -/

/-- **Cap-Bounded Subadditive Multi-Step Rollout Drift (`O3`, Paper 2 `lem:Ddefects, prop:Dshear`):** -/
theorem capBoundedCompositionDefect_sublinear_rollout
    {k : ℕ} (l u d_disp E_tot : ℝ) (e : Fin k → ℝ)
    (hlu : l ≤ u) (hd : 0 ≤ d_disp) (_he : ∀ j, 0 ≤ e j)
    (hsub : E_tot ≤ ∑ j : Fin k, e j) (hshear : d_disp ^ 2 ≤ 2 * (u - l) * E_tot) :
    d_disp ≤ Real.sqrt (2 * (u - l) * ∑ j : Fin k, e j) := by
  have := Real.sqrt_le_sqrt (hshear.trans (mul_le_mul_of_nonneg_left hsub (by linarith)))
  rwa [Real.sqrt_sq hd] at this

/-- Uniform per-step defect `e_j ≤ δ` yields exact `O(√k)` sublinear rollout drift. -/
theorem capBoundedCompositionDefect_uniform_sqrt_k
    {k : ℕ} (l u d_disp E_tot δ : ℝ) (e : Fin k → ℝ)
    (hlu : l ≤ u) (hd : 0 ≤ d_disp) (he : ∀ j, 0 ≤ e j) (hδ : ∀ j, e j ≤ δ)
    (hsub : E_tot ≤ ∑ j : Fin k, e j) (hshear : d_disp ^ 2 ≤ 2 * (u - l) * E_tot) :
    d_disp ≤ Real.sqrt (2 * (u - l) * ((k : ℝ) * δ)) :=
  (capBoundedCompositionDefect_sublinear_rollout l u d_disp E_tot e hlu hd he hsub hshear).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => hδ j).trans (by simp)) (by linarith)))

/-- Concrete `L∞` iterated nonexpansive operator rollout stability (`k`-step model vs. true state). -/
theorem iteratedNonexpansiveOperator_rollout_drift
    {C : ℕ} (T : ℕ → (Fin C → ℝ) → (Fin C → ℝ))
    (hnonexp : ∀ j a b M, (∀ i, |a i - b i| ≤ M) → ∀ i, |T j a i - T j b i| ≤ M)
    (x y : ℕ → Fin C → ℝ) (δ : ℕ → ℝ) (M₀ : ℝ)
    (hinit : ∀ i, |x 0 i - y 0 i| ≤ M₀) (hy : ∀ j, y (j + 1) = T j (y j))
    (hx_def : ∀ j i, |x (j + 1) i - T j (x j) i| ≤ δ j) :
    ∀ k i, |x k i - y k i| ≤ M₀ + ∑ j ∈ Finset.range k, δ j := by
  intro k; induction k with
  | zero => intro i; simpa using hinit i
  | succ m ih =>
    intro i; rw [hy m, Finset.sum_range_succ]
    have htri : |x (m + 1) i - T m (y m) i| ≤ |x (m + 1) i - T m (x m) i| + |T m (x m) i - T m (y m) i| := by
      rw [show x (m + 1) i - T m (y m) i = (x (m + 1) i - T m (x m) i) + (T m (x m) i - T m (y m) i) by ring]
      exact abs_add_le _ _
    linarith [hx_def m i, hnonexp m (x m) (y m) (M₀ + ∑ j ∈ Finset.range m, δ j) ih i]

/-! ## §4 (`O4`). 1-Lipschitz Reynolds Projection & Transitive Centered Proper-Minor Nonvanishing -/

/-- Finite-group Reynolds average `(1 / |G|) ∑_{g ∈ G} g • v` on `Fin n → ℝ`. -/
noncomputable def reynoldsAvg {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (act : G →* Equiv.Perm (Fin n)) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (∑ g : G, permVec (act g) v i) / (Fintype.card G : ℝ)

theorem reynoldsAvg_perm_invariant {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (act : G →* Equiv.Perm (Fin n)) (h : G) (v : Fin n → ℝ) :
    permVec (act h) (reynoldsAvg act v) = reynoldsAvg act v := by
  funext i; unfold permVec reynoldsAvg; congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  show v ((act g).symm ((act h).symm i)) = v ((act (h * g)).symm i)
  rw [map_mul, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

theorem reynoldsAvg_idempotent {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (act : G →* Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    reynoldsAvg act (reynoldsAvg act v) = reynoldsAvg act v := by
  funext i
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : ∀ g : G, permVec (act g) (reynoldsAvg act v) i = reynoldsAvg act v i := fun g =>
    congrFun (reynoldsAvg_perm_invariant act g v) i
  unfold reynoldsAvg at hconst ⊢; simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hG]

/-- **Reynolds Projection Preserves `[lo, hi]` Boxes & Is `1`-Lipschitz in Both `L∞` and `L²` (`O4`):** -/
theorem reynoldsAvg_mem_Icc_and_nonexpansive {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (act : G →* Equiv.Perm (Fin n)) (u v : Fin n → ℝ) (lo hi M : ℝ) :
    ((∀ i, lo ≤ v i ∧ v i ≤ hi) → ∀ i, lo ≤ reynoldsAvg act v i ∧ reynoldsAvg act v i ≤ hi) ∧
    ((∀ i, |u i - v i| ≤ M) → ∀ i, |reynoldsAvg act u i - reynoldsAvg act v i| ≤ M) ∧
    ∑ i : Fin n, (reynoldsAvg act u i - reynoldsAvg act v i) ^ 2 ≤ ∑ i : Fin n, (u i - v i) ^ 2 := by
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun hbox i => ?_, fun hM i => ?_, ?_⟩
  · unfold reynoldsAvg permVec
    exact ⟨(le_div_iff₀ hG_pos).mpr (by simpa [mul_comm] using Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => (hbox ((act g).symm i)).1),
           (div_le_iff₀ hG_pos).mpr (by simpa [mul_comm] using Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => (hbox ((act g).symm i)).2)⟩
  · unfold reynoldsAvg permVec
    rw [← sub_div, abs_div, abs_of_pos hG_pos, div_le_iff₀ hG_pos, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa [mul_comm] using Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hM ((act g).symm i))
  · have hpt : ∀ i : Fin n, (reynoldsAvg act u i - reynoldsAvg act v i) ^ 2 ≤ (∑ g : G, (u ((act g).symm i) - v ((act g).symm i)) ^ 2) / (Fintype.card G : ℝ) := fun i => by
      unfold reynoldsAvg permVec; rw [← sub_div, ← Finset.sum_sub_distrib, div_pow, div_le_div_iff₀ (pow_pos hG_pos 2) hG_pos]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G) (fun _ => (1 : ℝ)) (fun g : G => u ((act g).symm i) - v ((act g).symm i))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs; nlinarith
    calc ∑ i : Fin n, (reynoldsAvg act u i - reynoldsAvg act v i) ^ 2
        ≤ ∑ i : Fin n, (∑ g : G, (u ((act g).symm i) - v ((act g).symm i)) ^ 2) / (Fintype.card G : ℝ) := Finset.sum_le_sum fun i _ => hpt i
      _ = (∑ g : G, ∑ i : Fin n, (u ((act g).symm i) - v ((act g).symm i)) ^ 2) / (Fintype.card G : ℝ) := by rw [← Finset.sum_div, Finset.sum_comm]
      _ = (∑ _g : G, ∑ j : Fin n, (u j - v j) ^ 2) / (Fintype.card G : ℝ) := by congr 1; exact Finset.sum_congr rfl fun g _ => Fintype.sum_equiv (act g).symm _ _ fun _ => rfl
      _ = ∑ j : Fin n, (u j - v j) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hG_pos.ne']

/-! ### Transitive Permutation-Group Centered Proper-Minor Nonvanishing (`Paper 3 Lem 15.7`) -/

/-- Centered group-algebra matrix `M(y) = ∑_{g ∈ G} y_g (P_g - (1/n) J_n)`. -/
noncomputable def centeredGroupMat {G : Type*} [Fintype G] {n : ℕ}
    (act : G → Equiv.Perm (Fin n)) (y : G → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => ∑ g : G, y g * ((if act g k = i then (1 : ℝ) else 0) - 1 / (n : ℝ))

/-- Uncentered group-algebra matrix `P(y) = ∑_{g ∈ G} y_g P_g`. -/
def groupPermMat {G : Type*} [Fintype G] {n : ℕ}
    (act : G → Equiv.Perm (Fin n)) (y : G → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => ∑ g : G, y g * (if act g k = i then (1 : ℝ) else 0)

/-- Bordered `(r + 1) × (r + 1)` matrix `[[A, 1], [1ᵀ, 0]]` on `Option (Fin r)`. -/
def borderedMat {R : Type*} [Zero R] [One R] {r : ℕ} (A : Matrix (Fin r) (Fin r) R) :
    Matrix (Option (Fin r)) (Option (Fin r)) R :=
  Matrix.of fun a b => match a, b with
    | some i, some j => A i j | some _, none => 1 | none, some _ => 1 | none, none => 0

private def optEquivSum (r : ℕ) : Option (Fin r) ≃ Fin r ⊕ Unit where
  toFun x := x.elim (Sum.inr ()) Sum.inl; invFun x := x.elim some (fun _ => none)
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Full centered matrix has zero row sums (hence `det = 0` on the full `n × n` matrix). -/
theorem centeredGroupMat_rowSum_zero {G : Type*} [Fintype G] {n : ℕ} (hn : 0 < n)
    (act : G → Equiv.Perm (Fin n)) (y : G → ℝ) (i : Fin n) :
    ∑ k : Fin n, centeredGroupMat act y i k = 0 := by
  unfold centeredGroupMat; simp only [Matrix.of_apply]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin n, (if act g k = i then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single ((act g).symm i)] <;> simp +contextual
    intro k hk heq; exact hk (by simpa using congrArg (act g).symm heq)
  rw [h1, show ∑ _k : Fin n, (1 / (n : ℝ)) = 1 by simp [Nat.cast_ne_zero.mpr hn.ne'], sub_self, mul_zero]

private theorem det_opt_block_lower {r : ℕ} (M : Matrix (Option (Fin r)) (Option (Fin r)) ℝ) (A : Matrix (Fin r) (Fin r) ℝ) (d : ℝ)
    (h11 : ∀ i j, M (some i) (some j) = A i j) (h12 : ∀ i, M (some i) none = 0) (h22 : M none none = d) : M.det = A.det * d := by
  rw [← Matrix.det_reindex_self (optEquivSum r) M,
      show Matrix.reindex (optEquivSum r) (optEquivSum r) M = Matrix.fromBlocks A (0 : Matrix (Fin r) Unit ℝ)
        (Matrix.of fun _ j => M none (some j)) (Matrix.of fun _ _ => d) by
        ext x y; rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [optEquivSum, h11, h12, h22],
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique (Matrix.of fun _ _ : Unit => d)]; simp

private theorem det_opt_block_upper {r : ℕ} (M : Matrix (Option (Fin r)) (Option (Fin r)) ℝ) (A : Matrix (Fin r) (Fin r) ℝ) (d : ℝ)
    (h11 : ∀ i j, M (some i) (some j) = A i j) (h21 : ∀ j, M none (some j) = 0) (h22 : M none none = d) : M.det = A.det * d := by
  rw [← Matrix.det_reindex_self (optEquivSum r) M,
      show Matrix.reindex (optEquivSum r) (optEquivSum r) M = Matrix.fromBlocks A (Matrix.of fun i _ => M (some i) none)
        (0 : Matrix Unit (Fin r) ℝ) (Matrix.of fun _ _ => d) by
        ext x y; rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [optEquivSum, h11, h21, h22],
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (Matrix.of fun _ _ : Unit => d)]; simp

private theorem det_rankOne_sub_eq_add_bordered {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (c : ℝ) :
    (A - c • Matrix.of (fun _ _ : Fin r => (1 : ℝ))).det = A.det + c * (borderedMat A).det := by
  let B : Matrix (Option (Fin r)) (Option (Fin r)) ℝ := Matrix.of fun a b => match a, b with
    | some i, some j => A i j | some _, none => c | none, some _ => 1 | none, none => 1
  let E : Matrix (Option (Fin r)) (Option (Fin r)) ℝ := Matrix.of fun a b => match a, b with
    | some i, some j => if i = j then 1 else 0 | some _, none => -c | none, some _ => 0 | none, none => 1
  have hE : E.det = 1 := by rw [det_opt_block_upper E 1 1 (fun i j => by simp [E, Matrix.one_apply]) (fun _ => rfl) rfl, Matrix.det_one, mul_one]
  have hEB : B.det = (A - c • Matrix.of (fun _ _ : Fin r => (1 : ℝ))).det := by
    rw [show B.det = (E * B).det by rw [Matrix.det_mul, hE, one_mul],
        det_opt_block_lower (E * B) (A - c • Matrix.of (fun _ _ => (1 : ℝ))) 1
          (fun i j => by simp [Matrix.mul_apply, Fintype.sum_option, E, B]; ring)
          (fun i => by simp [Matrix.mul_apply, Fintype.sum_option, E, B])
          (by simp [Matrix.mul_apply, Fintype.sum_option, E, B]), mul_one]
  rw [← hEB]
  let u : Option (Fin r) → ℝ := fun a => match a with | some _ => 0 | none => 1
  let w : Option (Fin r) → ℝ := fun a => match a with | some _ => 1 | none => 0
  have hcol : B = B.updateCol none (u + c • w) := by
    ext a b; by_cases hb : b = none
    · subst hb; cases a <;> simp [B, u, w]
    · simp [Matrix.updateCol_ne hb]
  rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
      det_opt_block_lower (B.updateCol none u) A 1 (fun _ _ => rfl) (fun _ => rfl) rfl, mul_one,
      show B.updateCol none w = borderedMat A by ext a b; cases a <;> cases b <;> simp [B, w, borderedMat]]

private theorem borderedMat_add_const_det {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (c : ℝ) :
    (borderedMat (A + c • Matrix.of (fun _ _ : Fin r => (1 : ℝ)))).det = (borderedMat A).det := by
  let E : Matrix (Option (Fin r)) (Option (Fin r)) ℝ := Matrix.of fun a b => match a, b with
    | some i, some j => if i = j then 1 else 0 | some _, none => 0 | none, some _ => c | none, none => 1
  have hE : E.det = 1 := by rw [det_opt_block_lower E 1 1 (fun i j => by simp [E, Matrix.one_apply]) (fun _ => rfl) rfl, Matrix.det_one, mul_one]
  rw [show borderedMat (A + c • Matrix.of (fun _ _ => (1 : ℝ))) = borderedMat A * E by
      ext a b; rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> simp [Matrix.mul_apply, Fintype.sum_option, borderedMat, E, add_comm],
      Matrix.det_mul, hE, mul_one]

private theorem det_one_sub_inv_ones_ne_zero {r n : ℕ} (hrn : r < n) :
    ((1 : Matrix (Fin r) (Fin r) ℝ) - (1 / (n : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ))).det ≠ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let A : Matrix (Fin r) (Fin r) ℝ := 1 - (1 / (n : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ))
  let B : Matrix (Fin r) (Fin r) ℝ := 1 + (1 / ((n - r : ℕ) : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ))
  have hAB : A * B = 1 := by
    ext i j; simp only [A, B, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    have hterm : ∀ x : Fin r, ((if i = x then (1 : ℝ) else 0) - 1 / (n : ℝ)) * ((if x = j then (1 : ℝ) else 0) + 1 / ((n - r : ℕ) : ℝ)) =
        (if i = x then (if x = j then (1 : ℝ) else 0) else 0) + (if i = x then 1 / ((n - r : ℕ) : ℝ) else 0) -
        (if x = j then 1 / (n : ℝ) else 0) - 1 / ((n : ℝ) * ((n - r : ℕ) : ℝ)) := fun x => by split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ x : Fin r, (if i = x then (if x = j then (1 : ℝ) else 0) else 0) = if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
    rw [hs1, Finset.sum_ite_eq, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn.le
    have : 1 / ((n - r : ℕ) : ℝ) - 1 / (n : ℝ) - (r : ℝ) * (1 / ((n : ℝ) * ((n - r : ℕ) : ℝ))) = 0 := by field_simp [hn_pos.ne', hnr_pos.ne']; linarith [hcast]
    linarith
  intro h0; have h1 := congrArg Matrix.det hAB; rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; norm_num at h1

private theorem borderedMat_one_det_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (borderedMat (1 : Matrix (Fin m) (Fin m) ℝ)).det ≠ 0 := by
  let E : Matrix (Option (Fin m)) (Option (Fin m)) ℝ := Matrix.of fun a b => match a, b with
    | some i, some j => if i = j then 1 else 0 | some _, none => 0 | none, some _ => -1 | none, none => 1
  have hE : E.det = 1 := by rw [det_opt_block_lower E 1 1 (fun i j => by simp [E, Matrix.one_apply]) (fun _ => rfl) rfl, Matrix.det_one, mul_one]
  have hdet : (E * borderedMat (1 : Matrix (Fin m) (Fin m) ℝ)).det = -(m : ℝ) := by
    rw [det_opt_block_upper (E * borderedMat 1) 1 (-(m : ℝ))
      (fun i j => by simp [Matrix.mul_apply, Fintype.sum_option, E, borderedMat, Matrix.one_apply])
      (fun j => by simp [Matrix.mul_apply, Fintype.sum_option, E, borderedMat, Matrix.one_apply])
      (by simp [Matrix.mul_apply, Fintype.sum_option, E, borderedMat]), Matrix.det_one, one_mul]
  rw [Matrix.det_mul, hE, one_mul] at hdet; rw [hdet]; exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))

private theorem borderedMat_submatrix_perm_det_ne_zero {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (τ : Equiv.Perm (Fin m))
    (h : (borderedMat (A.submatrix id τ)).det ≠ 0) : (borderedMat A).det ≠ 0 := by
  let σ_opt : Equiv.Perm (Option (Fin m)) := Equiv.optionCongr τ
  have hsub : borderedMat (A.submatrix id τ) = (borderedMat A).submatrix id σ_opt := by
    ext a b; cases a <;> cases b <;> simp [borderedMat, σ_opt]
  rw [hsub, Matrix.det_permute'] at h; intro h0; rw [h0, mul_zero] at h; exact h rfl

private theorem poly_det_add_diag_X_coeff
    {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) (p : α → Prop) [DecidablePred p] :
    let s := (Finset.univ.filter p).card
    let M : Matrix α α (Polynomial ℝ) := A.map (Polynomial.C : ℝ →+* Polynomial ℝ) +
      (Polynomial.X : Polynomial ℝ) • Matrix.diagonal (fun a => if p a then (1 : Polynomial ℝ) else 0)
    (∀ k, s < k → M.det.coeff k = 0) ∧
    M.det.coeff s = (A.submatrix (Subtype.val : {a // ¬ p a} → α) Subtype.val).det := by
  intro s M
  have hM_entry : ∀ i j : α, M i j = Polynomial.C (A i j) + if j = i ∧ p i then Polynomial.X else 0 := fun i j => by
    simp only [M, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hji : i = j
    · subst hji; by_cases hp : p i <;> simp [hp]
    · simp [hji, Ne.symm hji]
  have hterm : ∀ σ : Equiv.Perm α, (∀ k, s < k → (∏ a : α, M (σ a) a).coeff k = 0) ∧
      (∏ a : α, M (σ a) a).coeff s =
        if ∀ a : α, p a → σ a = a then ∏ b : {a // ¬ p a}, A (σ b.1) b.1 else 0 := fun σ => by
    let S_fix : Finset α := Finset.univ.filter fun a => a = σ a ∧ p (σ a)
    have hS_sub : S_fix ⊆ Finset.univ.filter p := fun a ha => by
      simp only [S_fix, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1.symm ▸ ha.2
    have hprod_split : ∏ a : α, M (σ a) a = (∏ a ∈ S_fix, (Polynomial.X + Polynomial.C (A (σ a) a))) * Polynomial.C (∏ a ∈ S_fixᶜ, A (σ a) a) := by
      rw [← Finset.prod_mul_prod_compl S_fix, map_prod]; congr 1
      · refine Finset.prod_congr rfl fun a ha => by simp only [S_fix, Finset.mem_filter, Finset.mem_univ, true_and] at ha; rw [hM_entry, if_pos ha, add_comm]
      · refine Finset.prod_congr rfl fun a ha => by rw [hM_entry, if_neg (by simpa [S_fix] using ha), add_zero]
    have hmonic : (∏ a ∈ S_fix, (Polynomial.X + Polynomial.C (A (σ a) a))).Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _
    have hdeg : (∏ a ∈ S_fix, (Polynomial.X + Polynomial.C (A (σ a) a))).natDegree = S_fix.card := by rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]; simp
    have hcard_le : S_fix.card ≤ s := Finset.card_le_card hS_sub
    rw [hprod_split]
    refine ⟨fun k hk => by rw [Polynomial.coeff_mul_C, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul], ?_⟩
    rw [Polynomial.coeff_mul_C]
    by_cases hfix : ∀ a : α, p a → σ a = a
    · rw [if_pos hfix]
      have hS_eq : S_fix = Finset.univ.filter p := by
        ext a; simp only [S_fix, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => h1.symm ▸ h2, fun hp => ⟨(hfix a hp).symm, by rwa [hfix a hp]⟩⟩
      rw [show s = S_fix.card by rw [hS_eq], ← hdeg, Polynomial.coeff_natDegree, hmonic.leadingCoeff, one_mul]
      exact (Finset.prod_bij (fun (b : {a // ¬ p a}) _ => b.1) (fun b _ => by simp [hS_eq, b.2]) (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, by simpa [hS_eq] using ha⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)).symm
    · rw [if_neg hfix]
      have hS_lt : S_fix.card < s := Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
        ⟨hS_sub, fun heq => hfix fun a hp => (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩)).2.1.symm⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun σ _ => by rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul, (hterm σ).1 k hk, mul_zero]
  · rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    have hsum1 : ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ • ∏ a : α, M (σ a) a).coeff s =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α => ∀ a : α, p a → σ a = a), (Equiv.Perm.sign σ : ℝ) * ∏ b : {a // ¬ p a}, A (σ b.1) b.1 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul, (hterm σ).2]; split_ifs <;> simp
    rw [hsum1, Matrix.det_apply]
    refine (Finset.sum_bij (fun (τ : Equiv.Perm {a // ¬ p a}) _ => Equiv.Perm.ofSubtype τ)
      (fun τ _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro a hp; exact Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp [hp]))
      (fun _ _ _ _ h => Equiv.Perm.ofSubtype_injective h) (fun σ hσ => ?_)
      (fun τ _ => by rw [Units.smul_def, zsmul_eq_mul, Equiv.Perm.sign_ofSubtype]; congr 1; exact Finset.prod_congr rfl fun b _ => by simp [Matrix.submatrix_apply, Equiv.Perm.ofSubtype_apply_coe])).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let τ : Equiv.Perm {a // ¬ p a} :=
      { toFun := fun b => ⟨σ b.1, fun hp' => b.2 (σ.injective (hσ (σ b.1) hp') ▸ hp')⟩
        invFun := fun b => ⟨σ.symm b.1, fun hp' => b.2 ((by simpa using hσ (σ.symm b.1) hp' : b.1 = σ.symm b.1) ▸ hp')⟩
        left_inv := fun b => Subtype.ext (σ.symm_apply_apply b.1), right_inv := fun b => Subtype.ext (σ.apply_symm_apply b.1) }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext a; by_cases hp : p a
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp [hp]), hσ a hp]
    · exact Equiv.Perm.ofSubtype_apply_of_mem τ hp

private theorem exists_perm_align_partial {r n : ℕ} (I K : Fin r ↪ Fin n) (g : Equiv.Perm (Fin n)) :
    ∃ τ : Equiv.Perm (Fin r), ∀ a b : Fin r, g (K (τ b)) = I a ↔ (a = b ∧ g (K (τ a)) = I a) := by
  let S_I : Finset (Fin r) := Finset.univ.filter fun a => ∃ b : Fin r, g (K b) = I a
  let S_K : Finset (Fin r) := Finset.univ.filter fun b => ∃ a : Fin r, g (K b) = I a
  have hb : ∀ a : {a // a ∈ S_I}, ∃! b : Fin r, g (K b) = I a.1 := fun a => by
    rcases (Finset.mem_filter.mp a.2).2 with ⟨b, h⟩; exact ⟨b, h, fun b' h' => K.injective (g.injective (h'.trans h.symm))⟩
  have ha : ∀ b : {b // b ∈ S_K}, ∃! a : Fin r, g (K b.1) = I a := fun b => by
    rcases (Finset.mem_filter.mp b.2).2 with ⟨a, h⟩; exact ⟨a, h, fun a' h' => I.injective (h'.symm.trans h)⟩
  let f : {a // a ∈ S_I} ≃ {b // b ∈ S_K} :=
    { toFun := fun a => ⟨Classical.choose (hb a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.1, (Classical.choose_spec (hb a)).1⟩⟩
      invFun := fun b => ⟨Classical.choose (ha b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.1, (Classical.choose_spec (ha b)).1⟩⟩
      left_inv := fun a => Subtype.ext <| (ha _).unique (Classical.choose_spec (ha _)).1 (Classical.choose_spec (hb a)).1
      right_inv := fun b => Subtype.ext <| (hb _).unique (Classical.choose_spec (hb _)).1 (Classical.choose_spec (ha b)).1 }
  have hcard : S_I.card = S_K.card := by simpa [Fintype.card_coe] using Fintype.card_congr f
  have f_c : {a // a ∈ S_Iᶜ} ≃ {b // b ∈ S_Kᶜ} := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, Finset.card_compl, hcard])
  let τ : Equiv.Perm (Fin r) :=
    { toFun := fun a => if h : a ∈ S_I then (f ⟨a, h⟩).1 else (f_c ⟨a, Finset.mem_compl.mpr h⟩).1
      invFun := fun b => if h : b ∈ S_K then (f.symm ⟨b, h⟩).1 else (f_c.symm ⟨b, Finset.mem_compl.mpr h⟩).1
      left_inv := fun a => by by_cases h : a ∈ S_I <;> simp [h, (f ⟨a, _⟩).2, Finset.mem_compl.mp (f_c ⟨a, _⟩).2]
      right_inv := fun b => by by_cases h : b ∈ S_K <;> simp [h, (f.symm ⟨b, _⟩).2, Finset.mem_compl.mp (f_c.symm ⟨b, _⟩).2] }
  refine ⟨τ, fun a b => ⟨fun hab => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2⟩⟩
  have ha' : a ∈ S_I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ b, hab⟩
  have hτa : g (K (τ a)) = I a := by simp only [τ, Equiv.coe_fn_mk, dif_pos ha']; exact (Classical.choose_spec (hb ⟨a, ha'⟩)).1
  exact ⟨(τ.injective (K.injective (g.injective (hab.trans hτa.symm)))).symm, hτa⟩

private theorem bordered_compl_setup {r m' : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (p : Fin r → Prop) [DecidablePred p] (q : Option (Fin r) → Prop) [DecidablePred q]
    (hq_s : ∀ a, q (some a) ↔ p a) (hq_n : ¬ q none)
    (e_c : Fin m' ≃ {a : Fin r // ¬ p a}) :
    (Finset.univ.filter q).card = (Finset.univ.filter p).card ∧
    ((borderedMat A).submatrix (Subtype.val : {x // ¬ q x} → Option (Fin r)) Subtype.val).det =
      (borderedMat (A.submatrix (fun j => (e_c j).1) (fun j => (e_c j).1))).det := by
  constructor
  · symm
    refine Finset.card_bij (fun (a : Fin r) _ => some a)
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hq_s a).mpr (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h => Option.some.inj h) (fun x hx => ?_)
    cases x with
    | none => exact absurd (Finset.mem_filter.mp hx).2 hq_n
    | some a => exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hq_s a).mp (Finset.mem_filter.mp hx).2⟩, rfl⟩
  · let e_opt : Option (Fin m') ≃ {x : Option (Fin r) // ¬ q x} :=
      { toFun := fun z => match z with | some j => ⟨some (e_c j).1, fun h => (e_c j).2 ((hq_s _).mp h)⟩ | none => ⟨none, hq_n⟩
        invFun := fun x => match x with | ⟨some a, ha⟩ => some (e_c.symm ⟨a, fun h => ha ((hq_s a).mpr h)⟩) | ⟨none, _⟩ => none
        left_inv := fun z => by cases z with | none => rfl | some j => simp
        right_inv := fun x => by rcases x with ⟨a | _, ha⟩ <;> simp }
    rw [← Matrix.det_reindex_self e_opt.symm,
        show Matrix.reindex e_opt.symm e_opt.symm ((borderedMat A).submatrix Subtype.val Subtype.val) =
          borderedMat (A.submatrix (fun j => (e_c j).1) (fun j => (e_c j).1)) by ext x y; cases x <;> cases y <;> simp [e_opt, borderedMat]]

private theorem eval_poly_det_eq {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α (Polynomial ℝ)) (t : ℝ) :
    (M.map (Polynomial.evalRingHom t)).det = Polynomial.eval t M.det := by
  simpa [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom] using (RingHom.map_det (Polynomial.evalRingHom t) M).symm

private theorem transitiveGroup_bordered_minor_nonzero
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ}
    (act : G →* Equiv.Perm (Fin n)) (htrans : ∀ i k : Fin n, ∃ g : G, act g k = i) :
    ∀ m : ℕ, 1 ≤ m → ∀ (I K : Fin m ↪ Fin n),
      ∃ y : G → ℝ, (borderedMat ((groupPermMat act y).submatrix I K)).det ≠ 0 := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm I K
    obtain ⟨g, hg0⟩ := htrans (I ⟨0, by omega⟩) (K ⟨0, by omega⟩)
    obtain ⟨τ, hτ⟩ := exists_perm_align_partial I K (act g)
    let K' : Fin m ↪ Fin n := τ.toEmbedding.trans K
    let p : Fin m → Prop := fun a => act g (K' a) = I a
    let S : Finset (Fin m) := Finset.univ.filter p
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((hτ ⟨0, by omega⟩ (τ.symm ⟨0, by omega⟩)).mp (by simpa [K'] using hg0)).2⟩⟩
    by_cases hfull : S.card = m
    · have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hfull)
      refine ⟨fun h => if h = g then 1 else 0, borderedMat_submatrix_perm_det_ne_zero _ τ ?_⟩
      have hsub_K' : ((groupPermMat act (fun h => if h = g then 1 else 0)).submatrix I K).submatrix id τ = 1 := by
        ext a b; simp only [Matrix.submatrix_apply, id_eq, groupPermMat, Matrix.of_apply, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply]
        have hall : ∀ x : Fin m, act g (K' x) = I x := fun x => by
          have hxS : x ∈ S := by rw [hS_univ]; exact Finset.mem_univ x
          exact (Finset.mem_filter.mp hxS).2
        change (if act g (K' b) = I a then (1 : ℝ) else 0) = if a = b then 1 else 0
        by_cases hab : a = b
        · subst hab; simp [hall a]
        · simp [hab, show ¬ act g (K' b) = I a from fun h => hab ((hτ a b).mp h).1]
      rw [hsub_K']; exact borderedMat_one_det_ne_zero hm
    · have hS_lt : S.card < m := lt_of_le_of_ne (by simpa using Finset.card_le_univ S) hfull
      set m' : ℕ := m - S.card
      have hcard_c : Fintype.card {a : Fin m // ¬ p a} = m' := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]; have : Fintype.card {a : Fin m // p a} = S.card := Fintype.card_subtype p; omega
      let e_c : Fin m' ≃ {a : Fin m // ¬ p a} := (Fintype.equivOfCardEq (by simpa using hcard_c)).symm
      let I₂ : Fin m' ↪ Fin n := (e_c.toEmbedding.trans (Function.Embedding.subtype _)).trans I
      let K₂ : Fin m' ↪ Fin n := (e_c.toEmbedding.trans (Function.Embedding.subtype _)).trans K'
      obtain ⟨y₀, hy₀⟩ := ih m' (by omega) (by omega) I₂ K₂
      let A : Matrix (Fin m) (Fin m) ℝ := (groupPermMat act y₀).submatrix I K'
      let p_opt : Option (Fin m) → Prop := fun x => match x with | some a => p a | none => False
      let M_poly : Matrix (Option (Fin m)) (Option (Fin m)) (Polynomial ℝ) :=
        (borderedMat A).map (Polynomial.C : ℝ →+* Polynomial ℝ) +
          (Polynomial.X : Polynomial ℝ) • Matrix.diagonal (fun x => if p_opt x then (1 : Polynomial ℝ) else 0)
      obtain ⟨hp_card, hbord_eq⟩ := bordered_compl_setup A p p_opt (fun _ => Iff.rfl) (by simp [p_opt]) e_c
      have hcoeff := (poly_det_add_diag_X_coeff (borderedMat A) p_opt).2; rw [hp_card, hbord_eq] at hcoeff
      obtain ⟨t, ht⟩ : ∃ t : ℝ, M_poly.det.eval t ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : M_poly.det = 0 := Polynomial.funext fun x => by simpa using hall x
        have hdet0 : (borderedMat ((groupPermMat act y₀).submatrix I₂ K₂)).det = 0 := by
          change (borderedMat (A.submatrix (fun j => (e_c j).1) (fun j => (e_c j).1))).det = 0
          rw [← hcoeff, h0, Polynomial.coeff_zero]
        exact hy₀ hdet0
      refine ⟨fun h => y₀ h + if h = g then t else 0, borderedMat_submatrix_perm_det_ne_zero _ τ ?_⟩
      have heval_mat : M_poly.map (Polynomial.evalRingHom t) =
          borderedMat (((groupPermMat act (fun h => y₀ h + if h = g then t else 0)).submatrix I K).submatrix id τ) := by
        ext x y; cases x with
        | none => cases y <;> simp [M_poly, A, borderedMat, p_opt]
        | some a => cases y with
          | none => simp [M_poly, A, borderedMat, p_opt]
          | some b =>
            simp only [Matrix.map_apply, M_poly, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
              Option.some.injEq, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X, A, borderedMat, Matrix.submatrix_apply, id_eq,
              groupPermMat, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, if_true]
            congr 1; congr 1; have hiff : act g (K (τ b)) = I a ↔ a = b ∧ p a := hτ a b
            by_cases hab : a = b
            · subst hab; by_cases hp : p a <;> simp [p_opt, hp, hiff]
            · simp [hab, show ¬ act g (K (τ b)) = I a from fun h => hab (hiff.mp h).1]
      rw [← heval_mat, eval_poly_det_eq]; exact ht

/-- **Transitive Permutation-Group Centered Proper-Minor Nonvanishing (`O4`, Paper 3 (382B) `Lem 15.7`):** -/
theorem transitiveGroupCenteredOperator_properMinors_nonzero
    {G : Type*} [Group G] [Fintype G] {n : ℕ} (_hn : 2 ≤ n)
    (act : G →* Equiv.Perm (Fin n)) (htrans : ∀ i k : Fin n, ∃ g : G, act g k = i)
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) (I K : Fin r ↪ Fin n) :
    ∃ y : G → ℝ, ((centeredGroupMat act y).submatrix I K).det ≠ 0 := by
  classical
  obtain ⟨g, hg0⟩ := htrans (I ⟨0, by omega⟩) (K ⟨0, by omega⟩)
  obtain ⟨τ, hτ⟩ := exists_perm_align_partial I K (act g)
  let K' : Fin r ↪ Fin n := τ.toEmbedding.trans K
  let p : Fin r → Prop := fun a => act g (K' a) = I a
  let S : Finset (Fin r) := Finset.univ.filter p
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ((hτ ⟨0, by omega⟩ (τ.symm ⟨0, by omega⟩)).mp (by simpa [K'] using hg0)).2⟩⟩
  have hperm_ne : ∀ y : G → ℝ, ((centeredGroupMat act y).submatrix I K').det ≠ 0 →
      ((centeredGroupMat act y).submatrix I K).det ≠ 0 := fun y hne h0 => by
    have hre : ((centeredGroupMat act y).submatrix I K').det =
        (Equiv.Perm.sign τ : ℝ) * ((centeredGroupMat act y).submatrix I K).det := by
      rw [show (centeredGroupMat act y).submatrix I K' = ((centeredGroupMat act y).submatrix I K).submatrix id τ by
        ext a b; simp [K'], Matrix.det_permute']
    rw [h0, mul_zero] at hre; exact hne hre
  by_cases hfull : S.card = r
  · have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hfull)
    refine ⟨fun h => if h = g then 1 else 0, hperm_ne _ ?_⟩
    have hsub_K' : (centeredGroupMat act (fun h => if h = g then 1 else 0)).submatrix I K' =
        1 - (1 / (n : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ)) := by
      ext a b; simp only [Matrix.submatrix_apply, centeredGroupMat, Matrix.of_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, mul_one]
      have hall : ∀ x : Fin r, act g (K' x) = I x := fun x => by
        have hxS : x ∈ S := by rw [hS_univ]; exact Finset.mem_univ x
        exact (Finset.mem_filter.mp hxS).2
      by_cases hab : a = b
      · subst hab; simp [hall a]
      · simp [hab, show ¬ act g (K' b) = I a from fun h => hab ((hτ a b).mp h).1]
    rw [hsub_K']; exact det_one_sub_inv_ones_ne_zero hrn
  · have hS_lt : S.card < r := lt_of_le_of_ne (by simpa using Finset.card_le_univ S) hfull
    set m' : ℕ := r - S.card
    have hcard_c : Fintype.card {a : Fin r // ¬ p a} = m' := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; have : Fintype.card {a : Fin r // p a} = S.card := Fintype.card_subtype p; omega
    let e_c : Fin m' ≃ {a : Fin r // ¬ p a} := (Fintype.equivOfCardEq (by simpa using hcard_c)).symm
    let I₂ : Fin m' ↪ Fin n := (e_c.toEmbedding.trans (Function.Embedding.subtype _)).trans I
    let K₂ : Fin m' ↪ Fin n := (e_c.toEmbedding.trans (Function.Embedding.subtype _)).trans K'
    obtain ⟨y₀, hy₀⟩ := transitiveGroup_bordered_minor_nonzero act htrans m' (by omega) I₂ K₂
    let A₀ : Matrix (Fin r) (Fin r) ℝ := (centeredGroupMat act y₀).submatrix I K'
    let D_mat : Matrix (Fin r) (Fin r) (Polynomial ℝ) := Matrix.diagonal fun a => if p a then (1 : Polynomial ℝ) else 0
    let M₁ : Matrix (Fin r) (Fin r) (Polynomial ℝ) := A₀.map (Polynomial.C : ℝ →+* Polynomial ℝ) + (Polynomial.X : Polynomial ℝ) • D_mat
    let p_opt : Option (Fin r) → Prop := fun x => match x with | some a => p a | none => False
    let M₂ : Matrix (Option (Fin r)) (Option (Fin r)) (Polynomial ℝ) :=
      (borderedMat A₀).map (Polynomial.C : ℝ →+* Polynomial ℝ) +
        (Polynomial.X : Polynomial ℝ) • Matrix.diagonal (fun x => if p_opt x then (1 : Polynomial ℝ) else 0)
    let q_poly : Polynomial ℝ := M₁.det + Polynomial.C (1 / (n : ℝ)) * Polynomial.X * M₂.det
    obtain ⟨hp_card, hbord_eq⟩ := bordered_compl_setup A₀ p p_opt (fun _ => Iff.rfl) (by simp [p_opt]) e_c
    have hcoeff1 : M₁.det.coeff (S.card + 1) = 0 := (poly_det_add_diag_X_coeff A₀ p).1 (S.card + 1) (Nat.lt_succ_self S.card)
    have hcoeff2 : M₂.det.coeff S.card = (borderedMat ((centeredGroupMat act y₀).submatrix I₂ K₂)).det := by
      have h := (poly_det_add_diag_X_coeff (borderedMat A₀) p_opt).2; rw [hp_card, hbord_eq] at h; exact h
    have hA₀_bord : (borderedMat ((centeredGroupMat act y₀).submatrix I₂ K₂)).det =
        (borderedMat ((groupPermMat act y₀).submatrix I₂ K₂)).det := by
      have hshift : (centeredGroupMat act y₀).submatrix I₂ K₂ =
          (groupPermMat act y₀).submatrix I₂ K₂ + (-(∑ h : G, y₀ h) / (n : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ)) := by
        ext a b; simp only [Matrix.submatrix_apply, centeredGroupMat, groupPermMat, Matrix.of_apply,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_one, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      rw [hshift, borderedMat_add_const_det]
    have hq_coeff : q_poly.coeff (S.card + 1) = (1 / (n : ℝ)) * (borderedMat ((groupPermMat act y₀).submatrix I₂ K₂)).det := by
      dsimp only [q_poly]
      rw [Polynomial.coeff_add, hcoeff1, zero_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hcoeff2, hA₀_bord]
    obtain ⟨t, ht⟩ : ∃ t : ℝ, q_poly.eval t ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : q_poly = 0 := Polynomial.funext fun x => by simpa using hall x
      have hne := mul_ne_zero (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))) hy₀
      rw [← hq_coeff, h0, Polynomial.coeff_zero] at hne; exact hne rfl
    refine ⟨fun h => y₀ h + if h = g then t else 0, hperm_ne _ ?_⟩
    have heval : q_poly.eval t = ((centeredGroupMat act (fun h => y₀ h + if h = g then t else 0)).submatrix I K').det := by
      have hsub_t : (centeredGroupMat act (fun h => y₀ h + if h = g then t else 0)).submatrix I K' =
          (M₁.map (Polynomial.evalRingHom t)) - (t / (n : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ)) := by
        ext a b; simp only [Matrix.submatrix_apply, centeredGroupMat, Matrix.of_apply, Matrix.sub_apply,
          Matrix.map_apply, M₁, D_mat, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, A₀, add_mul, Finset.sum_add_distrib, ite_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
        have hiff : act g (K' b) = I a ↔ a = b ∧ p a := hτ a b
        by_cases hab : a = b
        · subst hab; by_cases hp : p a <;> simp [hp, hiff] <;> ring
        · simp [hab, show ¬ act g (K' b) = I a from fun h => hab (hiff.mp h).1]; ring
      have hM₂_eval : M₂.map (Polynomial.evalRingHom t) = borderedMat (M₁.map (Polynomial.evalRingHom t)) := by
        ext x y; cases x with
        | none => cases y <;> simp [M₁, M₂, D_mat, borderedMat, p_opt, Polynomial.coe_evalRingHom]
        | some a => cases y with
          | none => simp [M₁, M₂, D_mat, borderedMat, p_opt, Polynomial.coe_evalRingHom]
          | some b =>
            by_cases hab : a = b
            · subst hab; by_cases hp : p a <;> simp [M₁, M₂, D_mat, borderedMat, p_opt, hp, Polynomial.coe_evalRingHom]
            · simp [M₁, M₂, D_mat, borderedMat, p_opt, hab, Polynomial.coe_evalRingHom]
      rw [hsub_t, det_rankOne_sub_eq_add_bordered, ← hM₂_eval, eval_poly_det_eq, eval_poly_det_eq]
      dsimp only [q_poly]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
    rwa [← heval]

/-! ## §5 (`O5`). Middle-Window Factor-2 Octave Domination (`Paper 3 (382A) lem:K4windows`) -/

/-- **Scalar Middle-Window Factor-2 Domination (`O5`, Paper 3 `lem:K4windows`):** -/
theorem monotoneWindowInnovations_scalar_factorTwo_bound
    {P : ℕ} (hP : 0 < P) (I : Fin P → ℝ) (D : ℝ)
    (hmono : (∀ p q : Fin P, p ≤ q → I q ≤ I p) ∨ (∀ p q : Fin P, p ≤ q → I p ≤ I q)) :
    (I ⟨P / 2, Nat.div_lt_self hP (by omega)⟩ - D) ^ 2 ≤ (2 / (P : ℝ)) * ∑ q : Fin P, (I q - D) ^ 2 := by
  set m : Fin P := ⟨P / 2, Nat.div_lt_self hP (by omega)⟩
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  suffices hmul : ((P : ℝ) / 2) * (I m - D) ^ 2 ≤ ∑ q : Fin P, (I q - D) ^ 2 by
    rw [show (2 / (P : ℝ)) * ∑ q : Fin P, (I q - D) ^ 2 = (∑ q : Fin P, (I q - D) ^ 2) / ((P : ℝ) / 2) by
      field_simp [hP_pos.ne'], le_div_iff₀ (by positivity)]
    linarith
  have hfrom : ∀ S : Finset (Fin P), P ≤ 2 * S.card → (∀ q ∈ S, (I m - D) ^ 2 ≤ (I q - D) ^ 2) → ((P : ℝ) / 2) * (I m - D) ^ 2 ≤ ∑ q : Fin P, (I q - D) ^ 2 := by
    intro S hcard hdomS
    have hcardR : (P : ℝ) / 2 ≤ (S.card : ℝ) := by
      have : (P : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hcard
      linarith
    calc ((P : ℝ) / 2) * (I m - D) ^ 2 ≤ (S.card : ℝ) * (I m - D) ^ 2 := mul_le_mul_of_nonneg_right hcardR (sq_nonneg _)
      _ = ∑ _q ∈ S, (I m - D) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ S, (I q - D) ^ 2 := Finset.sum_le_sum hdomS
      _ ≤ ∑ q : Fin P, (I q - D) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hdom : (∀ q : Fin P, q ≤ m → (I m - D) ^ 2 ≤ (I q - D) ^ 2) ∨ (∀ q : Fin P, m ≤ q → (I m - D) ^ 2 ≤ (I q - D) ^ 2) := by
    rcases hmono with hdec | hinc
    · rcases le_total D (I m) with _ | _
      · exact Or.inl fun q hqm => by nlinarith [hdec q m hqm]
      · exact Or.inr fun q hmq => by nlinarith [hdec m q hmq]
    · rcases le_total (I m) D with _ | _
      · exact Or.inl fun q hqm => by nlinarith [hinc q m hqm]
      · exact Or.inr fun q hmq => by nlinarith [hinc m q hmq]
  rcases hdom with hL | hR
  · refine hfrom (Finset.univ.filter fun q => q ≤ m) ?_ fun q hq => hL q (Finset.mem_filter.mp hq).2
    have hScard : (Finset.univ.filter fun q : Fin P => q ≤ m).card = P / 2 + 1 := by
      rw [← Finset.card_range (P / 2 + 1)]; refine Finset.card_bij (fun (q : Fin P) _ => q.val)
        (fun q hq => Finset.mem_range.mpr (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, m] at hq; omega))
        (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩, by simp [Fin.le_def, m]; have := Finset.mem_range.mp hk; omega, rfl⟩)
    omega
  · refine hfrom (Finset.univ.filter fun q => m ≤ q) ?_ fun q hq => hR q (Finset.mem_filter.mp hq).2
    have hScard : (Finset.univ.filter fun q : Fin P => m ≤ q).card = P - P / 2 := by
      rw [← Nat.card_Ico (P / 2) P]; refine Finset.card_bij (fun (q : Fin P) _ => q.val)
        (fun q hq => Finset.mem_Ico.mpr ⟨by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, m] at hq; exact hq, q.isLt⟩)
        (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩, by simp [Fin.le_def, m, (Finset.mem_Ico.mp hk).1], rfl⟩)
    omega

/-- **Vector Middle-Window Factor-2 Octave Domination (`O5`, `ℝ^d` Octave Bank):** -/
theorem monotoneWindowInnovations_middleWindow_factorTwo_bound
    {P d : ℕ} (hP : 0 < P) (I : Fin P → Fin d → ℝ) (D : Fin d → ℝ)
    (hmono : ∀ i : Fin d,
      (∀ p q : Fin P, p ≤ q → I q i ≤ I p i) ∨ (∀ p q : Fin P, p ≤ q → I p i ≤ I q i)) :
    ∑ i : Fin d, (I ⟨P / 2, Nat.div_lt_self hP (by omega)⟩ i - D i) ^ 2 ≤
      (2 / (P : ℝ)) * ∑ q : Fin P, ∑ i : Fin d, (I q i - D i) ^ 2 := by
  calc ∑ i : Fin d, (I ⟨P / 2, Nat.div_lt_self hP (by omega)⟩ i - D i) ^ 2
      ≤ ∑ i : Fin d, ((2 / (P : ℝ)) * ∑ q : Fin P, (I q i - D i) ^ 2) :=
        Finset.sum_le_sum fun i _ => monotoneWindowInnovations_scalar_factorTwo_bound hP (fun q => I q i) (D i) (hmono i)
    _ = (2 / (P : ℝ)) * ∑ q : Fin P, ∑ i : Fin d, (I q i - D i) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

end VerificationKernel.Foundations
