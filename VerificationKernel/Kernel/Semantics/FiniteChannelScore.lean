import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic

/-! # Finite distributions and the uniform-intervention causal score -/

namespace VerificationKernel.Foundations.Attention.LongContextAttentionDilution

open scoped BigOperators
open Finset Filter Topology

noncomputable section

section FanoEntropy

variable {ι : Type*} [Fintype ι]

/-- Discrete Shannon entropy `H(p) = -∑_i p_i log p_i` (with Mathlib's `0 * log 0 = 0`). -/
def shannonEntropy (p : ι → ℝ) : ℝ :=
  -(∑ i : ι, p i * Real.log (p i))

/-- Binary Shannon entropy `h₂(t) = -(t log t + (1 - t) log (1 - t))`. -/
def binaryEntropy (t : ℝ) : ℝ :=
  -(t * Real.log t + (1 - t) * Real.log (1 - t))

omit [Fintype ι] in
/-- Elementary Gibbs / KL inequality on any finset `s`:
for `a ≥ 0` and `b > 0`, `∑_{i ∈ s} a_i log(b_i) - ∑_{i ∈ s} a_i log(a_i) ≤ ∑_{i ∈ s} b_i - ∑_{i ∈ s} a_i`. -/
theorem gibbs_sum_le (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i * Real.log (b i)) - (∑ i ∈ s, a i * Real.log (a i)) ≤
      (∑ i ∈ s, b i) - (∑ i ∈ s, a i) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rcases eq_or_lt_of_le (ha i hi) with h0 | hapos
  · rw [← h0]
    simp [(hb i hi).le]
  · have hlog : Real.log (b i / a i) ≤ b i / a i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hb i hi) hapos)
    rw [Real.log_div (hb i hi).ne' hapos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hapos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hapos.ne', mul_one] at hmul
    exact hmul

/-- Exact attainment of Fano's bound when all `N - 1` non-needle coordinates share uniform mass
`(1 - q) / (N - 1)`. -/
theorem fano_entropy_attained [DecidableEq ι] (hN : 2 ≤ Fintype.card ι) (i₀ : ι)
    {q : ℝ} (hq1 : q < 1) :
    shannonEntropy (fun j => if j = i₀ then q else (1 - q) / ((Fintype.card ι : ℝ) - 1)) =
      binaryEntropy q + (1 - q) * Real.log ((Fintype.card ι : ℝ) - 1) := by
  have hN1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hrem_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hcard_erase : ((Finset.univ.erase i₀).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
  unfold shannonEntropy binaryEntropy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte]
  have hrest :
      ∑ j ∈ Finset.univ.erase i₀,
          (if j = i₀ then q else (1 - q) / ((Fintype.card ι : ℝ) - 1)) *
            Real.log (if j = i₀ then q else (1 - q) / ((Fintype.card ι : ℝ) - 1)) =
        (1 - q) * (Real.log (1 - q) - Real.log ((Fintype.card ι : ℝ) - 1)) := by
    have hconst :
        ∑ j ∈ Finset.univ.erase i₀,
            (if j = i₀ then q else (1 - q) / ((Fintype.card ι : ℝ) - 1)) *
              Real.log (if j = i₀ then q else (1 - q) / ((Fintype.card ι : ℝ) - 1)) =
          ∑ _j ∈ Finset.univ.erase i₀,
            ((1 - q) / ((Fintype.card ι : ℝ) - 1)) *
              Real.log ((1 - q) / ((Fintype.card ι : ℝ) - 1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard_erase, ← mul_assoc,
      mul_div_cancel₀ _ hN1_pos.ne', Real.log_div hrem_pos.ne' hN1_pos.ne']
  rw [hrest]
  ring

end FanoEntropy

end

end VerificationKernel.Foundations.Attention.LongContextAttentionDilution

set_option autoImplicit false

namespace VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT

open scoped BigOperators
open Finset

section TrajectoryTVCoupling

/-- A finite discrete probability distribution on `α`. -/
def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a : α, 0 ≤ p a) ∧ (∑ a : α, p a) = 1

/-- Total variation distance `TV(p, q) = (1 / 2) ∑_a |p a - q a|` on a finite space `α`. -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |p a - q a|

theorem tvDist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem tvDist_symm {α : Type*} [Fintype α] (p q : α → ℝ) : tvDist p q = tvDist q p :=
  congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun a _ => abs_sub_comm (p a) (q a))

end TrajectoryTVCoupling

end VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT

set_option autoImplicit false

namespace VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

open scoped BigOperators
open Finset
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT

section StochasticQIFCore

/-- A finite row-stochastic channel `K : X → Y → ℝ` (`∀ x, IsProbDist (K x)`). -/
def IsStochasticChannel {X Y : Type*} [Fintype Y] (K : X → Y → ℝ) : Prop :=
  ∀ x : X, IsProbDist (K x)

end StochasticQIFCore

end VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

set_option autoImplicit false

namespace VerificationKernel.Foundations.Emergence.CausalEmergenceMultiscaleRDT

open scoped BigOperators
open Finset
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

section CE2Primitives

/-- Shannon entropy `H(p) = -∑_x p(x) log p(x)` (natural logarithm; base cancels in all CE 2.0
ratios `H / log n`). -/
noncomputable def shannonEnt {X : Type*} [Fintype X] (p : X → ℝ) : ℝ :=
  -∑ x : X, p x * Real.log (p x)

/-- Uniform-intervention mean effect distribution `E_F(y) = (1 / |X|) ∑_x T(x, y)`. -/
noncomputable def meanEffect {X : Type*} [Fintype X] (T : X → X → ℝ) (y : X) : ℝ :=
  (1 / (Fintype.card X : ℝ)) * ∑ x : X, T x y

/-- Uniform average conditional row entropy `(1 / |X|) ∑_x H(T(x, ·))`. -/
noncomputable def meanRowEnt {X : Type*} [Fintype X] (T : X → X → ℝ) : ℝ :=
  (1 / (Fintype.card X : ℝ)) * ∑ x : X, shannonEnt (T x)

/-- Hoel CE 2.0 size-free Determinism `Det(T) = 1 - meanRowEnt(T) / log |X|`. -/
noncomputable def determinism {X : Type*} [Fintype X] (T : X → X → ℝ) : ℝ :=
  1 - meanRowEnt T / Real.log (Fintype.card X : ℝ)

/-- Hoel CE 2.0 size-free Degeneracy `Deg(T) = 1 - H(meanEffect T) / log |X|`. -/
noncomputable def degeneracy {X : Type*} [Fintype X] (T : X → X → ℝ) : ℝ :=
  1 - shannonEnt (meanEffect T) / Real.log (Fintype.card X : ℝ)

/-- Hoel CE 2.0 Causal Primitives `CP(T) = Det(T) - Deg(T) = I(X_unif; Y) / log |X|`. -/
noncomputable def causalPrimitives {X : Type*} [Fintype X] (T : X → X → ℝ) : ℝ :=
  determinism T - degeneracy T

theorem shannonEnt_nonneg {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    0 ≤ shannonEnt p := by
  unfold shannonEnt
  have hle : ∑ x : X, p x * Real.log (p x) ≤ 0 := Finset.sum_nonpos fun x _ => by
    have hp1 : p x ≤ 1 :=
      le_trans (Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)) hp.2.le
    exact mul_nonpos_of_nonneg_of_nonpos (hp.1 x) (Real.log_nonpos (hp.1 x) hp1)
  linarith

theorem shannonEnt_le_log_card {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    (hn : 1 ≤ Fintype.card X) :
    shannonEnt p ≤ Real.log (Fintype.card X : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast hn
  have hterm : ∀ x : X,
      p x * (-Real.log (Fintype.card X : ℝ) - Real.log (p x)) ≤
        (1 / (Fintype.card X : ℝ)) - p x := fun x => by
    rcases eq_or_lt_of_le (hp.1 x) with h0 | hpos
    · rw [← h0]; simp
    · have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 / ((Fintype.card X : ℝ) * p x) by positivity)
      rw [one_div, Real.log_inv, Real.log_mul hn_pos.ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hrhs : p x * (((Fintype.card X : ℝ) * p x)⁻¹ - 1) = 1 / (Fintype.card X : ℝ) - p x := by
        field_simp [hn_pos.ne', hpos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  have hlhs : ∑ x : X, p x * (-Real.log (Fintype.card X : ℝ) - Real.log (p x)) =
      -Real.log (Fintype.card X : ℝ) + shannonEnt p := by
    unfold shannonEnt
    rw [Finset.sum_congr rfl fun x _ => show p x * (-Real.log (Fintype.card X : ℝ) - Real.log (p x)) =
      p x * (-Real.log (Fintype.card X : ℝ)) - p x * Real.log (p x) by ring,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2]
    ring
  have hrhs : ∑ x : X, (1 / (Fintype.card X : ℝ) - p x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp.2]
    field_simp [hn_pos.ne']; ring
  linarith

theorem shannonEnt_dirac {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    shannonEnt (fun x => if x = x₀ then (1 : ℝ) else 0) = 0 := by
  unfold shannonEnt
  rw [Finset.sum_eq_zero fun x _ => by dsimp only; split_ifs <;> simp, neg_zero]

theorem shannonEnt_uniform {X : Type*} [Fintype X] (hn : 1 ≤ Fintype.card X) :
    shannonEnt (fun _ : X => (1 : ℝ) / (Fintype.card X : ℝ)) = Real.log (Fintype.card X : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast hn
  unfold shannonEnt
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, Real.log_inv]
  field_simp [hn_pos.ne']

theorem meanEffect_isProbDist {X : Type*} [Fintype X] {T : X → X → ℝ}
    (hT : IsStochasticChannel T) (hn : 1 ≤ Fintype.card X) :
    IsProbDist (meanEffect T) := by
  have hn_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast hn
  refine ⟨fun y => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => (hT x).1 y), ?_⟩
  unfold meanEffect
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl (fun x _ => (hT x).2),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp [hn_pos.ne']

/-- **Gibbs / Concavity Inequality for Uniform-Intervention Mutual Information (`I(X_unif; Y) ≥ 0`):**
`meanRowEnt T ≤ shannonEnt (meanEffect T)` for every stochastic channel `T` on a nonempty finite
state space `X`. -/
theorem meanRowEnt_le_shannonEnt_meanEffect {X : Type*} [Fintype X] {T : X → X → ℝ}
    (hT : IsStochasticChannel T) (hn : 1 ≤ Fintype.card X) :
    meanRowEnt T ≤ shannonEnt (meanEffect T) := by
  have hn_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast hn
  have hme := meanEffect_isProbDist hT hn
  have hrow : ∀ x : X,
      ∑ y : X, T x y * Real.log (meanEffect T y) ≤ ∑ y : X, T x y * Real.log (T x y) := fun x => by
    have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => show
        T x y * (Real.log (meanEffect T y) - Real.log (T x y)) ≤ meanEffect T y - T x y by
      rcases eq_or_lt_of_le ((hT x).1 y) with h0 | hpos
      · rw [← h0]; simp [hme.1 y]
      · have hme_pos : 0 < meanEffect T y := mul_pos (by positivity)
          (lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ => (hT x').1 y) (Finset.mem_univ x)))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hme_pos hpos)
        rw [Real.log_div hme_pos.ne' hpos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hrhs : T x y * (meanEffect T y / T x y - 1) = meanEffect T y - T x y := by
          field_simp [hpos.ne']
        linarith
    have hlhs : ∑ y : X, T x y * (Real.log (meanEffect T y) - Real.log (T x y)) =
        (∑ y : X, T x y * Real.log (meanEffect T y)) - ∑ y : X, T x y * Real.log (T x y) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hrhs : ∑ y : X, (meanEffect T y - T x y) = 0 := by
      rw [Finset.sum_sub_distrib, hme.2, (hT x).2, sub_self]
    linarith
  have havg : (1 / (Fintype.card X : ℝ)) * ∑ x : X, ∑ y : X, T x y * Real.log (meanEffect T y) ≤
      (1 / (Fintype.card X : ℝ)) * ∑ x : X, ∑ y : X, T x y * Real.log (T x y) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hrow x) (by positivity)
  have hlhs_eq : (1 / (Fintype.card X : ℝ)) * ∑ x : X, ∑ y : X, T x y * Real.log (meanEffect T y) =
      -shannonEnt (meanEffect T) := by
    unfold shannonEnt meanEffect
    rw [Finset.sum_comm, Finset.mul_sum, neg_neg]
    exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_mul]; ring
  have hrhs_eq : (1 / (Fintype.card X : ℝ)) * ∑ x : X, ∑ y : X, T x y * Real.log (T x y) =
      -meanRowEnt T := by
    unfold meanRowEnt shannonEnt; simp only [Finset.sum_neg_distrib]; ring
  linarith

theorem causalPrimitives_eq_mi_div_log {X : Type*} [Fintype X] (T : X → X → ℝ) :
    causalPrimitives T =
      (shannonEnt (meanEffect T) - meanRowEnt T) / Real.log (Fintype.card X : ℝ) := by
  unfold causalPrimitives determinism degeneracy; ring

/-- **Determinism Range Law (`0 ≤ Det(T) ≤ 1`):** for every stochastic channel on `|X| ≥ 2`. -/
theorem determinism_mem_Icc {X : Type*} [Fintype X] {T : X → X → ℝ}
    (hT : IsStochasticChannel T) (hn : 2 ≤ Fintype.card X) :
    0 ≤ determinism T ∧ determinism T ≤ 1 := by
  have hn1 : 1 ≤ Fintype.card X := by omega
  have hn_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast hn1
  have hlog_pos : 0 < Real.log (Fintype.card X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card X by omega))
  have hmre0 : 0 ≤ meanRowEnt T :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => shannonEnt_nonneg (hT x))
  have hmre_le : meanRowEnt T ≤ Real.log (Fintype.card X : ℝ) := by
    unfold meanRowEnt
    have hsum : ∑ x : X, shannonEnt (T x) ≤ (Fintype.card X : ℝ) * Real.log (Fintype.card X : ℝ) := by
      calc ∑ x : X, shannonEnt (T x)
          ≤ ∑ _x : X, Real.log (Fintype.card X : ℝ) :=
            Finset.sum_le_sum fun x _ => shannonEnt_le_log_card (hT x) hn1
        _ = (Fintype.card X : ℝ) * Real.log (Fintype.card X : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card X : ℝ))
    have heq : (1 / (Fintype.card X : ℝ)) * ((Fintype.card X : ℝ) * Real.log (Fintype.card X : ℝ)) =
        Real.log (Fintype.card X : ℝ) := by field_simp [hn_pos.ne']
    linarith
  unfold determinism
  exact ⟨by linarith [(div_le_one hlog_pos).mpr hmre_le],
    by linarith [div_nonneg hmre0 hlog_pos.le]⟩

/-- **Degeneracy Range Law (`0 ≤ Deg(T) ≤ 1`):** for every stochastic channel on `|X| ≥ 2`. -/
theorem degeneracy_mem_Icc {X : Type*} [Fintype X] {T : X → X → ℝ}
    (hT : IsStochasticChannel T) (hn : 2 ≤ Fintype.card X) :
    0 ≤ degeneracy T ∧ degeneracy T ≤ 1 := by
  have hn1 : 1 ≤ Fintype.card X := by omega
  have hlog_pos : 0 < Real.log (Fintype.card X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card X by omega))
  have hme := meanEffect_isProbDist hT hn1
  unfold degeneracy
  exact ⟨by linarith [(div_le_one hlog_pos).mpr (shannonEnt_le_log_card hme hn1)],
    by linarith [div_nonneg (shannonEnt_nonneg hme) hlog_pos.le]⟩

/-- **Causal Primitives Range Law (`0 ≤ CP(T) ≤ 1`):** for every stochastic channel on `|X| ≥ 2`. -/
theorem causalPrimitives_mem_Icc {X : Type*} [Fintype X] {T : X → X → ℝ}
    (hT : IsStochasticChannel T) (hn : 2 ≤ Fintype.card X) :
    0 ≤ causalPrimitives T ∧ causalPrimitives T ≤ 1 := by
  have hlog_pos : 0 < Real.log (Fintype.card X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card X by omega))
  have hmi := meanRowEnt_le_shannonEnt_meanEffect hT (by omega)
  have hdet := determinism_mem_Icc hT hn
  have hdeg := degeneracy_mem_Icc hT hn
  exact ⟨by rw [causalPrimitives_eq_mi_div_log]; exact div_nonneg (by linarith) hlog_pos.le,
    by unfold causalPrimitives; linarith⟩

/-- **Bijections / Permutations Achieve Maximal Causal Primitives (`Det = 1, Deg = 0, CP = 1`):** -/
theorem causalPrimitives_eq_one_of_perm {X : Type*} [Fintype X] [DecidableEq X]
    (e : X ≃ X) (hn : 2 ≤ Fintype.card X) :
    let T : X → X → ℝ := fun x y => if y = e x then 1 else 0
    determinism T = 1 ∧ degeneracy T = 0 ∧ causalPrimitives T = 1 := by
  intro T
  have hn1 : 1 ≤ Fintype.card X := by omega
  have hlog_pos : 0 < Real.log (Fintype.card X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card X by omega))
  have hmre0 : meanRowEnt T = 0 := by
    unfold meanRowEnt
    rw [Finset.sum_eq_zero fun x _ => shannonEnt_dirac (e x), mul_zero]
  have hme_unif : meanEffect T = fun _ : X => (1 : ℝ) / (Fintype.card X : ℝ) := funext fun y => by
    unfold meanEffect T
    have hsum1 : (∑ x : X, if y = e x then (1 : ℝ) else 0) = 1 := by
      have hrew : (∑ x : X, if y = e x then (1 : ℝ) else 0) =
          ∑ x : X, if x = e.symm y then (1 : ℝ) else 0 := Finset.sum_congr rfl fun x _ => by
        simp only [show y = e x ↔ x = e.symm y from
          ⟨fun h => by rw [h, e.symm_apply_apply], fun h => by rw [h, e.apply_symm_apply]⟩]
      rw [hrew]; simp
    rw [hsum1, mul_one]
  have hdet : determinism T = 1 := by unfold determinism; rw [hmre0, zero_div, sub_zero]
  have hdeg : degeneracy T = 0 := by
    unfold degeneracy; rw [hme_unif, shannonEnt_uniform hn1, div_self hlog_pos.ne', sub_self]
  exact ⟨hdet, hdeg, by unfold causalPrimitives; linarith⟩

end CE2Primitives

end VerificationKernel.Foundations.Emergence.CausalEmergenceMultiscaleRDT
