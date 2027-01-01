import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic
import VerificationKernel.Kernel.Semantics.EntropyContinuity
import VerificationKernel.Kernel.Semantics.FiniteChannelScore

/-! # The attained total-variation modulus for the normalized causal score -/

set_option autoImplicit false

namespace VerificationKernel.Foundations.Emergence.SharpEntropyContinuity

open scoped BigOperators
open Finset
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open VerificationKernel.Foundations.Emergence.CausalEmergenceMultiscaleRDT

section HolderComparison

/-- The threshold `1 - 1/n` lies in `[0, 1)` for `n ≥ 2`. -/
theorem one_sub_inv_mem {n : ℕ} (hn : 2 ≤ n) : 0 ≤ 1 - 1 / (n : ℝ) ∧ 1 - 1 / (n : ℝ) < 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by rw [sub_nonneg, div_le_one (by linarith)]; linarith, ?_⟩
  have : 0 < 1 / (n : ℝ) := by positivity
  linarith

end HolderComparison

section EntropyInequalities

/-- Superadditivity of `t log t` over a finite family of nonnegative terms. -/
theorem sum_mul_log_le_mul_log_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i * Real.log (f i) ≤ (∑ i ∈ s, f i) * Real.log (∑ i ∈ s, f i) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rcases (hf i hi).eq_or_lt with h | h
  · rw [← h]; simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (Finset.single_le_sum hf hi)) h.le

/-- Entropy of a nonnegative family on `s` is at most `log |s|` times its mass, in unnormalised
form: `-∑ f log f ≤ -(∑ f) log (∑ f) + (∑ f) log |s|` (`gibbs_sum_le` against the uniform vector). -/
theorem neg_sum_mul_log_le_log_card {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    -∑ i ∈ s, f i * Real.log (f i) ≤
      -((∑ i ∈ s, f i) * Real.log (∑ i ∈ s, f i)) + (∑ i ∈ s, f i) * Real.log s.card := by
  rcases (Finset.sum_nonneg hf).eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp h0.symm
    rw [Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul], ← h0]
    simp
  · have hne : s.Nonempty := Finset.nonempty_of_sum_ne_zero hpos.ne'
    have hcard : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
    have hg := VerificationKernel.Foundations.Attention.LongContextAttentionDilution.gibbs_sum_le s f
      (fun _ => (∑ i ∈ s, f i) / s.card) hf (fun _ _ => div_pos hpos hcard)
    rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne',
      Real.log_div hpos.ne' hcard.ne', sub_self] at hg
    linarith

/-- **Unnormalised `I(A; B) ≥ 0`.** For a nonnegative array `g` with row sums `r`, column sums
`c` and total `s`: `∑ r log r + ∑ c log c ≤ ∑ g log g + s log s`. -/
theorem rows_add_cols_mul_log_le {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℝ)
    (hg : ∀ a b, 0 ≤ g a b) (r : α → ℝ) (hr : ∀ a, r a = ∑ b, g a b) (c : β → ℝ)
    (hc : ∀ b, c b = ∑ a, g a b) (s : ℝ) (hs : s = ∑ a, r a) :
    ∑ a, r a * Real.log (r a) + ∑ b, c b * Real.log (c b) ≤
      ∑ a, ∑ b, g a b * Real.log (g a b) + s * Real.log s := by
  have hr0 : ∀ a, 0 ≤ r a := fun a => by rw [hr]; exact Finset.sum_nonneg fun b _ => hg a b
  have hc0 : ∀ b, 0 ≤ c b := fun b => by rw [hc]; exact Finset.sum_nonneg fun a _ => hg a b
  have hs0 : 0 ≤ s := by rw [hs]; exact Finset.sum_nonneg fun a _ => hr0 a
  have hgr : ∀ a b, g a b ≤ r a := fun a b => by
    rw [hr]; exact Finset.single_le_sum (fun b _ => hg a b) (Finset.mem_univ b)
  have hgc : ∀ a b, g a b ≤ c b := fun a b => by
    rw [hc]; exact Finset.single_le_sum (fun a _ => hg a b) (Finset.mem_univ a)
  have hrs : ∀ a, r a ≤ s := fun a => by
    rw [hs]; exact Finset.single_le_sum (fun a _ => hr0 a) (Finset.mem_univ a)
  have hsc : s = ∑ b, c b := by
    rw [hs, Finset.sum_congr rfl fun a _ => hr a, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (hc b).symm
  have key : ∀ a b, g a b * Real.log (r a) + g a b * Real.log (c b) - g a b * Real.log s -
      g a b * Real.log (g a b) ≤ r a * c b / s - g a b := fun a b => by
    rcases (hg a b).eq_or_lt with h | h
    · rw [← h]
      have : 0 ≤ r a * c b / s := div_nonneg (mul_nonneg (hr0 a) (hc0 b)) hs0
      simp only [zero_mul, sub_zero, add_zero]
      linarith
    · have hra : 0 < r a := h.trans_le (hgr a b)
      have hcb : 0 < c b := h.trans_le (hgc a b)
      have hsp : 0 < s := hra.trans_le (hrs a)
      have h1 := mul_log_sub_mul_log_le (hg a b) (div_pos (mul_pos hra hcb) hsp)
      rw [Real.log_div (mul_pos hra hcb).ne' hsp.ne', Real.log_mul hra.ne' hcb.ne'] at h1
      linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset α)) =>
    Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset β)) => key a b
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have e1 : ∑ a, ∑ b, g a b * Real.log (r a) = ∑ a, r a * Real.log (r a) :=
    Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, ← hr]
  have e2 : ∑ a, ∑ b, g a b * Real.log (c b) = ∑ b, c b * Real.log (c b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, ← hc]
  have e3 : ∑ a, ∑ b, g a b * Real.log s = s * Real.log s := by
    rw [hs, Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, ← hr], ← Finset.sum_mul]
  have e4 : ∑ a, ∑ b, r a * c b / s = s * s / s := by
    simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, ← hsc, ← hs]
  have e5 : ∑ a, ∑ b, g a b = s := by
    rw [hs]; exact Finset.sum_congr rfl fun a _ => (hr a).symm
  rw [e1, e2, e3, e4, e5] at hsum
  have e6 : s * s / s - s = 0 := by
    rcases eq_or_ne s 0 with h | h
    · rw [h]; simp
    · rw [mul_self_div_self, sub_self]
  linarith

/-- **Unnormalised Fano inequality along the columns.** For a nonnegative square array `h` of
total mass `1` with off-diagonal mass `P = 1 - ∑ h y y`,
`∑_b col_b log col_b - ∑ h log h ≤ qaryEntropy |Y| P` (that is, `H(A | B) ≤ qaryEntropy |Y| P`). -/
theorem fano_columns {Y : Type*} [Fintype Y] [DecidableEq Y] (h : Y → Y → ℝ)
    (hh : ∀ a b, 0 ≤ h a b) (hmass : ∑ a, ∑ b, h a b = 1) :
    ∑ b, (∑ a, h a b) * Real.log (∑ a, h a b) - ∑ a, ∑ b, h a b * Real.log (h a b) ≤
      Real.qaryEntropy (Fintype.card Y) (1 - ∑ y, h y y) := by
  obtain ⟨e, he⟩ : ∃ e : Y → ℝ, ∀ b, e b = ∑ a ∈ Finset.univ.erase b, h a b := ⟨_, fun _ => rfl⟩
  have he0 : ∀ b, 0 ≤ e b := fun b => by rw [he]; exact Finset.sum_nonneg fun a _ => hh a b
  have hd0 : ∀ b, 0 ≤ h b b := fun b => hh b b
  have hcol : ∀ b, ∑ a, h a b = h b b + e b := fun b => by
    rw [he]; exact (Finset.add_sum_erase _ (fun a => h a b) (Finset.mem_univ b)).symm
  have hcolL : ∀ b, ∑ a, h a b * Real.log (h a b) =
      h b b * Real.log (h b b) + ∑ a ∈ Finset.univ.erase b, h a b * Real.log (h a b) := fun b =>
    (Finset.add_sum_erase _ (fun a => h a b * Real.log (h a b)) (Finset.mem_univ b)).symm
  have hcard : ∀ b, ((Finset.univ.erase b).card : ℝ) = (Fintype.card Y : ℝ) - 1 := fun b => by
    have hY : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨b⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card Y), Nat.cast_one]
  have hU : ∀ b, -∑ a ∈ Finset.univ.erase b, h a b * Real.log (h a b) ≤
      -(e b * Real.log (e b)) + e b * Real.log ((Fintype.card Y : ℝ) - 1) := fun b => by
    have := neg_sum_mul_log_le_log_card (Finset.univ.erase b) (fun a => h a b)
      (fun a _ => hh a b)
    rw [hcard b, ← he b] at this
    exact this
  have hsd : ∑ b, h b b = 1 - (1 - ∑ y, h y y) := by ring
  have hse : ∑ b, e b = 1 - ∑ y, h y y := by
    have h1 : ∑ b, ∑ a, h a b = 1 := by rw [Finset.sum_comm]; exact hmass
    rw [Finset.sum_congr rfl fun b _ => hcol b, Finset.sum_add_distrib] at h1
    linarith
  set P := 1 - ∑ y, h y y with hP
  have hP0 : 0 ≤ P := by rw [← hse]; exact Finset.sum_nonneg fun b _ => he0 b
  have hP1 : P ≤ 1 := by
    have : 0 ≤ ∑ y, h y y := Finset.sum_nonneg fun y _ => hd0 y
    linarith
  -- the binary part
  have hbin : ∑ b, ((h b b + e b) * Real.log (h b b + e b) - h b b * Real.log (h b b) -
      e b * Real.log (e b)) ≤ Real.binEntropy P := by
    rcases hP0.eq_or_lt with hP0' | hPpos
    · have hez : ∀ b, e b = 0 := fun b =>
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => he0 y).mp (hse.trans hP0'.symm) b
          (Finset.mem_univ b)
      rw [← hP0', Real.binEntropy_zero]
      exact le_of_eq (Finset.sum_eq_zero fun b _ => by rw [hez b]; simp)
    · rcases hP1.eq_or_lt with hP1' | hPlt1
      · have hdz : ∀ b, h b b = 0 := fun b =>
          (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hd0 y).mp
            (by rw [hsd, hP1', sub_self]) b (Finset.mem_univ b)
        rw [hP1', Real.binEntropy_one]
        exact le_of_eq (Finset.sum_eq_zero fun b _ => by rw [hdz b]; simp)
      · have hw := Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset Y)) =>
          mul_log_add_le_of_weights (hd0 b) (he0 b) hPpos hPlt1
        simp only [Finset.sum_add_distrib] at hw
        have e1 : ∑ b, h b b * Real.log (1 - P) = (1 - P) * Real.log (1 - P) := by
          rw [← Finset.sum_mul, hsd]
        have e2 : ∑ b, e b * Real.log P = P * Real.log P := by rw [← Finset.sum_mul, hse]
        rw [e1, e2] at hw
        rw [binEntropy_eq_neg_mul_log, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        linarith
  have hcolsum : ∑ b, ((∑ a, h a b) * Real.log (∑ a, h a b) -
      ∑ a, h a b * Real.log (h a b)) ≤ Real.binEntropy P + P * Real.log ((Fintype.card Y : ℝ) - 1) := by
    have hle : ∀ b, (∑ a, h a b) * Real.log (∑ a, h a b) - ∑ a, h a b * Real.log (h a b) ≤
        ((h b b + e b) * Real.log (h b b + e b) - h b b * Real.log (h b b) -
          e b * Real.log (e b)) + e b * Real.log ((Fintype.card Y : ℝ) - 1) := fun b => by
      rw [hcol b, hcolL b]
      linarith [hU b]
    have := Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset Y)) => hle b
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hse] at this
    linarith
  rw [Finset.sum_sub_distrib] at hcolsum
  rw [Finset.sum_comm (f := fun a b => h a b * Real.log (h a b)),
    qaryEntropy_eq_mul_log_add_binEntropy]
  linarith

end EntropyInequalities

section MaximalCoupling

/-- The excess masses of two probability vectors both equal their TV distance:
`∑ (p - min p q) = ∑ (q - min p q) = TV(p, q)`. -/
theorem sum_sub_min_eq_tvDist {Y : Type*} [Fintype Y] {p q : Y → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) :
    ∑ y, (p y - min (p y) (q y)) = tvDist p q ∧ ∑ y, (q y - min (p y) (q y)) = tvDist p q := by
  have hab : ∀ y, (p y - min (p y) (q y)) + (q y - min (p y) (q y)) = |p y - q y| := fun y => by
    rcases le_total (p y) (q y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have h1 : ∑ y, (p y - min (p y) (q y)) + ∑ y, (q y - min (p y) (q y)) = 2 * tvDist p q := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun y _ => hab y]; unfold tvDist; ring
  have h2 : ∑ y, (p y - min (p y) (q y)) - ∑ y, (q y - min (p y) (q y)) = 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun y _ =>
      show (p y - min (p y) (q y)) - (q y - min (p y) (q y)) = p y - q y by ring,
      Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  constructor <;> linarith

/-- The maximal coupling of `p` and `q`: the common part `min p q` on the diagonal plus the
product of the two excesses normalised by `TV(p, q)`. -/
noncomputable def maxCoupling {Y : Type*} [Fintype Y] [DecidableEq Y] (p q : Y → ℝ)
    (y₁ y₂ : Y) : ℝ :=
  (if y₁ = y₂ then min (p y₁) (q y₁) else 0) +
    (p y₁ - min (p y₁) (q y₁)) * (q y₂ - min (p y₂) (q y₂)) / tvDist p q

/-- The maximal coupling is nonnegative. -/
theorem maxCoupling_nonneg {Y : Type*} [Fintype Y] [DecidableEq Y] {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (y₁ y₂ : Y) : 0 ≤ maxCoupling p q y₁ y₂ := by
  unfold maxCoupling
  have h1 : 0 ≤ (if y₁ = y₂ then min (p y₁) (q y₁) else 0) := by
    split_ifs
    · exact le_min (hp.1 _) (hq.1 _)
    · exact le_rfl
  exact add_nonneg h1 (div_nonneg (mul_nonneg (sub_nonneg.2 (min_le_left _ _))
    (sub_nonneg.2 (min_le_right _ _))) (tvDist_nonneg p q))

/-- First marginal of the maximal coupling. -/
theorem sum_maxCoupling_right {Y : Type*} [Fintype Y] [DecidableEq Y] {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (y₁ : Y) : ∑ y₂, maxCoupling p q y₁ y₂ = p y₁ := by
  obtain ⟨ha, hb⟩ := sum_sub_min_eq_tvDist hp hq
  unfold maxCoupling
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ y₁ (fun _ => min (p y₁) (q y₁)),
    if_pos (Finset.mem_univ _)]
  simp_rw [mul_div_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_div, hb]
  rcases eq_or_ne (tvDist p q) 0 with h0 | h0
  · have hz : p y₁ - min (p y₁) (q y₁) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sub_nonneg.2 (min_le_left (p y) (q y))).mp
        (ha.trans h0) y₁ (Finset.mem_univ _)
    rw [hz, zero_mul]; linarith
  · rw [div_self h0, mul_one]; ring

/-- Second marginal of the maximal coupling. -/
theorem sum_maxCoupling_left {Y : Type*} [Fintype Y] [DecidableEq Y] {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (y₂ : Y) : ∑ y₁, maxCoupling p q y₁ y₂ = q y₂ := by
  obtain ⟨ha, hb⟩ := sum_sub_min_eq_tvDist hp hq
  unfold maxCoupling
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y₂ (fun y => min (p y) (q y)),
    if_pos (Finset.mem_univ _)]
  simp_rw [mul_comm (p _ - min (p _) (q _)) (q y₂ - min (p y₂) (q y₂)), mul_div_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_div, ha]
  rcases eq_or_ne (tvDist p q) 0 with h0 | h0
  · have hz : q y₂ - min (p y₂) (q y₂) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sub_nonneg.2 (min_le_right (p y) (q y))).mp
        (hb.trans h0) y₂ (Finset.mem_univ _)
    rw [hz, zero_mul]; linarith
  · rw [div_self h0, mul_one]; ring

/-- The diagonal of the maximal coupling carries mass `1 - TV(p, q)`. -/
theorem sum_maxCoupling_diag {Y : Type*} [Fintype Y] [DecidableEq Y] {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) : ∑ y, maxCoupling p q y y = 1 - tvDist p q := by
  obtain ⟨ha, -⟩ := sum_sub_min_eq_tvDist hp hq
  have hprod : ∀ y, (p y - min (p y) (q y)) * (q y - min (p y) (q y)) = 0 := fun y => by
    rcases le_total (p y) (q y) with h | h
    · rw [min_eq_left h, sub_self, zero_mul]
    · rw [min_eq_right h, sub_self, mul_zero]
  have hm : ∑ y, min (p y) (q y) = 1 - tvDist p q := by
    rw [← ha, Finset.sum_sub_distrib, hp.2]; ring
  unfold maxCoupling
  simp only [hprod, zero_div, add_zero]
  exact hm

end MaximalCoupling

section SharpCausalPrimitives

/-- `∑_x ∑_y (c T x y) log (c T x y) = -meanRowEnt T - log n` for `c = 1/n` and a stochastic `T`. -/
theorem sum_mul_log_scaled_eq {Q : Type*} [Fintype Q] {T : Q → Q → ℝ}
    (hT : IsStochasticChannel T) (hn : 1 ≤ Fintype.card Q) {c : ℝ}
    (hc : c = 1 / (Fintype.card Q : ℝ)) :
    ∑ x, ∑ y, c * T x y * Real.log (c * T x y) = -meanRowEnt T - Real.log (Fintype.card Q : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card Q := by exact_mod_cast hn
  have hc_pos : 0 < c := by rw [hc]; positivity
  have hpt : ∀ x y, c * T x y * Real.log (c * T x y) =
      c * (T x y * Real.log (T x y)) - c * Real.log (Fintype.card Q : ℝ) * T x y := fun x y => by
    rcases ((hT x).1 y).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_mul hc_pos.ne' h.ne', hc, one_div, Real.log_inv]; ring
  have hcn : c * (Fintype.card Q : ℝ) = 1 := by rw [hc]; field_simp
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hpt x y]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, (hT _).2, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  unfold meanRowEnt shannonEnt
  rw [Finset.sum_neg_distrib, ← hc]
  linear_combination (-Real.log (Fintype.card Q : ℝ)) * hcn

/-- **Mutual-information comparison through the maximal coupling.** For stochastic channels on a
finite `Q` with average row TV distance `ε̄`,
`(H(E₁) - R₁) - (H(E₂) - R₂) ≤ qaryEntropy |Q| ε̄`, where `E` is the uniform-input mean effect and
`R` the mean row entropy (`H(E) - R = I(X_unif; Y)`). Proof: couple the rows maximally, so
`I(X; Y₁) - I(X; Y₂) ≤ H(Y₁ | Y₂)` (marginalisation and submodularity of entropy) and
`H(Y₁ | Y₂) ≤ qaryEntropy |Q| P(Y₁ ≠ Y₂)` (Fano), with `P(Y₁ ≠ Y₂) = ε̄`. -/
theorem mutualInfo_sub_le_qaryEntropy_avg {Q : Type*} [Fintype Q] {T₁ T₂ : Q → Q → ℝ}
    (hT₁ : IsStochasticChannel T₁) (hT₂ : IsStochasticChannel T₂) (hn : 1 ≤ Fintype.card Q) :
    (shannonEnt (meanEffect T₁) - meanRowEnt T₁) - (shannonEnt (meanEffect T₂) - meanRowEnt T₂) ≤
      Real.qaryEntropy (Fintype.card Q)
        ((1 / (Fintype.card Q : ℝ)) * ∑ x, tvDist (T₁ x) (T₂ x)) := by
  classical
  have hn_pos : (0 : ℝ) < Fintype.card Q := by exact_mod_cast hn
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (Fintype.card Q : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcn : c * (Fintype.card Q : ℝ) = 1 := by rw [hc]; field_simp
  rw [← hc]
  obtain ⟨J, hJ⟩ : ∃ J : Q → Q → Q → ℝ,
      ∀ x y₁ y₂, J x y₁ y₂ = c * maxCoupling (T₁ x) (T₂ x) y₁ y₂ := ⟨_, fun _ _ _ => rfl⟩
  have hJ0 : ∀ x y₁ y₂, 0 ≤ J x y₁ y₂ := fun x y₁ y₂ => by
    rw [hJ]; exact mul_nonneg hc0 (maxCoupling_nonneg (hT₁ x) (hT₂ x) y₁ y₂)
  have hJ1 : ∀ x y₁, ∑ y₂, J x y₁ y₂ = c * T₁ x y₁ := fun x y₁ => by
    simp_rw [hJ]; rw [← Finset.mul_sum, sum_maxCoupling_right (hT₁ x) (hT₂ x)]
  have hJ2 : ∀ x y₂, ∑ y₁, J x y₁ y₂ = c * T₂ x y₂ := fun x y₂ => by
    simp_rw [hJ]; rw [← Finset.mul_sum, sum_maxCoupling_left (hT₁ x) (hT₂ x)]
  obtain ⟨h, hh⟩ : ∃ h : Q → Q → ℝ, ∀ y₁ y₂, h y₁ y₂ = ∑ x, J x y₁ y₂ := ⟨_, fun _ _ => rfl⟩
  have hh0 : ∀ y₁ y₂, 0 ≤ h y₁ y₂ := fun y₁ y₂ => by
    rw [hh]; exact Finset.sum_nonneg fun x _ => hJ0 x y₁ y₂
  have hE₁ : ∀ y₁, ∑ x, c * T₁ x y₁ = meanEffect T₁ y₁ := fun y₁ => by
    unfold meanEffect; rw [Finset.mul_sum, hc]
  have hE₂ : ∀ y₂, ∑ x, c * T₂ x y₂ = meanEffect T₂ y₂ := fun y₂ => by
    unfold meanEffect; rw [Finset.mul_sum, hc]
  have hcolh : ∀ y₂, ∑ y₁, h y₁ y₂ = meanEffect T₂ y₂ := fun y₂ => by
    simp_rw [hh]; rw [Finset.sum_comm]; simp_rw [hJ2]; exact hE₂ y₂
  have hmass : ∑ y₁, ∑ y₂, h y₁ y₂ = 1 := by
    rw [Finset.sum_comm]; simp_rw [hcolh]; exact (meanEffect_isProbDist hT₂ hn).2
  have hdiag : 1 - ∑ y, h y y = c * ∑ x, tvDist (T₁ x) (T₂ x) := by
    have hd : ∑ y, h y y = ∑ x, c * (1 - tvDist (T₁ x) (T₂ x)) := by
      simp_rw [hh, hJ]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by
        rw [← Finset.mul_sum, sum_maxCoupling_diag (hT₁ x) (hT₂ x)]
    rw [hd, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    linear_combination -hcn
  -- marginalising out `Y₁` does not increase entropy
  have hM : ∑ x, ∑ y₁, ∑ y₂, J x y₁ y₂ * Real.log (J x y₁ y₂) ≤
      ∑ x, ∑ y₂, c * T₂ x y₂ * Real.log (c * T₂ x y₂) := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y₂ _ => ?_
    have := sum_mul_log_le_mul_log_sum Finset.univ (fun y₁ => J x y₁ y₂) fun y₁ _ => hJ0 x y₁ y₂
    rwa [hJ2] at this
  -- submodularity, fibre by fibre in `Y₁`
  have hS : ∑ y₁, (∑ x, c * T₁ x y₁ * Real.log (c * T₁ x y₁) +
      ∑ y₂, h y₁ y₂ * Real.log (h y₁ y₂)) ≤
      ∑ y₁, (∑ x, ∑ y₂, J x y₁ y₂ * Real.log (J x y₁ y₂) +
        meanEffect T₁ y₁ * Real.log (meanEffect T₁ y₁)) :=
    Finset.sum_le_sum fun y₁ _ =>
      rows_add_cols_mul_log_le (fun x y₂ => J x y₁ y₂) (fun x y₂ => hJ0 x y₁ y₂)
        (fun x => c * T₁ x y₁) (fun x => (hJ1 x y₁).symm) (fun y₂ => h y₁ y₂)
        (fun y₂ => hh y₁ y₂) (meanEffect T₁ y₁) (hE₁ y₁).symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hS
  have eA : ∑ y₁, ∑ x, c * T₁ x y₁ * Real.log (c * T₁ x y₁) =
      ∑ x, ∑ y₁, c * T₁ x y₁ * Real.log (c * T₁ x y₁) := Finset.sum_comm
  have eB : ∑ y₁, ∑ x, ∑ y₂, J x y₁ y₂ * Real.log (J x y₁ y₂) =
      ∑ x, ∑ y₁, ∑ y₂, J x y₁ y₂ * Real.log (J x y₁ y₂) := Finset.sum_comm
  -- Fano along the columns of the `(Y₁, Y₂)` marginal
  have hF := fano_columns h hh0 hmass
  rw [hdiag] at hF
  simp_rw [hcolh] at hF
  have hI₁ := sum_mul_log_scaled_eq hT₁ hn hc
  have hI₂ := sum_mul_log_scaled_eq hT₂ hn hc
  unfold shannonEnt
  linarith

/-- One-sided sharp-rate CP comparison through the average row TV. -/
theorem causalPrimitives_sub_le_qaryEntropy_avg {Q : Type*} [Fintype Q] {T₁ T₂ : Q → Q → ℝ}
    (hT₁ : IsStochasticChannel T₁) (hT₂ : IsStochasticChannel T₂) (hn : 2 ≤ Fintype.card Q) :
    causalPrimitives T₁ - causalPrimitives T₂ ≤
      Real.qaryEntropy (Fintype.card Q)
          ((1 / (Fintype.card Q : ℝ)) * ∑ x, tvDist (T₁ x) (T₂ x)) /
        Real.log (Fintype.card Q : ℝ) := by
  have hlog_pos : 0 < Real.log (Fintype.card Q : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card Q by omega))
  rw [causalPrimitives_eq_mi_div_log, causalPrimitives_eq_mi_div_log, ← sub_div]
  exact div_le_div_of_nonneg_right (mutualInfo_sub_le_qaryEntropy_avg hT₁ hT₂ (by omega))
    hlog_pos.le

/-- **Sharp TV continuity of CE 2.0 causal primitives, average form.**
`|CP T₁ - CP T₂| ≤ qaryEntropy n (min ε̄ (1 - 1/n)) / log n`, `ε̄` the average row TV. -/
theorem abs_causalPrimitives_sub_le_qaryEntropy_avg {Q : Type*} [Fintype Q]
    {T₁ T₂ : Q → Q → ℝ} (hT₁ : IsStochasticChannel T₁) (hT₂ : IsStochasticChannel T₂)
    (hn : 2 ≤ Fintype.card Q) :
    |causalPrimitives T₁ - causalPrimitives T₂| ≤
      Real.qaryEntropy (Fintype.card Q)
          (min ((1 / (Fintype.card Q : ℝ)) * ∑ x, tvDist (T₁ x) (T₂ x))
            (1 - 1 / (Fintype.card Q : ℝ))) / Real.log (Fintype.card Q : ℝ) := by
  have hlog_pos : 0 < Real.log (Fintype.card Q : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card Q by omega))
  have hsymm : (1 / (Fintype.card Q : ℝ)) * ∑ x, tvDist (T₂ x) (T₁ x) =
      (1 / (Fintype.card Q : ℝ)) * ∑ x, tvDist (T₁ x) (T₂ x) := by simp_rw [tvDist_symm]
  by_cases ha : (1 / (Fintype.card Q : ℝ)) * ∑ x, tvDist (T₁ x) (T₂ x) ≤
      1 - 1 / (Fintype.card Q : ℝ)
  · rw [min_eq_left ha, abs_le]
    constructor
    · have h := causalPrimitives_sub_le_qaryEntropy_avg hT₂ hT₁ hn
      rw [hsymm] at h
      linarith
    · exact causalPrimitives_sub_le_qaryEntropy_avg hT₁ hT₂ hn
  · rw [min_eq_right (le_of_not_ge ha), qaryEntropy_one_sub_inv_eq_log hn, div_self hlog_pos.ne']
    have h1 := causalPrimitives_mem_Icc hT₁ hn
    have h2 := causalPrimitives_mem_Icc hT₂ hn
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Sharp TV continuity of CE 2.0 causal primitives.** If every row pair satisfies
`TV(T₁ q, T₂ q) ≤ δ` then `|CP T₁ - CP T₂| ≤ qaryEntropy n (min δ (1 - 1/n)) / log n`: the factor
`2` of `causalPrimitives_tv_continuity_qary_min` is removed, and the bound is attained
(`causalPrimitives_tv_modulus_isGreatest`). -/
theorem causalPrimitives_tv_continuity_sharp {Q : Type*} [Fintype Q]
    {T₁ T₂ : Q → Q → ℝ} (hT₁ : IsStochasticChannel T₁) (hT₂ : IsStochasticChannel T₂)
    (hn : 2 ≤ Fintype.card Q) {δ : ℝ} (hδ : ∀ q : Q, tvDist (T₁ q) (T₂ q) ≤ δ) :
    |causalPrimitives T₁ - causalPrimitives T₂| ≤
      Real.qaryEntropy (Fintype.card Q) (min δ (1 - 1 / (Fintype.card Q : ℝ))) /
        Real.log (Fintype.card Q : ℝ) := by
  have hn' : (2 : ℝ) ≤ (Fintype.card Q : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < Fintype.card Q := by linarith
  have hlog_pos : 0 < Real.log (Fintype.card Q : ℝ) := Real.log_pos (by linarith)
  have hthr0 := (one_sub_inv_mem hn).1
  have ha0 : 0 ≤ (1 / (Fintype.card Q : ℝ)) * ∑ x, tvDist (T₁ x) (T₂ x) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => tvDist_nonneg _ _)
  have haδ : (1 / (Fintype.card Q : ℝ)) * ∑ x, tvDist (T₁ x) (T₂ x) ≤ δ := by
    calc (1 / (Fintype.card Q : ℝ)) * ∑ x, tvDist (T₁ x) (T₂ x)
        ≤ (1 / (Fintype.card Q : ℝ)) * ∑ _x : Q, δ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hδ x) (by positivity)
      _ = δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  refine (abs_causalPrimitives_sub_le_qaryEntropy_avg hT₁ hT₂ hn).trans
    (div_le_div_of_nonneg_right ?_ hlog_pos.le)
  exact (Real.qaryEntropy_strictMonoOn hn).monotoneOn ⟨le_min ha0 hthr0, min_le_right _ _⟩
    ⟨le_min (ha0.trans haδ) hthr0, min_le_right _ _⟩ (min_le_min_right _ haδ)

/-- CE 2.0 causal primitives of the `n`-ary symmetric channel: `CP = 1 - qaryEntropy n ε / log n`
(its mean effect is uniform, so its degeneracy vanishes). -/
theorem causalPrimitives_qarySymmetricChannel {X : Type*} [Fintype X] [DecidableEq X]
    (hn : 2 ≤ Fintype.card X) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    causalPrimitives (qarySymmetricChannel X ε) =
      1 - Real.qaryEntropy (Fintype.card X) ε / Real.log (Fintype.card X : ℝ) := by
  have hn1 : 1 ≤ Fintype.card X := by omega
  have hlog_pos : 0 < Real.log (Fintype.card X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card X by omega))
  have hcol : ∀ y, ∑ x, qarySymmetricChannel X ε x y = 1 := fun y => by
    rw [← (qaryWitness_isProbDist hn y h0 h1).2]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxy : x = y
    · subst hxy; simp [qarySymmetricChannel]
    · simp [qarySymmetricChannel, hxy, Ne.symm hxy]
  have hme : meanEffect (qarySymmetricChannel X ε) = fun _ => 1 / (Fintype.card X : ℝ) :=
    funext fun y => by unfold meanEffect; rw [hcol y, mul_one]
  have hdeg : degeneracy (qarySymmetricChannel X ε) = 0 := by
    unfold degeneracy
    rw [hme, shannonEnt_uniform hn1, div_self hlog_pos.ne', sub_self]
  unfold causalPrimitives
  rw [determinism_qarySymmetricChannel hn h0, hdeg, sub_zero]

/-- **Exact modulus of continuity of CE 2.0 causal primitives in row TV.** For `n = |X| ≥ 2` and
`δ ≥ 0`, the largest `|CP T₁ - CP T₂|` over stochastic channels with all row TVs `≤ δ` is exactly
`qaryEntropy n (min δ (1 - 1/n)) / log n`, attained by the identity against the `n`-ary
symmetric channel. -/
theorem causalPrimitives_tv_modulus_isGreatest {X : Type*} [Fintype X]
    (hn : 2 ≤ Fintype.card X) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsGreatest {d : ℝ | ∃ T₁ T₂ : X → X → ℝ, IsStochasticChannel T₁ ∧ IsStochasticChannel T₂ ∧
        (∀ x, tvDist (T₁ x) (T₂ x) ≤ δ) ∧ d = |causalPrimitives T₁ - causalPrimitives T₂|}
      (Real.qaryEntropy (Fintype.card X) (min δ (1 - 1 / (Fintype.card X : ℝ))) /
        Real.log (Fintype.card X : ℝ)) := by
  classical
  have hn' : (2 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast hn
  obtain ⟨hthr0, hthr1⟩ := one_sub_inv_mem hn
  have h0 : 0 ≤ min δ (1 - 1 / (Fintype.card X : ℝ)) := le_min hδ hthr0
  have h1 : min δ (1 - 1 / (Fintype.card X : ℝ)) ≤ 1 := (min_le_right _ _).trans hthr1.le
  have hlog_pos : 0 < Real.log (Fintype.card X : ℝ) := Real.log_pos (by linarith)
  have hid : causalPrimitives (idChannel X) = 1 :=
    (causalPrimitives_eq_one_of_perm (Equiv.refl X) hn).2.2
  refine ⟨⟨idChannel X, qarySymmetricChannel X (min δ (1 - 1 / (Fintype.card X : ℝ))),
    idChannel_isStochasticChannel, qarySymmetricChannel_isStochasticChannel hn h0 h1,
    fun x => ?_, ?_⟩, ?_⟩
  · rw [tvDist_idChannel_qarySymmetricChannel hn h0 x]; exact min_le_left _ _
  · rw [hid, causalPrimitives_qarySymmetricChannel hn h0 h1,
      show (1 : ℝ) - (1 - Real.qaryEntropy (Fintype.card X) (min δ (1 - 1 / (Fintype.card X : ℝ))) /
        Real.log (Fintype.card X : ℝ)) = Real.qaryEntropy (Fintype.card X)
          (min δ (1 - 1 / (Fintype.card X : ℝ))) / Real.log (Fintype.card X : ℝ) by ring,
      abs_of_nonneg (div_nonneg (Real.qaryEntropy_nonneg h0 h1) hlog_pos.le)]
  · rintro d ⟨T₁, T₂, hT₁, hT₂, hδ', rfl⟩
    exact causalPrimitives_tv_continuity_sharp hT₁ hT₂ hn hδ'

end SharpCausalPrimitives

end VerificationKernel.Foundations.Emergence.SharpEntropyContinuity
