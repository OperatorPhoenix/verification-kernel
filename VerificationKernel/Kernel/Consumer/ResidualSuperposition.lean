import VerificationKernel.Kernel.Decisions.PairedNormalization
import Mathlib.Analysis.Normed.Module.Normalize

/-! Positive attention shift, weighted second moments, normalized blends and conservation. -/

namespace VerificationKernel.Mechanics.Recovered.ResidualSuperposition
noncomputable section

variable {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- I indexes exactly the eligible positions, possibly the subtype of an interior mask. -/
def shift (c b : I → ℝ) (i : I) : ℝ := max 0 (c i - b i)

def attentionWeight (c b : I → ℝ) (i : I) : ℝ :=
  shift c b i / ∑ j, shift c b j

theorem sink_zero (c b : I → ℝ) (i : I) (h : c i ≤ b i) :
    attentionWeight c b i = 0 := by
  simp [attentionWeight, shift, max_eq_left (sub_nonpos.mpr h)]

theorem shift_simplex (c b : I → ℝ) (hp : 0 < ∑ j, shift c b j) :
    (∀ i, 0 ≤ attentionWeight c b i) ∧ (∑ i, attentionWeight c b i) = 1 := by
  exact ⟨fun i => div_nonneg (le_max_left ..) hp.le, by
    simp only [attentionWeight, ← Finset.sum_div, div_self hp.ne']⟩

/-- If raw rows share shape q but have unequal totals, an additive denominator
regularizer leaves this position-wise difference even in real arithmetic. -/
theorem regularized_shift (q c b e : ℝ) (hc : 0 < c+e) (hb : 0 < b+e) :
    q*c/(c+e) - q*b/(b+e) = q*e*(c-b)/((c+e)*(b+e)) := by
  field_simp
  ring

def mean (a : I → ℝ) (x : I → E) : E := ∑ i, a i • x i

def energy (a : I → ℝ) (x : I → E) : ℝ := ∑ i, a i * ‖x i‖^2

theorem linear_read {F : Type*} [AddCommGroup F] [Module ℝ F]
    (W : E →ₗ[ℝ] F) (a : I → ℝ) (x : I → E) :
    W (mean a x) = ∑ i, a i • W (x i) := by simp [mean]

theorem variance_gap (a : I → ℝ) (x : I → E) (ha : ∑ i, a i = 1) :
    energy a x - ‖mean a x‖^2 = ∑ i, a i * ‖x i - mean a x‖^2 := by
  let m := mean a x
  have cross : (∑ i, a i * inner ℝ (x i) m) = ‖m‖^2 := by
    calc
      _ = inner ℝ (mean a x) m := by simp [mean, sum_inner, real_inner_smul_left]
      _ = _ := real_inner_self_eq_norm_sq _
  change energy a x - ‖m‖^2 = _
  calc
    _ = (∑ i, a i * ‖x i‖^2) - 2*(∑ i, a i * inner ℝ (x i) m) +
        (∑ i, a i)*‖m‖^2 := by rw [cross, ha]; unfold energy; ring
    _ = ∑ i, a i * ‖x i - m‖^2 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sub_sq_real]
      ring

theorem jensen (a : I → ℝ) (x : I → E) (ha : ∑ i, a i = 1) (hn : ∀ i, 0 ≤ a i) :
    ‖mean a x‖^2 ≤ energy a x := by
  apply sub_nonneg.mp
  rw [variance_gap a x ha]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (sq_nonneg _)

theorem strict_iff (a : I → ℝ) (x : I → E) (ha : ∑ i, a i = 1) (hn : ∀ i, 0 ≤ a i) :
    ‖mean a x‖^2 < energy a x ↔ ∃ i, 0 < a i ∧ x i ≠ mean a x := by
  rw [← sub_pos, variance_gap a x ha, Finset.sum_pos_iff_of_nonneg
    (fun i _ => mul_nonneg (hn i) (sq_nonneg _))]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  constructor
  · intro h
    rcases (hn i).eq_or_lt with hz | hp
    · simp [← hz] at h
    · exact ⟨hp, fun he => by simp [he] at h⟩
  · rintro ⟨hp, hv⟩
    exact mul_pos hp (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)) _)

/-- A common signed concept numerator survives averaging. The positive-scale
comparison is against the root of the weighted second moment. -/
theorem shared_contrast (a : I → ℝ) (x : I → E) (ha : ∑ i, a i = 1)
    (v : E) (c : ℝ) (hc : ∀ i, 0 < a i → inner ℝ v (x i) = c)
    (hn : ∀ i, 0 ≤ a i) : inner ℝ v (mean a x) = c := by
  rw [mean, inner_sum]
  calc
    _ = ∑ i, a i * c := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_right]
      rcases (hn i).eq_or_lt with hz | hp
      · simp [← hz]
      · rw [hc i hp]
    _ = c := by rw [← Finset.sum_mul, ha, one_mul]

theorem shared_rms_gain (x : I → E) (a : I → ℝ) (v : E) (c d e : ℝ)
    (ha : ∑ i, a i = 1) (hn : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 < a i → inner ℝ v (x i) = c)
    (hd : 0 < d) (he : 0 < e) (hpos : 0 < c)
    (hvar : ∃ i, 0 < a i ∧ x i ≠ mean a x) :
    c / Real.sqrt (e + energy a x / d) < PairedNormalizationRemainder.pure d e v (mean a x) := by
  unfold PairedNormalizationRemainder.pure
  rw [shared_contrast a x ha v c hc hn]
  apply div_lt_div_of_pos_left hpos (PairedNormalizationRemainder.scale_pos d e _ hd he)
  apply Real.sqrt_lt_sqrt (by positivity)
  exact add_lt_add_right (div_lt_div_of_pos_right ((strict_iff a x ha hn).mpr hvar) hd) _

theorem blend_scale (x y : E) (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (1-t) • NormedSpace.normalize (a • x) + t • NormedSpace.normalize (b • y) =
    (1-t) • NormedSpace.normalize x + t • NormedSpace.normalize y := by
  rw [NormedSpace.normalize_smul_of_pos ha, NormedSpace.normalize_smul_of_pos hb]

/-- For nonzero raw states take u and v to be their unit directions. -/
theorem blend_geometry (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    let m := (1-t) • u + t • v
    let c := inner ℝ u v
    ‖m‖^2 = (1-t)^2 + t^2 + 2*t*(1-t)*c ∧
      (1-2*t)^2 ≤ ‖m‖^2 ∧ ‖m‖^2 ≤ 1 ∧ (m = 0 ↔ t = 1/2 ∧ c = -1) := by
  dsimp only
  have cosBounds := abs_le.mp (abs_real_inner_le_norm u v)
  rw [hu, hv, one_mul] at cosBounds
  have pos : 0 ≤ 2*t*(1-t) := by positivity
  have geom : ‖(1-t) • u + t • v‖^2 = (1-t)^2 + t^2 + 2*t*(1-t)*inner ℝ u v := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
    simp only [norm_smul, Real.norm_eq_abs, hu, hv, mul_one, sq_abs]
    ring
  have lower : (1-2*t)^2 ≤ ‖(1-t) • u + t • v‖^2 := by
    rw [geom]
    nlinarith [mul_nonneg pos (show 0 ≤ inner ℝ u v+1 by linarith [cosBounds.1])]
  refine ⟨geom, lower, ?_, ?_⟩
  · rw [geom]
    nlinarith [mul_nonneg pos (sub_nonneg.mpr cosBounds.2)]
  · constructor
    · intro hz
      rw [hz, norm_zero] at lower geom
      have ht : t = 1/2 := by nlinarith [sq_nonneg (1-2*t)]
      exact ⟨ht, by rw [ht] at geom; linarith⟩
    · rintro ⟨rfl, hc⟩
      rw [hc] at geom
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg ((1-(1/2 : ℝ)) • u + (1/2 : ℝ) • v)]

theorem antipodal_iff (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner ℝ u v = -1 ↔ v = -u := by
  have h := norm_add_sq_real u v
  rw [hu, hv] at h
  constructor
  · intro hc
    have hz : ‖u+v‖ = 0 := by nlinarith [norm_nonneg (u+v)]
    have he := norm_eq_zero.mp hz
    calc
      v = (u+v)-u := by abel
      _ = -u := by rw [he, zero_sub]
  · rintro rfl
    simp [inner_neg_right, hu]

theorem unequal_blend_zero (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (r s t : ℝ) (hr : 0 < r) (hs : 0 < s) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((1-t)*r) • u + (t*s) • v = 0 ↔ t = r/(r+s) ∧ v = -u := by
  have hrs := add_pos hr hs
  have balance : (1-t)*r = t*s ↔ t = r/(r+s) := by
    rw [eq_div_iff hrs.ne']
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have mag := congrArg norm (eq_neg_of_add_eq_zero_left h)
    simp only [norm_neg, norm_smul, Real.norm_eq_abs, hu, hv, mul_one,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h1) hr.le), abs_of_nonneg (mul_nonneg h0 hs.le)] at mag
    have ht := balance.mp mag
    have htpos : 0 < t := ht ▸ div_pos hr hrs
    rw [mag, ← smul_add] at h
    have zero := (smul_eq_zero.mp h).resolve_left (mul_pos htpos hs).ne'
    exact ⟨ht, by rwa [← add_right_inj u, add_neg_cancel]⟩
  · rintro ⟨ht, rfl⟩
    rw [balance.mpr ht, smul_neg, add_neg_cancel]

/-- The actual fixed-epsilon RMS length is norm(x)/scale(x). A common sqrt(d)
factor cancels in the blend coefficient. Nonzero residuals may have unequal lengths. -/
theorem rms_blend_zero (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) (d e t : ℝ)
    (hd : 0 < d) (he : 0 < e) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    let scale : E → ℝ := PairedNormalizationRemainder.scale d e
    let r := ‖x‖ / scale x
    let s := ‖y‖ / scale y
    (1-t) • ((scale x)⁻¹ • x) + t • ((scale y)⁻¹ • y) = 0 ↔
      t = r/(r+s) ∧ NormedSpace.normalize y = -NormedSpace.normalize x := by
  let scale : E → ℝ := PairedNormalizationRemainder.scale d e
  have factor (z : E) (w : ℝ) :
      (w*(‖z‖/scale z)) • NormedSpace.normalize z = w • ((scale z)⁻¹ • z) := by
    rw [div_eq_inv_mul, mul_smul, mul_smul, NormedSpace.norm_smul_normalize]
  have h := unequal_blend_zero (NormedSpace.normalize x) (NormedSpace.normalize y)
    (NormedSpace.norm_normalize hx) (NormedSpace.norm_normalize hy) (‖x‖/scale x) (‖y‖/scale y) t
    (div_pos (norm_pos_iff.mpr hx) (PairedNormalizationRemainder.scale_pos d e x hd he))
    (div_pos (norm_pos_iff.mpr hy) (PairedNormalizationRemainder.scale_pos d e y hd he)) h0 h1
  simpa only [factor] using h

section Uniform
variable {n : ℕ} [NeZero n]

private theorem uniform_sum : (∑ _ : Fin n, (n : ℝ)⁻¹) = 1 := by
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp [hp]

theorem sample_split (x : Fin n → E) :
    let w := (n : ℝ)⁻¹
    let m := mean (fun _ => w) x
    w * (∑ i, ‖x i‖^2) = ‖m‖^2 + w * (∑ i, ‖x i-m‖^2) := by
  dsimp only
  have h := variance_gap (fun _ : Fin n => (n : ℝ)⁻¹) x uniform_sum
  simp only [energy, ← Finset.mul_sum] at h
  linarith

theorem conservation_index (x : Fin n → E) :
    let a := fun _ : Fin n => (n : ℝ)⁻¹
    let m := mean a x
    let e := energy a x
    0 < e → 0 ≤ ‖m‖^2/e ∧ ‖m‖^2/e ≤ 1 ∧ (‖m‖^2/e = 1 ↔ ∀ i, x i = m) := by
  let a := fun _ : Fin n => (n : ℝ)⁻¹
  have hp (i : Fin n) : 0 < a i := inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  have le := jensen a x uniform_sum fun i => (hp i).le
  have strict := strict_iff a x uniform_sum fun i => (hp i).le
  change 0 < energy a x → _
  intro he
  refine ⟨div_nonneg (sq_nonneg _) he.le, (div_le_one he).mpr le, ?_⟩
  rw [div_eq_one_iff_eq he.ne']
  change ‖mean a x‖^2 = energy a x ↔ ∀ i, x i = mean a x
  rw [le_antisymm_iff, and_iff_right le, ← not_lt, strict]
  simp [hp]

end Uniform

/-- The highest-weight state and the mixture of individually unit-normalized
scores can both have the opposite sign from the normalized residual mixture. -/
theorem ranking_reversal :
    (3/4 : ℝ) > 1/4 ∧ (3/4 : ℝ)*1 + (1/4)*(-4) < 0 ∧
      0 < (3/4 : ℝ)*NormedSpace.normalize (1 : ℝ) + (1/4)*NormedSpace.normalize (-4 : ℝ) := by
  norm_num [NormedSpace.normalize, Real.norm_eq_abs]

end
end VerificationKernel.Mechanics.Recovered.ResidualSuperposition
