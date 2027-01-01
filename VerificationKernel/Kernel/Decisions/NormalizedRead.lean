import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Normalized Read

Eliminate the joint norm with its oriented slice, attainability and positive-scale premises.
-/

section

/-! A normalization shortcut may preserve a norm-bound observation while
failing exact residual composition. All source/native premises are separate. -/
namespace VerificationKernel.Mechanics.Recovered.NormalizedProjectionObservation
noncomputable section

section Algebra
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- C(v)=v-m(v)h and z*r is the rank-one normalization correction. -/
theorem centering_defect (A : E →ₗ[ℝ] F) (m r : E →ₗ[ℝ] ℝ) (h z v : E) :
    A ((v-m v • h)-r (v-m v • h) • z) - A ((v-m v • h)-r v • z) =
      (m v * r h) • A z := by
  simp only [map_sub, map_smul, smul_eq_mul]
  simp only [sub_smul, mul_smul]
  abel

theorem idempotent_factor (C : E →ₗ[ℝ] E) (Z : E →ₗ[ℝ] E)
    (A : E →ₗ[ℝ] F) (hC : C.comp C = C) :
    (A.comp (LinearMap.id-Z)).comp C = (A.comp (C-Z)).comp C := by
  ext v
  have h := LinearMap.congr_fun hC v
  simp only [LinearMap.comp_apply] at h
  simp [h]

theorem zero_consumer_defect (A : E →ₗ[ℝ] F) (m r : E →ₗ[ℝ] ℝ)
    (h z v : E) (g : F →ₗ[ℝ] ℝ) (hg : g (A z) = 0) :
    g (A ((v-m v • h)-r (v-m v • h) • z)) =
      g (A ((v-m v • h)-r v • z)) := by
  have hd := congrArg g (centering_defect A m r h z v)
  have hz : g (A ((v-m v • h)-r (v-m v • h) • z)) -
      g (A ((v-m v • h)-r v • z)) = 0 := by
    simpa [hg] using hd
  exact sub_eq_zero.mp hz

end Algebra

section Norm
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Norm-only observation: exact map equality with K is unnecessary. -/
theorem contractive_input_bound (C : E →ₗ[ℝ] E) (K : E →ₗ[ℝ] F)
    (bound : ℝ) (hb : 0 ≤ bound)
    (hc : ∀ v, ‖C v‖ ≤ ‖v‖) (hk : ∀ v, ‖K v‖ ≤ bound * ‖v‖) :
    ∀ v, ‖K (C v)‖ ≤ bound * ‖v‖ := by
  intro v
  exact (hk (C v)).trans (mul_le_mul_of_nonneg_left (hc v) hb)

/-- The rank-one contact retains its actual row/mean dependence. -/
theorem defect_norm (A : E →ₗ[ℝ] F) (m r : E →ₗ[ℝ] ℝ) (h z v : E) :
    ‖A ((v-m v • h)-r (v-m v • h) • z) - A ((v-m v • h)-r v • z)‖ =
      |m v * r h| * ‖A z‖ := by
  rw [centering_defect, norm_smul, Real.norm_eq_abs]

end Norm
end
end VerificationKernel.Mechanics.Recovered.NormalizedProjectionObservation

end

section

/-! Complete normalized linear read on a ball, in projection/norm coordinates.
The scalar slice carries the common numerator and denominator assignment.
Lifting extremizers to source records and native evaluation are separate. -/
namespace VerificationKernel.Mechanics.Recovered.NormalizedReadSlice
noncomputable section

def radius (r mu t : ℝ) : ℝ := Real.sqrt (r^2 - (t-mu)^2)
def lower (beta q : ℝ) : ℝ := max 0 (beta-q)
def upper (beta q : ℝ) : ℝ := beta+q
def admitted (r mu beta t s : ℝ) : Prop :=
  0 ≤ s ∧ (t-mu)^2 + (s-beta)^2 ≤ r^2
def score (D eps A b t s : ℝ) : ℝ :=
  b + A*t / Real.sqrt (eps + (t^2+s^2)/D)
def minimizingNorm (beta q t : ℝ) : ℝ :=
  if 0 ≤ t then upper beta q else lower beta q
def envelope (D eps A b r mu beta t : ℝ) : ℝ :=
  score D eps A b t (minimizingNorm beta (radius r mu t) t)

theorem radius_sq (r mu t : ℝ) (h : (t-mu)^2 ≤ r^2) :
    (radius r mu t)^2 = r^2-(t-mu)^2 :=
  Real.sq_sqrt (sub_nonneg.mpr h)

theorem radius_nonneg (r mu t : ℝ) : 0 ≤ radius r mu t := Real.sqrt_nonneg _

theorem lower_nonneg (beta q : ℝ) : 0 ≤ lower beta q := le_max_left _ _

theorem slice_bounds (r mu beta t s : ℝ) (h : admitted r mu beta t s) :
    (t-mu)^2 ≤ r^2 ∧ lower beta (radius r mu t) ≤ s ∧
      s ≤ upper beta (radius r mu t) := by
  obtain ⟨hs, hd⟩ := h
  have ht : (t-mu)^2 ≤ r^2 := by nlinarith [sq_nonneg (s-beta)]
  have hq := radius_nonneg r mu t
  have hq2 := radius_sq r mu t ht
  have hleft : beta-radius r mu t ≤ s := by
    nlinarith [sq_nonneg (s-beta+radius r mu t)]
  have hright : s ≤ beta+radius r mu t := by
    nlinarith [sq_nonneg (s-beta-radius r mu t)]
  exact ⟨ht, max_le hs hleft, hright⟩

theorem lower_admitted (r mu beta t : ℝ) (hb : 0 ≤ beta)
    (ht : (t-mu)^2 ≤ r^2) :
    admitted r mu beta t (lower beta (radius r mu t)) := by
  have hq := radius_nonneg r mu t
  have hq2 := radius_sq r mu t ht
  refine ⟨lower_nonneg _ _, ?_⟩
  by_cases h : 0 ≤ beta-radius r mu t
  · rw [lower, max_eq_right h]
    nlinarith
  · rw [lower, max_eq_left (le_of_not_ge h)]
    nlinarith

theorem upper_admitted (r mu beta t : ℝ) (hb : 0 ≤ beta)
    (ht : (t-mu)^2 ≤ r^2) :
    admitted r mu beta t (upper beta (radius r mu t)) := by
  have hq := radius_nonneg r mu t
  have hq2 := radius_sq r mu t ht
  constructor
  · exact add_nonneg hb hq
  · dsimp [upper]; nlinarith

theorem minimizing_admitted (r mu beta t : ℝ) (hb : 0 ≤ beta)
    (ht : (t-mu)^2 ≤ r^2) :
    admitted r mu beta t (minimizingNorm beta (radius r mu t) t) := by
  by_cases h : 0 ≤ t
  · simpa [minimizingNorm, h] using upper_admitted r mu beta t hb ht
  · simpa [minimizingNorm, h] using lower_admitted r mu beta t hb ht

theorem scale_pos (D eps t s : ℝ) (hD : 0 < D) (he : 0 < eps) :
    0 < Real.sqrt (eps+(t^2+s^2)/D) := by
  apply Real.sqrt_pos.mpr
  have hn : 0 ≤ (t^2+s^2)/D := div_nonneg (by positivity) (le_of_lt hD)
  linarith

theorem scale_mono (D eps t s z : ℝ) (hD : 0 < D)
    (hs : 0 ≤ s) (hz : s ≤ z) :
    Real.sqrt (eps+(t^2+s^2)/D) ≤ Real.sqrt (eps+(t^2+z^2)/D) := by
  apply Real.sqrt_le_sqrt
  apply add_le_add (le_refl eps)
  apply div_le_div_of_nonneg_right _ (le_of_lt hD)
  nlinarith

theorem score_antitone_of_nonneg (D eps A b t s z : ℝ)
    (hD : 0 < D) (he : 0 < eps) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hz : s ≤ z) : score D eps A b t z ≤ score D eps A b t s := by
  unfold score
  apply add_le_add (le_refl b)
  exact div_le_div_of_nonneg_left (mul_nonneg hA ht)
    (scale_pos D eps t s hD he) (scale_mono D eps t s z hD hs hz)

theorem score_monotone_of_nonpos (D eps A b t s z : ℝ)
    (hD : 0 < D) (he : 0 < eps) (hA : 0 ≤ A) (ht : t ≤ 0)
    (hs : 0 ≤ s) (hz : s ≤ z) : score D eps A b t s ≤ score D eps A b t z := by
  have hp : 0 ≤ -(A*t) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hA ht)
  have h := div_le_div_of_nonneg_left hp (scale_pos D eps t s hD he)
    (scale_mono D eps t s z hD hs hz)
  simp only [neg_div] at h
  dsimp [score]
  linarith

theorem complete_lower (D eps A b r mu beta t s : ℝ)
    (hD : 0 < D) (he : 0 < eps) (hA : 0 ≤ A)
    (h : admitted r mu beta t s) :
    envelope D eps A b r mu beta t ≤ score D eps A b t s := by
  obtain ⟨_, hlo, hhi⟩ := slice_bounds r mu beta t s h
  by_cases ht : 0 ≤ t
  · simpa [envelope, minimizingNorm, ht] using
      score_antitone_of_nonneg D eps A b t s (upper beta (radius r mu t))
        hD he hA ht h.1 hhi
  · simpa [envelope, minimizingNorm, ht] using
      score_monotone_of_nonpos D eps A b t (lower beta (radius r mu t)) s
        hD he hA (le_of_not_ge ht) (lower_nonneg _ _) hlo

/-- Attainment, not just a lower enclosure, in the exact scalar slice image. -/
theorem threshold_iff (D eps A b r mu beta c : ℝ)
    (hD : 0 < D) (he : 0 < eps) (hA : 0 ≤ A) (hb : 0 ≤ beta) :
    (∀ t s, admitted r mu beta t s → c ≤ score D eps A b t s) ↔
      (∀ t, (t-mu)^2 ≤ r^2 → c ≤ envelope D eps A b r mu beta t) := by
  constructor
  · intro h t ht
    exact h t _ (minimizing_admitted r mu beta t hb ht)
  · intro h t s hs
    exact le_trans (h t (slice_bounds r mu beta t s hs).1)
      (complete_lower D eps A b r mu beta t s hD he hA hs)

theorem strict_threshold_iff (D eps A b r mu beta c : ℝ)
    (hD : 0 < D) (he : 0 < eps) (hA : 0 ≤ A) (hb : 0 ≤ beta) :
    (∀ t s, admitted r mu beta t s → c < score D eps A b t s) ↔
      (∀ t, (t-mu)^2 ≤ r^2 → c < envelope D eps A b r mu beta t) := by
  constructor
  · intro h t ht
    exact h t _ (minimizing_admitted r mu beta t hb ht)
  · intro h t s hs
    exact lt_of_lt_of_le (h t (slice_bounds r mu beta t s hs).1)
      (complete_lower D eps A b r mu beta t s hD he hA hs)

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem orthogonal_sq (e w : E) (t : ℝ) (he : ‖e‖=1)
    (hw : inner ℝ e w=0) : ‖t • e+w‖^2 = t^2+‖w‖^2 := by
  rw [norm_add_sq_real, real_inner_smul_left, hw, norm_smul, Real.norm_eq_abs, he]
  rw [mul_one, sq_abs]
  ring

/-- The complete source-ball projection obeys the scalar slice contract.
No independent denominator variable is substituted. -/
theorem source_admitted (e v w : E) (t mu r : ℝ) (he : ‖e‖=1)
    (hv : inner ℝ e v=0) (hw : inner ℝ e w=0)
    (h : ‖(t-mu) • e+(w-v)‖^2 ≤ r^2) :
    admitted r mu ‖v‖ t ‖w‖ := by
  have hvw : inner ℝ e (w-v)=0 := by rw [inner_sub_right, hw, hv, sub_self]
  rw [orthogonal_sq e (w-v) (t-mu) he hvw] at h
  have h1 : ‖w‖-‖v‖ ≤ ‖w-v‖ := norm_sub_norm_le w v
  have h2 : ‖v‖-‖w‖ ≤ ‖w-v‖ := by
    simpa only [norm_sub_rev v w] using norm_sub_norm_le v w
  have hn := norm_nonneg (w-v)
  have hsq : (‖w‖-‖v‖)^2 ≤ ‖w-v‖^2 := by nlinarith
  exact ⟨norm_nonneg w, by linarith⟩

end Geometry
end
end VerificationKernel.Mechanics.Recovered.NormalizedReadSlice

end

section

/-! Exact lifting of the scalar slice to the whole real source-enclosing ball.
The perpendicular unit witness is explicit; a one-dimensional carrier does
not have it. The ball need not equal the actual preceding source image. -/
namespace VerificationKernel.Mechanics.Recovered.NormalizedReadBall
open NormalizedReadSlice
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def read (D eps A b : ℝ) (e x : E) : ℝ :=
  b + A * inner ℝ e x / Real.sqrt (eps+‖x‖^2/D)

theorem sub_chart (e v w : E) (t mu : ℝ) :
    (t • e+w)-(mu • e+v) = (t-mu) • e+(w-v) := by
  rw [sub_smul]
  abel

theorem chart (e x : E) (he : ‖e‖=1) :
    inner ℝ e (x-(inner ℝ e x) • e)=0 ∧
      (inner ℝ e x) • e+(x-(inner ℝ e x) • e)=x := by
  constructor
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  · abel

theorem read_chart (D eps A b t : ℝ) (e w : E) (he : ‖e‖=1)
    (hw : inner ℝ e w=0) :
    read D eps A b e (t • e+w) = score D eps A b t ‖w‖ := by
  unfold read score
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he, hw,
    orthogonal_sq e w t he hw]
  simp

/-- Every admitted scalar norm is realized in the same ball, with its shared
reference. This proves the missing reverse direction of the projection. -/
theorem lift_slice (e v u : E) (t mu r s : ℝ) (he : ‖e‖=1)
    (hv : inner ℝ e v=0) (hu : ‖u‖=1) (heu : inner ℝ e u=0)
    (h : admitted r mu ‖v‖ t s) :
    ∃ w : E, inner ℝ e w=0 ∧ ‖w‖=s ∧
      ‖(t-mu) • e+(w-v)‖^2 ≤ r^2 := by
  obtain ⟨hs, hd⟩ := h
  by_cases hz : ‖v‖=0
  · have hv0 : v=0 := norm_eq_zero.mp hz
    refine ⟨s • u, ?_, ?_, ?_⟩
    · rw [real_inner_smul_right, heu, mul_zero]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hu, mul_one]
    · have ho : inner ℝ e (s • u-v)=0 := by
        rw [hv0, sub_zero, real_inner_smul_right, heu, mul_zero]
      rw [orthogonal_sq e (s • u-v) (t-mu) he ho, hv0, sub_zero,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hu, mul_one]
      simpa [hz] using hd
  · have hb : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    let k := s/‖v‖
    have hk : 0 ≤ k := div_nonneg hs (le_of_lt hb)
    have hn : ‖k • v‖=s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
      exact div_mul_cancel₀ s hz
    have ho : inner ℝ e (k • v)=0 := by rw [real_inner_smul_right, hv, mul_zero]
    have hdif : ‖k • v-v‖^2=(s-‖v‖)^2 := by
      have hvv : k • v-v=(k-1) • v := by rw [sub_smul, one_smul]
      rw [hvv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [k]
      field_simp
      <;> ring
    refine ⟨k • v, ho, hn, ?_⟩
    have hsub : inner ℝ e (k • v-v)=0 := by rw [inner_sub_right, ho, hv, sub_self]
    rw [orthogonal_sq e (k • v-v) (t-mu) he hsub, hdif]
    exact hd

/-- Exact ball-wide threshold law, including explicit attaining source-ball
vectors. Actual preceding-program reachability is deliberately not inferred. -/
theorem threshold_iff (D eps A b r mu c : ℝ) (e v u : E)
    (hD : 0 < D) (heps : 0 < eps) (hA : 0 ≤ A)
    (he : ‖e‖=1) (hv : inner ℝ e v=0) (hu : ‖u‖=1) (heu : inner ℝ e u=0) :
    (∀ x : E, ‖x-(mu • e+v)‖^2 ≤ r^2 → c ≤ read D eps A b e x) ↔
      (∀ t, (t-mu)^2 ≤ r^2 → c ≤ envelope D eps A b r mu ‖v‖ t) := by
  constructor
  · intro h t ht
    let s := minimizingNorm ‖v‖ (radius r mu t) t
    obtain ⟨w, hw, hn, hball⟩ := lift_slice e v u t mu r s he hv hu heu
      (minimizing_admitted r mu ‖v‖ t (norm_nonneg _) ht)
    have hc := h (t • e+w) (by simpa only [sub_chart] using hball)
    rw [read_chart D eps A b t e w he hw, hn] at hc
    exact hc
  · intro h x hx
    let t := inner ℝ e x
    let w := x-t • e
    obtain ⟨hw, hrep⟩ := chart e x he
    have hball : ‖(t-mu) • e+(w-v)‖^2 ≤ r^2 := by
      rw [← sub_chart, hrep]
      exact hx
    have ha := source_admitted e v w t mu r he hv hw hball
    have hc := le_trans (h t (slice_bounds r mu ‖v‖ t ‖w‖ ha).1)
      (complete_lower D eps A b r mu ‖v‖ t ‖w‖ hD heps hA ha)
    rw [← hrep, read_chart D eps A b t e w he hw]
    exact hc

theorem strict_threshold_iff (D eps A b r mu c : ℝ) (e v u : E)
    (hD : 0 < D) (heps : 0 < eps) (hA : 0 ≤ A)
    (he : ‖e‖=1) (hv : inner ℝ e v=0) (hu : ‖u‖=1) (heu : inner ℝ e u=0) :
    (∀ x : E, ‖x-(mu • e+v)‖^2 ≤ r^2 → c < read D eps A b e x) ↔
      (∀ t, (t-mu)^2 ≤ r^2 → c < envelope D eps A b r mu ‖v‖ t) := by
  constructor
  · intro h t ht
    let s := minimizingNorm ‖v‖ (radius r mu t) t
    obtain ⟨w, hw, hn, hball⟩ := lift_slice e v u t mu r s he hv hu heu
      (minimizing_admitted r mu ‖v‖ t (norm_nonneg _) ht)
    have hc := h (t • e+w) (by simpa only [sub_chart] using hball)
    rw [read_chart D eps A b t e w he hw, hn] at hc
    exact hc
  · intro h x hx
    let t := inner ℝ e x
    let w := x-t • e
    obtain ⟨hw, hrep⟩ := chart e x he
    have hball : ‖(t-mu) • e+(w-v)‖^2 ≤ r^2 := by
      rw [← sub_chart, hrep]
      exact hx
    have ha := source_admitted e v w t mu r he hv hw hball
    have hc := lt_of_lt_of_le (h t (slice_bounds r mu ‖v‖ t ‖w‖ ha).1)
      (complete_lower D eps A b r mu ‖v‖ t ‖w‖ hD heps hA ha)
    rw [← hrep, read_chart D eps A b t e w he hw]
    exact hc

end
end VerificationKernel.Mechanics.Recovered.NormalizedReadBall

end

section

/-! One positive normalization scale shared by the region and every read row.
No assertion that an enclosing region is an actually reachable source image. -/
namespace VerificationKernel.Mechanics.Recovered.NormalizedRegionLift
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scale (D eps : ℝ) (x : E) : ℝ := Real.sqrt (eps + ‖x‖^2 / D)
def Graph (D eps : ℝ) (x : E) (t : ℝ) : Prop :=
  0 < t ∧ D*t^2 = D*eps + ‖x‖^2
def read (D eps : ℝ) (a : E) (c : ℝ) (x : E) : ℝ :=
  c + inner ℝ a x / scale D eps x
def comparison (a b : E) (c d m t : ℝ) (x : E) : ℝ :=
  inner ℝ (a-b) x + (c-d-m)*t

omit [InnerProductSpace ℝ E] in
theorem scale_pos (D eps : ℝ) (x : E) (hD : 0 < D) (heps : 0 < eps) :
    0 < scale D eps x := by
  simpa [scale] using NormalizedReadSlice.scale_pos D eps 0 ‖x‖ hD heps

omit [InnerProductSpace ℝ E] in
theorem graph_scale (D eps : ℝ) (x : E) (hD : 0 < D) (heps : 0 < eps) :
    Graph D eps x (scale D eps x) := by
  refine ⟨scale_pos D eps x hD heps, ?_⟩
  have hn : 0 ≤ eps + ‖x‖^2/D := by positivity
  dsimp [scale]
  rw [Real.sq_sqrt hn]
  field_simp

omit [InnerProductSpace ℝ E] in
theorem graph_iff (D eps : ℝ) (x : E) (t : ℝ) (hD : 0 < D) (heps : 0 < eps) :
    Graph D eps x t ↔ t = scale D eps x := by
  constructor
  · rintro ⟨ht, he⟩
    have hs : t^2 = eps + ‖x‖^2/D := by
      field_simp
      nlinarith
    rw [scale, ← hs, Real.sqrt_sq (le_of_lt ht)]
  · rintro rfl
    exact graph_scale D eps x hD heps

theorem margin_identity (D eps : ℝ) (a b x : E) (c d m t : ℝ)
    (hD : 0 < D) (heps : 0 < eps) (hg : Graph D eps x t) :
    read D eps a c x - read D eps b d x - m = comparison a b c d m t x / t := by
  have ht := (graph_iff D eps x t hD heps).mp hg
  have hn := ne_of_gt hg.1
  dsimp [read, comparison]
  rw [← ht, inner_sub_left]
  field_simp
  ring

theorem strict_margin_iff (D eps : ℝ) (a b x : E) (c d m t : ℝ)
    (hD : 0 < D) (heps : 0 < eps) (hg : Graph D eps x t) :
    m < read D eps a c x - read D eps b d x ↔ 0 < comparison a b c d m t x := by
  rw [← sub_pos, margin_identity D eps a b x c d m t hD heps hg]
  exact div_pos_iff_of_pos_right hg.1

theorem weak_margin_iff (D eps : ℝ) (a b x : E) (c d m t : ℝ)
    (hD : 0 < D) (heps : 0 < eps) (hg : Graph D eps x t) :
    m ≤ read D eps a c x - read D eps b d x ↔ 0 ≤ comparison a b c d m t x := by
  rw [← sub_nonneg, margin_identity D eps a b x c d m t hD heps hg]
  simpa using (le_div_iff₀ hg.1 : 0 ≤ comparison a b c d m t x / t ↔
    0*t ≤ comparison a b c d m t x)

theorem tied_iff (D eps : ℝ) (a b x : E) (c d t : ℝ)
    (hD : 0 < D) (heps : 0 < eps) (hg : Graph D eps x t) :
    read D eps a c x = read D eps b d x ↔ comparison a b c d 0 t x = 0 := by
  have hid := margin_identity D eps a b x c d 0 t hD heps hg
  have hn : t ≠ 0 := ne_of_gt hg.1
  simp only [sub_zero] at hid
  rw [← sub_eq_zero, hid, div_eq_zero_iff]
  simp [hn]

omit [InnerProductSpace ℝ E] in
theorem region_lift (D eps : ℝ) (R : Set E) (P : E → ℝ → Prop)
    (hD : 0 < D) (heps : 0 < eps) :
    (∃ x ∈ R, P x (scale D eps x)) ↔
    ∃ x ∈ R, ∃ t, Graph D eps x t ∧ P x t := by
  constructor
  · rintro ⟨x,hx,hp⟩
    exact ⟨x,hx,scale D eps x,graph_scale D eps x hD heps,hp⟩
  · rintro ⟨x,hx,t,hg,hp⟩
    rw [(graph_iff D eps x t hD heps).mp hg] at hp
    exact ⟨x,hx,hp⟩

theorem read_scaled (D eps : ℝ) (a x : E) (c t : ℝ)
    (hD : 0 < D) (heps : 0 < eps) (hg : Graph D eps x t) :
    read D eps a c x * t = inner ℝ a x + c*t := by
  have ht := (graph_iff D eps x t hD heps).mp hg
  have hn := ne_of_gt hg.1
  dsimp [read]
  rw [← ht]
  field_simp
  ring

/-- Rectangular factors retain range, including singular Gram images. -/
def FactorRegion {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (x0 : E) (L : U →ₗ[ℝ] E) : Set E :=
  {x | ∃ u, ‖u‖ ≤ 1 ∧ x = x0 + L u}

theorem factor_route {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (x0 : E) (L : U →ₗ[ℝ] E) (u : U) (hu : ‖u‖ ≤ 1) :
    x0 + L u ∈ FactorRegion x0 L := ⟨u,hu,rfl⟩

theorem factor_lift {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (D eps : ℝ) (x0 : E) (L : U →ₗ[ℝ] E) (P : E → ℝ → Prop)
    (hD : 0 < D) (heps : 0 < eps) :
    (∃ x ∈ FactorRegion x0 L, P x (scale D eps x)) ↔
    ∃ u, ‖u‖ ≤ 1 ∧ ∃ t, Graph D eps (x0+L u) t ∧ P (x0+L u) t := by
  rw [region_lift D eps (FactorRegion x0 L) P hD heps]
  constructor
  · rintro ⟨x,⟨u,hu,rfl⟩,t,hg,hp⟩
    exact ⟨u,hu,t,hg,hp⟩
  · rintro ⟨u,hu,t,hg,hp⟩
    exact ⟨x0+L u,⟨u,hu,rfl⟩,t,hg,hp⟩

end
end VerificationKernel.Mechanics.Recovered.NormalizedRegionLift

end
