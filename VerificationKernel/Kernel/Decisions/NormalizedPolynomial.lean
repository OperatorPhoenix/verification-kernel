import VerificationKernel.Kernel.Decisions.NormalizedRead

/-!
# Normalized Polynomial

Derive the sign-preserving polynomial tests for the normalized read across its possible scales.
-/

section

/-! Oriented radical elimination; every sign and positive-scale premise stays
explicit. Polynomial squaring alone does not select the correct sheet. -/
namespace VerificationKernel.Mechanics.Recovered.NormalizedQuarticCore
noncomputable section

def K (F eps z H Q tau : ℝ) : ℝ :=
  F*z^2-tau^2*(F*eps+z^2+H+Q)
def J (F eps z H Q tau : ℝ) : ℝ :=
  (K F eps z H Q tau)^2-4*tau^4*H*Q
def V (F eps z tau : ℝ) : ℝ := tau^2*(F*eps+z^2)-F*z^2

theorem positive_ratio (z d tau : ℝ) (hd : 0<d) (ht : 0<tau) :
    tau ≤ z/d ↔ 0≤z ∧ tau^2*d^2 ≤ z^2 := by
  rw [le_div_iff₀ hd]
  have hp : 0≤tau*d := le_of_lt (mul_pos ht hd)
  constructor
  · intro h
    have hz := le_trans hp h
    have hs := (sq_le_sq₀ hp hz).mpr h
    exact ⟨hz, by nlinarith⟩
  · rintro ⟨hz, h⟩
    apply (sq_le_sq₀ hp hz).mp
    nlinarith

theorem positive_ratio_strict (z d tau : ℝ) (hd : 0<d) (ht : 0<tau) :
    tau < z/d ↔ 0<z ∧ tau^2*d^2 < z^2 := by
  rw [lt_div_iff₀ hd]
  have hp : 0<tau*d := mul_pos ht hd
  constructor
  · intro h
    have hz := lt_trans hp h
    have hs := (sq_lt_sq₀ hp.le hz.le).mpr h
    exact ⟨hz, by nlinarith⟩
  · rintro ⟨hz, h⟩
    apply (sq_lt_sq₀ hp.le hz.le).mp
    nlinarith

theorem negative_ratio (z d tau : ℝ) (hd : 0<d) (ht : tau<0) (hz : z<0) :
    tau ≤ z/d ↔ z^2 ≤ tau^2*d^2 := by
  rw [le_div_iff₀ hd]
  have hp : 0 ≤ -(tau*d) := le_of_lt (neg_pos.mpr (mul_neg_of_neg_of_pos ht hd))
  have hz' : 0 ≤ -z := le_of_lt (neg_pos.mpr hz)
  constructor
  · intro h
    have hs := (sq_le_sq₀ hz' hp).mpr (show -z ≤ -(tau*d) by linarith)
    nlinarith
  · intro h
    have hs := (sq_le_sq₀ hz' hp).mp (show (-z)^2 ≤ (-(tau*d))^2 by nlinarith)
    linarith

theorem negative_ratio_strict (z d tau : ℝ) (hd : 0<d) (ht : tau<0) (hz : z<0) :
    tau < z/d ↔ z^2 < tau^2*d^2 := by
  rw [lt_div_iff₀ hd]
  have hp : 0 ≤ -(tau*d) := le_of_lt (neg_pos.mpr (mul_neg_of_neg_of_pos ht hd))
  have hz' : 0 ≤ -z := le_of_lt (neg_pos.mpr hz)
  constructor
  · intro h
    have hs := (sq_lt_sq₀ hz' hp).mpr (show -z < -(tau*d) by linarith)
    nlinarith
  · intro h
    have hs := (sq_lt_sq₀ hz' hp).mp (show (-z)^2 < (-(tau*d))^2 by nlinarith)
    linarith

theorem radical_weak (k tau H Q : ℝ) (hH : 0≤H) (hQ : 0≤Q) :
    2*tau^2*Real.sqrt (H*Q) ≤ k ↔
      0≤k ∧ 0≤k^2-4*tau^4*H*Q := by
  have hr : 0≤2*tau^2*Real.sqrt (H*Q) := by positivity
  have hs := Real.sq_sqrt (mul_nonneg hH hQ)
  have hh : (2*tau^2*Real.sqrt (H*Q))^2=4*tau^4*H*Q := by
    calc
      _ = 4*tau^4*(Real.sqrt (H*Q))^2 := by ring
      _ = _ := by rw [hs]; ring
  constructor
  · intro h
    have hk := le_trans hr h
    have hx := (sq_le_sq₀ hr hk).mpr h
    rw [hh] at hx
    exact ⟨hk, by linarith⟩
  · rintro ⟨hk, hx⟩
    apply (sq_le_sq₀ hr hk).mp
    rw [hh]
    linarith

theorem radical_strict (k tau H Q : ℝ) (hH : 0≤H) (hQ : 0≤Q) :
    2*tau^2*Real.sqrt (H*Q) < k ↔
      0<k ∧ 0<k^2-4*tau^4*H*Q := by
  have hr : 0≤2*tau^2*Real.sqrt (H*Q) := by positivity
  have hs := Real.sq_sqrt (mul_nonneg hH hQ)
  have hh : (2*tau^2*Real.sqrt (H*Q))^2=4*tau^4*H*Q := by
    calc
      _ = 4*tau^4*(Real.sqrt (H*Q))^2 := by ring
      _ = _ := by rw [hs]; ring
  constructor
  · intro h
    have hk := lt_of_le_of_lt hr h
    have hx := (sq_lt_sq₀ hr hk.le).mpr h
    rw [hh] at hx
    exact ⟨hk, by linarith⟩
  · rintro ⟨hk, hx⟩
    apply (sq_lt_sq₀ hr hk.le).mp
    rw [hh]
    linarith

theorem upper_gap (F eps z H Q tau d : ℝ)
    (h : F*d^2=F*eps+z^2+H+Q+2*Real.sqrt (H*Q)) :
    F*(z^2-tau^2*d^2)=K F eps z H Q tau-2*tau^2*Real.sqrt (H*Q) := by
  calc
    _ = F*z^2-tau^2*(F*d^2) := by ring
    _ = _ := by rw [h]; unfold K; ring

theorem lower_gap (F eps z H Q tau d : ℝ)
    (h : F*d^2=F*eps+z^2+H+Q-2*Real.sqrt (H*Q)) :
    F*(tau^2*d^2-z^2)= -K F eps z H Q tau-2*tau^2*Real.sqrt (H*Q) := by
  calc
    _ = tau^2*(F*d^2)-F*z^2 := by ring
    _ = _ := by rw [h]; unfold K; ring

theorem upper_weak (F eps z H Q tau d : ℝ)
    (hF : 0<F) (hd : 0<d) (ht : 0<tau) (hH : 0≤H) (hQ : 0≤Q)
    (hscale : F*d^2=F*eps+z^2+H+Q+2*Real.sqrt (H*Q)) :
    tau ≤ z/d ↔ 0≤z ∧ 0≤K F eps z H Q tau ∧ 0≤J F eps z H Q tau := by
  rw [positive_ratio z d tau hd ht]
  have hg := upper_gap F eps z H Q tau d hscale
  have heq : tau^2*d^2 ≤ z^2 ↔ 2*tau^2*Real.sqrt (H*Q) ≤ K F eps z H Q tau := by
    constructor
    · intro h
      have hx := mul_nonneg hF.le (sub_nonneg.mpr h)
      rw [hg] at hx
      linarith
    · intro h
      have hx : 0 ≤ F*(z^2-tau^2*d^2) := by rw [hg]; linarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hx hF)
  rw [heq, radical_weak _ tau H Q hH hQ]
  rfl

theorem upper_strict (F eps z H Q tau d : ℝ)
    (hF : 0<F) (hd : 0<d) (ht : 0<tau) (hH : 0≤H) (hQ : 0≤Q)
    (hscale : F*d^2=F*eps+z^2+H+Q+2*Real.sqrt (H*Q)) :
    tau < z/d ↔ 0<z ∧ 0<K F eps z H Q tau ∧ 0<J F eps z H Q tau := by
  rw [positive_ratio_strict z d tau hd ht]
  have hg := upper_gap F eps z H Q tau d hscale
  have heq : tau^2*d^2 < z^2 ↔ 2*tau^2*Real.sqrt (H*Q) < K F eps z H Q tau := by
    constructor
    · intro h
      have hx := mul_pos hF (sub_pos.mpr h)
      rw [hg] at hx
      linarith
    · intro h
      have hx : 0 < F*(z^2-tau^2*d^2) := by rw [hg]; linarith
      exact sub_pos.mp (pos_of_mul_pos_right hx hF.le)
  rw [heq, radical_strict _ tau H Q hH hQ]
  rfl

theorem lower_weak (F eps z H Q tau d : ℝ)
    (hF : 0<F) (hd : 0<d) (ht : tau<0) (hz : z<0) (hH : 0≤H) (hQ : 0≤Q)
    (hscale : F*d^2=F*eps+z^2+H+Q-2*Real.sqrt (H*Q)) :
    tau ≤ z/d ↔ K F eps z H Q tau ≤ 0 ∧ 0≤J F eps z H Q tau := by
  rw [negative_ratio z d tau hd ht hz]
  have hg := lower_gap F eps z H Q tau d hscale
  have heq : z^2 ≤ tau^2*d^2 ↔ 2*tau^2*Real.sqrt (H*Q) ≤ -K F eps z H Q tau := by
    constructor
    · intro h
      have hx := mul_nonneg hF.le (sub_nonneg.mpr h)
      rw [hg] at hx
      linarith
    · intro h
      have hx : 0 ≤ F*(tau^2*d^2-z^2) := by rw [hg]; linarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hx hF)
  rw [heq, radical_weak _ tau H Q hH hQ]
  simp only [neg_nonneg, neg_sq, J]

theorem lower_strict (F eps z H Q tau d : ℝ)
    (hF : 0<F) (hd : 0<d) (ht : tau<0) (hz : z<0) (hH : 0≤H) (hQ : 0≤Q)
    (hscale : F*d^2=F*eps+z^2+H+Q-2*Real.sqrt (H*Q)) :
    tau < z/d ↔ K F eps z H Q tau < 0 ∧ 0<J F eps z H Q tau := by
  rw [negative_ratio_strict z d tau hd ht hz]
  have hg := lower_gap F eps z H Q tau d hscale
  have heq : z^2 < tau^2*d^2 ↔ 2*tau^2*Real.sqrt (H*Q) < -K F eps z H Q tau := by
    constructor
    · intro h
      have hx := mul_pos hF (sub_pos.mpr h)
      rw [hg] at hx
      linarith
    · intro h
      have hx : 0 < F*(tau^2*d^2-z^2) := by rw [hg]; linarith
      exact sub_pos.mp (pos_of_mul_pos_right hx hF.le)
  rw [heq, radical_strict _ tau H Q hH hQ]
  simp only [neg_pos, neg_sq, J]

end
end VerificationKernel.Mechanics.Recovered.NormalizedQuarticCore

end

section

namespace VerificationKernel.Mechanics.Recovered.NormalizedQuarticScale
noncomputable section

def radial (H Q z : ℝ) : ℝ :=
  if 0≤z then Real.sqrt H+Real.sqrt Q else max 0 (Real.sqrt H-Real.sqrt Q)
def scale (F eps z H Q : ℝ) : ℝ :=
  Real.sqrt (eps+(z^2+(radial H Q z)^2)/F)

theorem scale_pos (F eps z H Q : ℝ) (hF : 0<F) (he : 0<eps) :
    0<scale F eps z H Q := by
  apply Real.sqrt_pos.mpr
  have h : 0≤(z^2+(radial H Q z)^2)/F := div_nonneg (by positivity) hF.le
  linarith

theorem scale_sq (F eps z H Q : ℝ) (hF : 0<F) (he : 0<eps) :
    F*(scale F eps z H Q)^2=F*eps+z^2+(radial H Q z)^2 := by
  unfold scale
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  <;> ring

theorem upper (F eps z H Q : ℝ) (hF : 0<F) (he : 0<eps)
    (hH : 0≤H) (hQ : 0≤Q) (hz : 0≤z) :
    F*(scale F eps z H Q)^2=F*eps+z^2+H+Q+2*Real.sqrt (H*Q) := by
  rw [scale_sq F eps z H Q hF he, radial, if_pos hz, Real.sqrt_mul hH]
  have h1 := Real.sq_sqrt hH
  have h2 := Real.sq_sqrt hQ
  nlinarith

theorem lower_zero (F eps z H Q : ℝ) (hF : 0<F) (he : 0<eps)
    (hz : z<0) (hHQ : H≤Q) :
    F*(scale F eps z H Q)^2=F*eps+z^2 := by
  rw [scale_sq F eps z H Q hF he, radial, if_neg (not_le.mpr hz)]
  rw [max_eq_left (sub_nonpos.mpr (Real.sqrt_le_sqrt hHQ))]
  ring

theorem lower_mix (F eps z H Q : ℝ) (hF : 0<F) (he : 0<eps)
    (hH : 0≤H) (hQ : 0≤Q) (hz : z<0) (hQH : Q<H) :
    F*(scale F eps z H Q)^2=F*eps+z^2+H+Q-2*Real.sqrt (H*Q) := by
  rw [scale_sq F eps z H Q hF he, radial, if_neg (not_le.mpr hz)]
  rw [max_eq_right (sub_nonneg.mpr (Real.sqrt_le_sqrt hQH.le)), Real.sqrt_mul hH]
  have h1 := Real.sq_sqrt hH
  have h2 := Real.sq_sqrt hQ
  nlinarith

/-- The shared numerator/radius chart is exactly the owned NS scale after
positive coordinate rescaling. There is no relaxed scale endpoint. -/
theorem chart_scale (D eps A beta q t : ℝ) (hD : 0<D) (hA : 0<A)
    (hb : 0≤beta) (hq : 0≤q) :
    scale (D*A^2) eps (A*t) ((A*beta)^2) ((A*q)^2) =
      Real.sqrt (eps+(t^2+(NormalizedReadSlice.minimizingNorm beta q t)^2)/D) := by
  have ha := ne_of_gt hA
  have hrootb : Real.sqrt ((A*beta)^2)=A*beta := Real.sqrt_sq (mul_nonneg hA.le hb)
  have hrootq : Real.sqrt ((A*q)^2)=A*q := Real.sqrt_sq (mul_nonneg hA.le hq)
  have hs : radial ((A*beta)^2) ((A*q)^2) (A*t)=
      A*NormalizedReadSlice.minimizingNorm beta q t := by
    unfold radial NormalizedReadSlice.minimizingNorm
    rw [hrootb, hrootq]
    by_cases ht : 0≤t
    · rw [if_pos ht, if_pos (mul_nonneg hA.le ht)]
      unfold NormalizedReadSlice.upper
      ring
    · have hzt : A*t<0 := mul_neg_of_pos_of_neg hA (lt_of_not_ge ht)
      rw [if_neg ht, if_neg (not_le.mpr hzt)]
      unfold NormalizedReadSlice.lower
      by_cases hqb : 0≤beta-q
      · rw [max_eq_right hqb, max_eq_right (by nlinarith : 0≤A*beta-A*q)]
        ring
      · rw [max_eq_left (le_of_not_ge hqb), max_eq_left (by nlinarith : A*beta-A*q≤0)]
        ring
  unfold scale
  rw [hs]
  congr 2
  field_simp
  <;> ring

end
end VerificationKernel.Mechanics.Recovered.NormalizedQuarticScale

end

section

namespace VerificationKernel.Mechanics.Recovered.NormalizedQuarticRule
open NormalizedQuarticCore NormalizedQuarticScale
noncomputable section

def Weak (F eps z H Q tau : ℝ) : Prop :=
  if 0<tau then 0≤z ∧ 0≤K F eps z H Q tau ∧ 0≤J F eps z H Q tau
  else if tau=0 then 0≤z
  else if 0≤z then True
  else if H≤Q then 0≤V F eps z tau
  else K F eps z H Q tau≤0 ∧ 0≤J F eps z H Q tau

def Strict (F eps z H Q tau : ℝ) : Prop :=
  if 0<tau then 0<z ∧ 0<K F eps z H Q tau ∧ 0<J F eps z H Q tau
  else if tau=0 then 0<z
  else if 0≤z then True
  else if H≤Q then 0<V F eps z tau
  else K F eps z H Q tau<0 ∧ 0<J F eps z H Q tau

theorem zero_weak (F eps z tau d : ℝ) (hF : 0<F) (hd : 0<d)
    (ht : tau<0) (hz : z<0) (hs : F*d^2=F*eps+z^2) :
    tau≤z/d ↔ 0≤V F eps z tau := by
  rw [negative_ratio z d tau hd ht hz]
  have hg : F*(tau^2*d^2-z^2)=V F eps z tau := by
    calc
      _ = tau^2*(F*d^2)-F*z^2 := by ring
      _ = _ := by rw [hs]; rfl
  constructor
  · intro h
    rw [← hg]
    exact mul_nonneg hF.le (sub_nonneg.mpr h)
  · intro h
    rw [← hg] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hF)

theorem zero_strict (F eps z tau d : ℝ) (hF : 0<F) (hd : 0<d)
    (ht : tau<0) (hz : z<0) (hs : F*d^2=F*eps+z^2) :
    tau<z/d ↔ 0<V F eps z tau := by
  rw [negative_ratio_strict z d tau hd ht hz]
  have hg : F*(tau^2*d^2-z^2)=V F eps z tau := by
    calc
      _ = tau^2*(F*d^2)-F*z^2 := by ring
      _ = _ := by rw [hs]; rfl
  constructor
  · intro h
    rw [← hg]
    exact mul_pos hF (sub_pos.mpr h)
  · intro h
    rw [← hg] at h
    exact sub_pos.mp (pos_of_mul_pos_right h hF.le)

theorem complete_weak (F eps z H Q tau : ℝ)
    (hF : 0<F) (he : 0<eps) (hH : 0≤H) (hQ : 0≤Q) :
    tau≤z/scale F eps z H Q ↔ Weak F eps z H Q tau := by
  have hd := scale_pos F eps z H Q hF he
  by_cases ht : 0<tau
  · rw [Weak, if_pos ht]
    by_cases hz : 0≤z
    · exact upper_weak F eps z H Q tau _ hF hd ht hH hQ
        (upper F eps z H Q hF he hH hQ hz)
    · have hn := div_neg_of_neg_of_pos (lt_of_not_ge hz) hd
      constructor
      · intro h; exfalso; linarith
      · intro h; exact (hz h.1).elim
  · by_cases h0 : tau=0
    · subst tau
      simp only [Weak, lt_self_iff_false, if_false, if_true, le_div_iff₀ hd, zero_mul]
    · have hn : tau<0 := lt_of_le_of_ne (le_of_not_gt ht) h0
      by_cases hz : 0≤z
      · rw [Weak, if_neg ht, if_neg h0, if_pos hz]
        exact iff_true_intro (le_trans hn.le (div_nonneg hz hd.le))
      · have hzn : z<0 := lt_of_not_ge hz
        by_cases hHQ : H≤Q
        · rw [Weak, if_neg ht, if_neg h0, if_neg hz, if_pos hHQ]
          exact zero_weak F eps z tau _ hF hd hn hzn
            (lower_zero F eps z H Q hF he hzn hHQ)
        · rw [Weak, if_neg ht, if_neg h0, if_neg hz, if_neg hHQ]
          exact lower_weak F eps z H Q tau _ hF hd hn hzn hH hQ
            (lower_mix F eps z H Q hF he hH hQ hzn (lt_of_not_ge hHQ))

theorem complete_strict (F eps z H Q tau : ℝ)
    (hF : 0<F) (he : 0<eps) (hH : 0≤H) (hQ : 0≤Q) :
    tau<z/scale F eps z H Q ↔ Strict F eps z H Q tau := by
  have hd := scale_pos F eps z H Q hF he
  by_cases ht : 0<tau
  · rw [Strict, if_pos ht]
    by_cases hz : 0≤z
    · exact upper_strict F eps z H Q tau _ hF hd ht hH hQ
        (upper F eps z H Q hF he hH hQ hz)
    · have hn := div_neg_of_neg_of_pos (lt_of_not_ge hz) hd
      constructor
      · intro h; exfalso; linarith
      · intro h; exact (hz h.1.le).elim
  · by_cases h0 : tau=0
    · subst tau
      simp only [Strict, lt_self_iff_false, if_false, if_true, lt_div_iff₀ hd, zero_mul]
    · have hn : tau<0 := lt_of_le_of_ne (le_of_not_gt ht) h0
      by_cases hz : 0≤z
      · rw [Strict, if_neg ht, if_neg h0, if_pos hz]
        exact iff_true_intro (lt_of_lt_of_le hn (div_nonneg hz hd.le))
      · have hzn : z<0 := lt_of_not_ge hz
        by_cases hHQ : H≤Q
        · rw [Strict, if_neg ht, if_neg h0, if_neg hz, if_pos hHQ]
          exact zero_strict F eps z tau _ hF hd hn hzn
            (lower_zero F eps z H Q hF he hzn hHQ)
        · rw [Strict, if_neg ht, if_neg h0, if_neg hz, if_neg hHQ]
          exact lower_strict F eps z H Q tau _ hF hd hn hzn hH hQ
            (lower_mix F eps z H Q hF he hH hQ hzn (lt_of_not_ge hHQ))

theorem source_weak (D eps A b r mu beta t c : ℝ)
    (hD : 0<D) (he : 0<eps) (hA : 0<A) (hb : 0≤beta) :
    c≤NormalizedReadSlice.envelope D eps A b r mu beta t ↔
      Weak (D*A^2) eps (A*t) ((A*beta)^2)
        ((A*NormalizedReadSlice.radius r mu t)^2) (c-b) := by
  have hF : 0<D*A^2 := mul_pos hD (sq_pos_of_pos hA)
  have h := complete_weak (D*A^2) eps (A*t) ((A*beta)^2)
    ((A*NormalizedReadSlice.radius r mu t)^2) (c-b) hF he (sq_nonneg _) (sq_nonneg _)
  rw [chart_scale D eps A beta (NormalizedReadSlice.radius r mu t) t hD hA hb
    (NormalizedReadSlice.radius_nonneg _ _ _)] at h
  unfold NormalizedReadSlice.envelope NormalizedReadSlice.score
  constructor
  · intro hc; apply h.mp; linarith
  · intro hc; have hx := h.mpr hc; linarith

theorem source_strict (D eps A b r mu beta t c : ℝ)
    (hD : 0<D) (he : 0<eps) (hA : 0<A) (hb : 0≤beta) :
    c<NormalizedReadSlice.envelope D eps A b r mu beta t ↔
      Strict (D*A^2) eps (A*t) ((A*beta)^2)
        ((A*NormalizedReadSlice.radius r mu t)^2) (c-b) := by
  have hF : 0<D*A^2 := mul_pos hD (sq_pos_of_pos hA)
  have h := complete_strict (D*A^2) eps (A*t) ((A*beta)^2)
    ((A*NormalizedReadSlice.radius r mu t)^2) (c-b) hF he (sq_nonneg _) (sq_nonneg _)
  rw [chart_scale D eps A beta (NormalizedReadSlice.radius r mu t) t hD hA hb
    (NormalizedReadSlice.radius_nonneg _ _ _)] at h
  unfold NormalizedReadSlice.envelope NormalizedReadSlice.score
  constructor
  · intro hc; apply h.mp; linarith
  · intro hc; have hx := h.mpr hc; linarith

theorem radius_polynomial (A r mu t : ℝ) (ht : (t-mu)^2≤r^2) :
    (A*NormalizedReadSlice.radius r mu t)^2 = A^2*r^2-(A*t-A*mu)^2 := by
  rw [mul_pow, NormalizedReadSlice.radius_sq r mu t ht]
  ring

theorem K_polynomial (D eps B P R r tau z : ℝ) :
    K (D*B) eps z (B*R-P^2) (B*r^2-(z-P)^2) tau =
      D*B*z^2-tau^2*(D*B*eps+B*(R+r^2)-2*P^2+2*P*z) := by
  unfold K; ring

end
end VerificationKernel.Mechanics.Recovered.NormalizedQuarticRule

end
