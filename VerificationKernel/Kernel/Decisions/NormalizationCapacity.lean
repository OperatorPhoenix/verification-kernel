import VerificationKernel.Kernel.Decisions.NormalizedObservation
import VerificationKernel.Kernel.Decisions.NormalizedRead
import VerificationKernel.Kernel.Numerics.ConvexEnclosures

/-!
# Normalization Capacity

Geometry and sign covers for a normalized decision over a declared cap.
-/

section

/-! Exact primal/dual linear reads on a sphere intersected with a halfspace.
The perpendicular unit is an explicit carrier premise, not a source image. -/
namespace VerificationKernel.Mechanics.Recovered.NormalizationCapGeometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Cap (e : E) (rho lam : ℝ) (x : E) : Prop :=
  ‖x‖=rho ∧ lam≤ inner ℝ e x

def Attained (e h : E) (rho lam value : ℝ) : Prop :=
  (∀ x, Cap e rho lam x → value≤ inner ℝ h x) ∧
  ∃ x, Cap e rho lam x ∧ inner ℝ h x=value

theorem planar_sq (e v : E) (p beta : ℝ)
    (he : ‖e‖=1) (hv : ‖v‖=1) (hev : inner ℝ e v=0) :
    ‖p • e+beta • v‖^2=p^2+beta^2 := by
  have ho : inner ℝ e (beta • v)=0 := by rw [real_inner_smul_right, hev, mul_zero]
  rw [NormalizedReadSlice.orthogonal_sq e (beta • v) p he ho,
    norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]

theorem dual_lower (e h x : E) (rho lam mu : ℝ)
    (hm : 0≤mu) (hn : ‖x‖≤rho) (hc : lam≤ inner ℝ e x) :
    mu*lam-rho*‖h-mu • e‖ ≤ inner ℝ h x := by
  have hl := (abs_le.mp (abs_real_inner_le_norm (h-mu • e) x)).1
  rw [inner_sub_left, real_inner_smul_left] at hl
  have h1 := mul_le_mul_of_nonneg_left hn (norm_nonneg (h-mu • e))
  have h2 := mul_le_mul_of_nonneg_left hc hm
  nlinarith

theorem point_cap (e : E) (rho lam : ℝ) (he : ‖e‖=1)
    (hr : 0≤rho) (hl : lam≤rho) : Cap e rho lam (rho • e) := by
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he, mul_one]
  · simpa [real_inner_smul_right, real_inner_self_eq_norm_sq, he] using hl

theorem tangent_unique (e x : E) (rho : ℝ) (he : ‖e‖=1)
    (hr : 0≤rho) (hc : Cap e rho rho x) : x=rho • e := by
  have hd : ‖x-rho • e‖^2=rho^2-2*rho*inner ℝ e x+rho^2 := by
    rw [norm_sub_sq_real, hc.1, real_inner_smul_right, real_inner_comm x e,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he, mul_one]
    ring
  have hh := mul_le_mul_of_nonneg_left hc.2 hr
  have hz : ‖x-rho • e‖=0 := by nlinarith [norm_nonneg (x-rho • e)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem tangent_minimum (e h : E) (rho : ℝ) (he : ‖e‖=1)
    (hr : 0≤rho) : Attained e h rho rho (rho*inner ℝ e h) := by
  have ho : inner ℝ h (rho • e)=rho*inner ℝ e h := by
    rw [real_inner_smul_right, real_inner_comm h e]
  constructor
  · intro x hx; rw [tangent_unique e x rho he hr hx, ho]
  · exact ⟨rho • e, point_cap e rho rho he hr le_rfl, ho⟩

theorem zero_minimum (e : E) (rho lam : ℝ) (he : ‖e‖=1)
    (hr : 0≤rho) (hl : lam≤rho) : Attained e 0 rho lam 0 := by
  refine ⟨?_, rho • e, point_cap e rho lam he hr hl, ?_⟩
  · intro x _; simp
  · simp

theorem unrestricted_minimum (e h : E) (rho lam : ℝ) (hr : 0≤rho)
    (hh : h≠0) (hcap : lam≤ -rho*inner ℝ e h/‖h‖) :
    Attained e h rho lam (-rho*‖h‖) := by
  have hn : 0<‖h‖ := norm_pos_iff.mpr hh
  have hn0 : ‖h‖≠0 := ne_of_gt hn
  let x := (-(rho/‖h‖)) • h
  have hx : ‖x‖=rho := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hr hn.le)]
    exact div_mul_cancel₀ rho hn0
  have he : inner ℝ e x= -rho*inner ℝ e h/‖h‖ := by
    dsimp [x]; rw [real_inner_smul_right]; ring
  have hv : inner ℝ h x= -rho*‖h‖ := by
    dsimp [x]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp <;> ring
  constructor
  · intro y hy
    have hd := dual_lower e h y rho lam 0 (by norm_num) hy.1.le hy.2
    simpa using hd
  · exact ⟨x, ⟨hx, by rwa [he]⟩, hv⟩

theorem active_minimum (e v : E) (p beta rho lam s : ℝ)
    (he : ‖e‖=1) (hv : ‖v‖=1) (hev : inner ℝ e v=0)
    (hb : 0≤beta) (hr : 0≤rho) (hs : 0<s)
    (hcircle : rho^2=lam^2+s^2) (hm : 0≤p+beta*lam/s) :
    Attained e (p • e+beta • v) rho lam (p*lam-beta*s) := by
  let h := p • e+beta • v
  let x := lam • e+(-s) • v
  let mu := p+beta*lam/s
  have hs0 : s≠0 := ne_of_gt hs
  have hn : ‖x‖=rho := by
    have hp := planar_sq e v lam (-s) he hv hev
    dsimp [x]
    nlinarith [norm_nonneg (lam • e+(-s) • v)]
  have heq : inner ℝ e x=lam := by
    dsimp [x]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, hev]
    ring
  have hve : inner ℝ v e=0 := by simpa only [real_inner_comm] using hev
  have hvq : inner ℝ h x=p*lam-beta*s := by
    dsimp [h,x]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he, hv, hev, hve]
    ring
  have hray : h-mu • e=(-(beta/s)) • x := by
    have hc1 : p-mu=(-(beta/s))*lam := by dsimp [mu]; ring
    have hc2 : beta=(-(beta/s))*(-s) := by field_simp <;> ring
    calc
      _ = (p-mu) • e+beta • v := by dsimp [h]; module
      _ = _ := by
        dsimp [x]
        rw [smul_add, smul_smul, smul_smul, ← hc1, ← hc2]
  have hnorm : ‖h-mu • e‖=(beta/s)*rho := by
    rw [hray, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hb hs.le), hn]
  have hvalue : mu*lam-rho*‖h-mu • e‖=p*lam-beta*s := by
    rw [hnorm]
    dsimp [mu]
    have heq := congrArg (fun t : ℝ => beta*t) hcircle
    field_simp
    nlinarith
  constructor
  · intro y hy
    have hl := dual_lower e h y rho lam mu hm hy.1.le hy.2
    rwa [hvalue] at hl
  · exact ⟨x, ⟨hn, by rw [heq]⟩, hvq⟩

end
end VerificationKernel.Mechanics.Recovered.NormalizationCapGeometry

end

section

namespace VerificationKernel.Mechanics.Recovered.NormalizationCapRule
noncomputable section

def lower (rho lam p beta m : ℝ) : ℝ :=
  if m=0 then 0 else if lam≤ -rho*p/m then -rho*m
  else p*lam-beta*Real.sqrt (rho^2-lam^2)

theorem projection_le (p beta m : ℝ) (hm : 0≤m) (hsq : m^2=p^2+beta^2) :
    p≤m := by
  by_cases hp : 0≤p
  · exact (sq_le_sq₀ hp hm).mp (by nlinarith [sq_nonneg beta])
  · exact le_trans (le_of_not_ge hp) hm

theorem active_left (rho lam p beta m : ℝ) (hr : 0≤rho) (hm : 0<m)
    (hsq : m^2=p^2+beta^2) (hactive : -rho*p/m<lam) : -rho<lam := by
  have hp := projection_le p beta m hm.le hsq
  have hbase : -rho≤ -rho*p/m := by
    apply (le_div_iff₀ hm).mpr
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hp)]
  exact lt_of_le_of_lt hbase hactive

theorem active_multiplier (rho lam p beta m s : ℝ)
    (hr : 0≤rho) (hb : 0≤beta) (hm : 0<m) (hs : 0<s)
    (hc : rho^2=lam^2+s^2) (hn : m^2=p^2+beta^2)
    (ha : -rho*p/m<lam) : 0≤p+beta*lam/s := by
  have hg : 0<rho*p+lam*m := by
    have h := (div_lt_iff₀ hm).mp ha
    linarith
  have hid : (p*s)^2-(beta*lam)^2=(rho*p)^2-(lam*m)^2 := by
    linear_combination -(p^2)*hc+lam^2*hn
  have hsum : 0≤p*s+beta*lam := by
    by_cases hl : 0≤lam
    · by_cases hp : 0≤p
      · exact add_nonneg (mul_nonneg hp hs.le) (mul_nonneg hb hl)
      · have hp' : p≤0 := le_of_not_ge hp
        have hA : 0≤ -(rho*p) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr hp')
        have hB : 0≤lam*m := mul_nonneg hl hm.le
        have hsq := (sq_lt_sq₀ hA hB).mpr (show -(rho*p)<lam*m by linarith)
        have hC : 0≤ -(p*s) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hp' hs.le)
        have hD : 0≤beta*lam := mul_nonneg hb hl
        have hsq' : (-(p*s))^2<(beta*lam)^2 := by nlinarith only [hsq,hid]
        have hv := (sq_lt_sq₀ hC hD).mp hsq'
        linarith
    · have hl' : lam<0 := lt_of_not_ge hl
      have hp : 0<p := by
        by_contra h
        have h1 : rho*p≤0 := mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt h)
        have h2 : lam*m<0 := mul_neg_of_neg_of_pos hl' hm
        linarith
      have hA : 0≤ -(lam*m) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hl'.le hm.le)
      have hB : 0≤rho*p := mul_nonneg hr hp.le
      have hsq := (sq_lt_sq₀ hA hB).mpr (show -(lam*m)<rho*p by linarith)
      have hC : 0≤ -(beta*lam) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hb hl'.le)
      have hD : 0≤p*s := mul_nonneg hp.le hs.le
      have hsq' : (-(beta*lam))^2<(p*s)^2 := by nlinarith only [hsq,hid]
      have hv := (sq_lt_sq₀ hC hD).mp hsq'
      linarith
  have heq : p+beta*lam/s=(p*s+beta*lam)/s := by
    field_simp
  rw [heq]
  exact div_nonneg hsum hs.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open NormalizationCapGeometry

theorem planar_minimum (e v : E) (p beta rho lam : ℝ)
    (he : ‖e‖=1) (hv : ‖v‖=1) (hev : inner ℝ e v=0)
    (hb : 0≤beta) (hr : 0≤rho) (hl : lam≤rho) :
    Attained e (p • e+beta • v) rho lam
      (lower rho lam p beta ‖p • e+beta • v‖) := by
  let h := p • e+beta • v
  have hn : ‖h‖^2=p^2+beta^2 := planar_sq e v p beta he hv hev
  have hp : inner ℝ e h=p := by
    dsimp [h]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, hev]
    ring
  change Attained e h rho lam (lower rho lam p beta ‖h‖)
  by_cases hz : ‖h‖=0
  · rw [lower, if_pos hz]
    rw [norm_eq_zero.mp hz]
    exact zero_minimum e rho lam he hr hl
  · have hm : 0<‖h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    by_cases hi : lam≤ -rho*p/‖h‖
    · rw [lower, if_neg hz, if_pos hi]
      apply unrestricted_minimum e h rho lam hr (norm_ne_zero_iff.mp hz)
      rwa [hp]
    · rw [lower, if_neg hz, if_neg hi]
      by_cases ht : lam=rho
      · subst lam
        simpa [hp, mul_comm] using tangent_minimum e h rho he hr
      · have hl' : lam<rho := lt_of_le_of_ne hl ht
        have ha : -rho*p/‖h‖<lam := lt_of_not_ge hi
        have hleft := active_left rho lam p beta ‖h‖ hr hm hn ha
        have hpos : 0<rho^2-lam^2 := by nlinarith
        have hs : 0<Real.sqrt (rho^2-lam^2) := Real.sqrt_pos.mpr hpos
        have hcircle : rho^2=lam^2+(Real.sqrt (rho^2-lam^2))^2 := by
          rw [Real.sq_sqrt hpos.le]; ring
        exact active_minimum e v p beta rho lam _ he hv hev hb hr hs hcircle
          (active_multiplier rho lam p beta ‖h‖ _ hr hb hm hs hcircle hn ha)

end
end VerificationKernel.Mechanics.Recovered.NormalizationCapRule

end

section

/-! Uniform analytic discriminator. The shared source cone covers both the
FN ball and a factor ellipse. These statements use exact real arithmetic. -/
namespace VerificationKernel.Mechanics.Recovered.NormalizedSetGeometry
noncomputable section

def energy (p q : ℝ) : ℝ := 1 + (2*p^2+6*q^2)/3
def response (p q : ℝ) : ℝ := 2*(p+3*|q|)/Real.sqrt (energy p q)

theorem first_safe_numerator (p q : ℝ) : 2*(p+q)-2*(-2*q)=2*(p+3*q) := by ring

theorem second_safe_numerator (p q : ℝ) : -2*(-p+q)+2*(-2*q)=2*(p-3*q) := by ring

theorem centered_energy (p q : ℝ) :
    (p+q)^2+(-p+q)^2+(-2*q)^2 = 2*p^2+6*q^2 := by ring

theorem centered_ball (p q : ℝ) :
    (p+q-7)^2+(-p+q+7)^2+(-2*q)^2 = 2*(p-7)^2+6*q^2 := by ring

theorem energy_pos (p q : ℝ) : 0 < energy p q := by
  dsimp [energy]
  positivity

theorem cone_square (p q : ℝ) (hp : (4:ℝ)/3 ≤ p) :
    (7/4:ℝ)^2 * energy p q < (2*(p+3*|q|))^2 := by
  have hp0 : 0 ≤ p := by linarith
  have hp2 : (16:ℝ)/9 ≤ p^2 := by nlinarith
  have hcross : 0 ≤ p*|q| := mul_nonneg hp0 (abs_nonneg q)
  have habs : |q|^2 = q^2 := sq_abs q
  dsimp [energy]
  nlinarith [sq_nonneg q]

theorem cone_response (p q : ℝ) (hp : (4:ℝ)/3 ≤ p) :
    (7:ℝ)/4 < response p q := by
  have he := energy_pos p q
  have hs := Real.sqrt_pos.mpr he
  have heq := Real.sq_sqrt (le_of_lt he)
  have hc := cone_square p q hp
  have hn : 0 < 2*(p+3*|q|) := by have ha := abs_nonneg q; linarith
  dsimp [response]
  apply (lt_div_iff₀ hs).mpr
  nlinarith

/-- A winner can change within the safe set; the statement retains disjunction. -/
theorem cone_safe_rows (p q : ℝ) (hp : (4:ℝ)/3 ≤ p) :
    (7:ℝ)/4 < 2*(p+3*q)/Real.sqrt (energy p q) ∨
    (7:ℝ)/4 < 2*(p-3*q)/Real.sqrt (energy p q) := by
  have h := cone_response p q hp
  by_cases hq : 0 ≤ q
  · left
    simpa [response,abs_of_nonneg hq] using h
  · right
    simpa [response,abs_of_neg (lt_of_not_ge hq),sub_eq_add_neg] using h

theorem ball_enters_cone (p q : ℝ) (hball : 2*(p-7)^2+6*q^2 ≤ 64) :
    (4:ℝ)/3 < p := by
  by_contra h
  have hp := le_of_not_gt h
  nlinarith [sq_nonneg q,sq_nonneg (p-4/3)]

theorem factor_enters_cone (u v : ℝ) (hu : u^2+v^2 ≤ 1) :
    (13:ℝ)/2 ≤ 7+u/2 := by
  have h : -1 ≤ u := by nlinarith [sq_nonneg v, sq_nonneg (u+1)]
  linarith

theorem ball_set_gap (p q : ℝ) (hball : 2*(p-7)^2+6*q^2 ≤ 64) :
    (1:ℝ)/5 < response p q -31/20 := by
  have h := cone_response p q (le_of_lt (ball_enters_cone p q hball))
  linarith

theorem ellipse_set_gap (u v : ℝ) (hu : u^2+v^2 ≤ 1) :
    (1:ℝ)/5 < response (7+u/2) (10*v) -31/20 := by
  have hp := factor_enters_cone u v hu
  have h := cone_response (7+u/2) (10*v) (by linarith)
  linarith

/-- The isotropic enclosure contains a real unsafe residual, not a numeric error. -/
theorem enclosing_ball_has_origin : (0-7:ℝ)^2+(0+7)^2+0^2 ≤ 600 := by norm_num

theorem hull_point_loses : (318:ℝ)/229 < 31/20 ∧
    31/20-(318:ℝ)/229 = 739/4580 := by norm_num

end
end VerificationKernel.Mechanics.Recovered.NormalizedSetGeometry

end

section

namespace VerificationKernel.Mechanics.Recovered.NormalizationCap
open NormalizationCapGeometry NormalizationCapRule
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def minimum (e h : E) (rho lam : ℝ) : ℝ :=
  lower rho lam (inner ℝ e h) ‖h-(inner ℝ e h) • e‖ ‖h‖

/-- The query-dependent transverse direction is constructed from the actual
reader. The fallback unit is used only when that transverse reader is zero. -/
theorem normal_form (e h u : E) (he : ‖e‖=1) (hu : ‖u‖=1)
    (heu : inner ℝ e u=0) :
    ∃ v : E, ‖v‖=1 ∧ inner ℝ e v=0 ∧
      h=(inner ℝ e h) • e+‖h-(inner ℝ e h) • e‖ • v := by
  let p := inner ℝ e h
  let w := h-p • e
  have ho : inner ℝ e w=0 := (NormalizedReadBall.chart e h he).1
  have hr : p • e+w=h := (NormalizedReadBall.chart e h he).2
  change ∃ v : E, ‖v‖=1 ∧ inner ℝ e v=0 ∧ h=p • e+‖w‖ • v
  by_cases hz : ‖w‖=0
  · refine ⟨u,hu,heu,?_⟩
    rw [hz,zero_smul,add_zero]
    simpa only [norm_eq_zero.mp hz,add_zero] using hr.symm
  · have hp : 0<‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    refine ⟨(‖w‖)⁻¹ • w,?_,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hz]
    · rw [real_inner_smul_right,ho,mul_zero]
    · rw [smul_smul,mul_inv_cancel₀ hz,one_smul]
      exact hr.symm

theorem minimum_attained (e h u : E) (rho lam : ℝ)
    (he : ‖e‖=1) (hu : ‖u‖=1) (heu : inner ℝ e u=0)
    (hr : 0≤rho) (hl : lam≤rho) :
    Attained e h rho lam (minimum e h rho lam) := by
  obtain ⟨v,hv,hev,hrep⟩ := normal_form e h u he hu heu
  have hm := planar_minimum e v (inner ℝ e h) ‖h-(inner ℝ e h) • e‖ rho lam
    he hv hev (norm_nonneg _) hr hl
  rw [← hrep] at hm
  exact hm

theorem sphere_attained (e h : E) (rho : ℝ) (he : ‖e‖=1) (hr : 0≤rho) :
    (∀ x, ‖x‖=rho → -rho*‖h‖≤ inner ℝ h x) ∧
      ∃ x, ‖x‖=rho ∧ inner ℝ h x= -rho*‖h‖ := by
  constructor
  · intro x hx
    have hc := dual_lower e h x rho (inner ℝ e x) 0 (by norm_num) hx.le le_rfl
    simpa using hc
  · by_cases hz : h=0
    · refine ⟨rho • e, (point_cap e rho rho he hr le_rfl).1, ?_⟩
      simp [hz]
    · obtain ⟨x,hx,hv⟩ := (unrestricted_minimum e h rho
        (-rho*inner ℝ e h/‖h‖) hr hz le_rfl).2
      exact ⟨x,hx.1,hv⟩

end
end VerificationKernel.Mechanics.Recovered.NormalizationCap

end

section

namespace VerificationKernel.Mechanics.Recovered.NormalizationRadialGeometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def height (n r rho : ℝ) : ℝ := (rho^2+n^2-r^2)/(2*n)
def admitted (n r rho : ℝ) : Prop := 0≤rho ∧ (rho-n)^2≤r^2

theorem distance_sq (e x : E) (n : ℝ) (he : ‖e‖=1) :
    ‖x-n • e‖^2=‖x‖^2-2*n*inner ℝ e x+n^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,he]
  rw [real_inner_comm x e]
  ring

theorem source_admitted (e x : E) (n r : ℝ) (he : ‖e‖=1)
    (hn : 0≤n) (hx : ‖x-n • e‖^2≤r^2) : admitted n r ‖x‖ := by
  refine ⟨norm_nonneg _,?_⟩
  have hp : inner ℝ e x≤‖x‖ := by
    simpa only [he,one_mul] using real_inner_le_norm e x
  have hm := mul_le_mul_of_nonneg_left hp hn
  rw [distance_sq e x n he] at hx
  nlinarith only [hx,hm]

theorem height_le (n r rho : ℝ) (hn : 0<n) (ha : admitted n r rho) :
    height n r rho≤rho := by
  rw [height,div_le_iff₀ (by positivity : 0<2*n)]
  nlinarith only [ha.2]

theorem ball_cap_iff (e x : E) (n r rho : ℝ) (he : ‖e‖=1)
    (hn : 0<n) (hx : ‖x‖=rho) :
    (‖x-n • e‖^2≤r^2) ↔ height n r rho≤ inner ℝ e x := by
  rw [distance_sq e x n he,hx,height,div_le_iff₀ (by positivity : 0<2*n)]
  constructor <;> intro h <;> nlinarith only [h]

theorem interval_iff (n r rho : ℝ) (hr : 0≤r) :
    admitted n r rho ↔ max 0 (n-r)≤rho ∧ rho≤n+r := by
  constructor
  · rintro ⟨hp,hd⟩
    have ha : |rho-n|≤r := (sq_le_sq₀ (abs_nonneg _) hr).mp (by simpa using hd)
    obtain ⟨hl,hu⟩ := abs_le.mp ha
    exact ⟨max_le hp (by linarith),by linarith⟩
  · rintro ⟨hl,hu⟩
    obtain ⟨hp,hlo⟩ := max_le_iff.mp hl
    refine ⟨hp,?_⟩
    have ha : |rho-n|≤r := abs_le.mpr ⟨by linarith,by linarith⟩
    simpa using (sq_le_sq₀ (abs_nonneg _) hr).mpr ha

end
end VerificationKernel.Mechanics.Recovered.NormalizationRadialGeometry

end

section

namespace VerificationKernel.Mechanics.Recovered.NormalizedQuarticCover
open NormalizedQuarticCore NormalizedQuarticRule PolynomialSignCover
noncomputable section

theorem weak_sign (F eps H tau z z' Q Q' : ℝ)
    (hz : SameSign z z') (hq : SameSign (Q-H) (Q'-H))
    (hk : SameSign (K F eps z H Q tau) (K F eps z' H Q' tau))
    (hj : SameSign (J F eps z H Q tau) (J F eps z' H Q' tau))
    (hv : SameSign (V F eps z tau) (V F eps z' tau)) :
    Weak F eps z H Q tau ↔ Weak F eps z' H Q' tau := by
  have hq' : (H≤Q ↔ H≤Q') := by simpa only [sub_nonneg] using hq.1
  have hk' : (K F eps z H Q tau≤0 ↔ K F eps z' H Q' tau≤0) := by
    simpa only [not_lt] using not_congr hk.2
  simp only [Weak, hz.1, hq', hk.1, hk', hj.1, hv.1]

theorem strict_sign (F eps H tau z z' Q Q' : ℝ)
    (hz : SameSign z z') (hq : SameSign (Q-H) (Q'-H))
    (hk : SameSign (K F eps z H Q tau) (K F eps z' H Q' tau))
    (hj : SameSign (J F eps z H Q tau) (J F eps z' H Q' tau))
    (hv : SameSign (V F eps z tau) (V F eps z' tau)) :
    Strict F eps z H Q tau ↔ Strict F eps z' H Q' tau := by
  have hq' : (H≤Q ↔ H≤Q') := by simpa only [sub_nonneg] using hq.1
  have hk' : (K F eps z H Q tau<0 ↔ K F eps z' H Q' tau<0) := by
    simpa only [not_le] using not_congr hk.1
  simp only [Strict, hz.1, hz.2, hq', hk.2, hk', hj.2, hv.2]

end
end VerificationKernel.Mechanics.Recovered.NormalizedQuarticCover

end
