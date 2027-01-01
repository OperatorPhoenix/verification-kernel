import VerificationKernel.Kernel.Decisions.NormalizationCapacity
import VerificationKernel.Kernel.Decisions.NormalizedPolynomial
import VerificationKernel.Kernel.Numerics.ConvexEnclosures

/-!
# Paired Normalization

Joint conditions and oriented radical comparisons for two normalized source reads.
-/

section

/-! Sign-preserving elimination for the complete paired cap law. Reuses the
owned oriented negative-ratio lemma and Mathlib's exact square-root rules. -/
namespace VerificationKernel.Mechanics.Recovered.PairedNormalizationRadicals
open NormalizedQuarticCore
noncomputable section

def T (P L U B : ℝ) : ℝ := B*L^2-4*U*P^2
def Inactive (P L U B : ℝ) : Prop :=
  (P≤0 ∧ L≤0) ∨ (P<0 ∧ 0<L ∧ T P L U B≤0) ∨
    (0<P ∧ L≤0 ∧ 0≤T P L U B)

theorem product_sq_le (a b U B : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hU : 0≤U) (hB : 0≤B) :
    a*Real.sqrt U≤b*Real.sqrt B ↔ a^2*U≤b^2*B := by
  have h := sq_le_sq₀ (mul_nonneg ha (Real.sqrt_nonneg U))
    (mul_nonneg hb (Real.sqrt_nonneg B))
  rw [mul_pow,mul_pow,Real.sq_sqrt hU,Real.sq_sqrt hB] at h
  exact h.symm

theorem radial_domain (rho n r : ℝ) (hp : 0≤rho) (hn : 0≤n) :
    (rho-n)^2≤r^2 ↔ rho^2+n^2-r^2≤0 ∨
      0≤4*n^2*rho^2-(rho^2+n^2-r^2)^2 := by
  let L := rho^2+n^2-r^2
  have hlin : (rho-n)^2≤r^2 ↔ L≤2*n*rho := by
    dsimp [L]; constructor <;> intro h <;> nlinarith only [h]
  rw [hlin]
  change L≤2*n*rho ↔ L≤0 ∨ 0≤4*n^2*rho^2-L^2
  have hprod : 0≤2*n*rho := by positivity
  by_cases hl : L≤0
  · exact iff_of_true (le_trans hl hprod) (Or.inl hl)
  · have hpL : 0≤L := (lt_of_not_ge hl).le
    rw [or_iff_right hl,← sq_le_sq₀ hpL hprod]
    constructor <;> intro h <;> nlinarith only [h]

theorem inactive_iff (P L U B : ℝ) (hU : 0<U) (hB : 0<B) :
    L*Real.sqrt B≤ -2*P*Real.sqrt U ↔ Inactive P L U B := by
  have hu := Real.sqrt_pos.mpr hU
  have hb := Real.sqrt_pos.mpr hB
  rcases lt_trichotomy P 0 with hp | hp | hp
  · by_cases hl : L≤0
    · have h1 : L*Real.sqrt B≤0 := mul_nonpos_of_nonpos_of_nonneg hl hb.le
      have h2 : 0≤ -2*P*Real.sqrt U := mul_nonneg (by linarith) hu.le
      exact iff_of_true (le_trans h1 h2) (Or.inl ⟨hp.le,hl⟩)
    · have hlp := lt_of_not_ge hl
      have hs := product_sq_le L (-2*P) B U hlp.le (by linarith) hB.le hU.le
      have hf : Inactive P L U B ↔ T P L U B≤0 := by
        simp [Inactive,hp,hp.le,hl,hlp,not_lt.mpr hp.le]
      rw [hf,hs]
      unfold T
      constructor <;> intro h <;> nlinarith only [h]
  · subst P
    simp only [Inactive,mul_zero,zero_mul,le_refl,true_and,lt_self_iff_false,
      false_and,or_false]
    constructor
    · intro h
      by_contra hn
      have hx := mul_pos (lt_of_not_ge hn) hb
      linarith only [h,hx]
    · intro h
      exact mul_nonpos_of_nonpos_of_nonneg h hb.le
  · by_cases hl : L≤0
    · have hf : Inactive P L U B ↔ 0≤T P L U B := by
        simp [Inactive,hp,not_le.mpr hp,not_lt.mpr hp.le,hl]
      have heq : L*Real.sqrt B≤ -2*P*Real.sqrt U ↔
          (2*P)*Real.sqrt U≤(-L)*Real.sqrt B := by
        constructor <;> intro h <;> linarith only [h]
      rw [hf,heq,product_sq_le (2*P) (-L) U B (by positivity) (by linarith) hU.le hB.le]
      unfold T
      constructor <;> intro h <;> nlinarith only [h]
    · have hlp := lt_of_not_ge hl
      have h1 : 0<L*Real.sqrt B := mul_pos hlp hb
      have h2 : -2*P*Real.sqrt U<0 := mul_neg_of_neg_of_pos (by linarith) hu
      exact iff_of_false (by linarith only [h1,h2])
        (by simp [Inactive,not_le.mpr hp,not_lt.mpr hp.le,hl])

theorem free_weak (U B t tau : ℝ) (hU : 0<U) (hB : 0<B) (ht : 0<t) :
    tau≤ -Real.sqrt (U*B)/t ↔ tau<0 ∧ 0≤tau^2*t^2-U*B := by
  have hs := Real.sqrt_pos.mpr (mul_pos hU hB)
  have hn : -Real.sqrt (U*B)/t<0 := div_neg_of_neg_of_pos (neg_neg_of_pos hs) ht
  by_cases hp : tau<0
  · rw [and_iff_right hp,negative_ratio _ t tau ht hp (neg_neg_of_pos hs),neg_sq,
      Real.sq_sqrt (mul_pos hU hB).le]
    constructor <;> intro h <;> linarith only [h]
  · exact iff_of_false (by intro h; exact hp (lt_of_le_of_lt h hn)) (by simp [hp])

theorem free_strict (U B t tau : ℝ) (hU : 0<U) (hB : 0<B) (ht : 0<t) :
    tau< -Real.sqrt (U*B)/t ↔ tau<0 ∧ 0<tau^2*t^2-U*B := by
  have hs := Real.sqrt_pos.mpr (mul_pos hU hB)
  have hn : -Real.sqrt (U*B)/t<0 := div_neg_of_neg_of_pos (neg_neg_of_pos hs) ht
  by_cases hp : tau<0
  · rw [and_iff_right hp,negative_ratio_strict _ t tau ht hp (neg_neg_of_pos hs),neg_sq,
      Real.sq_sqrt (mul_pos hU hB).le]
    constructor <;> intro h <;> linarith only [h]
  · exact iff_of_false (by intro h; exact hp (lt_trans h hn)) (by simp [hp])

theorem active_weak (P L W C R t tau : ℝ) (hR : 0<R) (ht : 0<t) :
    tau≤(P*L-Real.sqrt (W*C))/(2*R*t) ↔
      0≤P*L-2*R*tau*t ∧ 0≤(P*L-2*R*tau*t)^2-W*C := by
  rw [le_div_iff₀ (by positivity : 0<2*R*t)]
  have heq : tau*(2*R*t)≤P*L-Real.sqrt (W*C) ↔
      Real.sqrt (W*C)≤P*L-2*R*tau*t := by
    constructor <;> intro h <;> nlinarith only [h]
  rw [heq,Real.sqrt_le_iff]
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith only [h2]⟩

theorem active_strict (P L W C R t tau : ℝ) (hR : 0<R) (ht : 0<t)
    (hW : 0≤W) (hC : 0≤C) :
    tau<(P*L-Real.sqrt (W*C))/(2*R*t) ↔
      0<P*L-2*R*tau*t ∧ 0<(P*L-2*R*tau*t)^2-W*C := by
  rw [lt_div_iff₀ (by positivity : 0<2*R*t)]
  have heq : tau*(2*R*t)<P*L-Real.sqrt (W*C) ↔
      Real.sqrt (W*C)<P*L-2*R*tau*t := by
    constructor <;> intro h <;> nlinarith only [h]
  rw [heq]
  constructor
  · intro h
    have hp := lt_of_le_of_lt (Real.sqrt_nonneg (W*C)) h
    have hs := (Real.sqrt_lt (mul_nonneg hW hC) hp.le).mp h
    exact ⟨hp,by linarith only [hs]⟩
  · rintro ⟨hp,h⟩
    exact (Real.sqrt_lt (mul_nonneg hW hC) hp.le).mpr (by linarith only [h])

end
end VerificationKernel.Mechanics.Recovered.PairedNormalizationRadicals

end

section

namespace VerificationKernel.Mechanics.Recovered.PairedNormalizationScalar
open PairedNormalizationRadicals NormalizationCapRule
noncomputable section
open scoped Classical

def value (U B P L R t : ℝ) : ℝ :=
  if U=0 ∨ B=0 then 0
  else if R=0 ∨ Inactive P L U B then -Real.sqrt (U*B)/t
  else (P*L-Real.sqrt ((R*B-P^2)*(4*R*U-L^2)))/(2*R*t)

def Weak (U B P L R t tau : ℝ) : Prop :=
  if U=0 ∨ B=0 then tau≤0
  else if R=0 ∨ Inactive P L U B then tau<0 ∧ 0≤tau^2*t^2-U*B
  else 0≤P*L-2*R*tau*t ∧
    0≤(P*L-2*R*tau*t)^2-(R*B-P^2)*(4*R*U-L^2)

def Strict (U B P L R t tau : ℝ) : Prop :=
  if U=0 ∨ B=0 then tau<0
  else if R=0 ∨ Inactive P L U B then tau<0 ∧ 0<tau^2*t^2-U*B
  else 0<P*L-2*R*tau*t ∧
    0<(P*L-2*R*tau*t)^2-(R*B-P^2)*(4*R*U-L^2)

theorem weak_iff (U B P L R t tau : ℝ)
    (hU : 0≤U) (hB : 0≤B) (hR : 0≤R) (ht : 0<t) :
    tau≤value U B P L R t ↔ Weak U B P L R t tau := by
  by_cases hz : U=0 ∨ B=0
  · simp only [value,Weak,if_pos hz]
  · have hu : 0<U := lt_of_le_of_ne hU (Ne.symm fun h => hz (Or.inl h))
    have hb : 0<B := lt_of_le_of_ne hB (Ne.symm fun h => hz (Or.inr h))
    by_cases hf : R=0 ∨ Inactive P L U B
    · simp only [value,Weak,if_neg hz,if_pos hf]
      exact free_weak U B t tau hu hb ht
    · simp only [value,Weak,if_neg hz,if_neg hf]
      have hr : 0<R := lt_of_le_of_ne hR (Ne.symm fun h => hf (Or.inl h))
      exact active_weak P L (R*B-P^2) (4*R*U-L^2) R t tau hr ht

theorem strict_iff (U B P L R t tau : ℝ)
    (hU : 0≤U) (hB : 0≤B) (hR : 0≤R) (ht : 0<t)
    (hW : 0≤R*B-P^2)
    (hC : ¬(R=0 ∨ Inactive P L U B) → 0≤4*R*U-L^2) :
    tau<value U B P L R t ↔ Strict U B P L R t tau := by
  by_cases hz : U=0 ∨ B=0
  · simp only [value,Strict,if_pos hz]
  · have hu : 0<U := lt_of_le_of_ne hU (Ne.symm fun h => hz (Or.inl h))
    have hb : 0<B := lt_of_le_of_ne hB (Ne.symm fun h => hz (Or.inr h))
    by_cases hf : R=0 ∨ Inactive P L U B
    · simp only [value,Strict,if_neg hz,if_pos hf]
      exact free_strict U B t tau hu hb ht
    · simp only [value,Strict,if_neg hz,if_neg hf]
      have hr : 0<R := lt_of_le_of_ne hR (Ne.symm fun h => hf (Or.inl h))
      exact active_strict P L (R*B-P^2) (4*R*U-L^2) R t tau hr ht hW (hC hf)

theorem inactive_chart (rho n p m lam : ℝ) (hr : 0<rho) (hn : 0<n) (hm : 0<m) :
    Inactive (n*p) (2*n*lam) (rho^2) (m^2) ↔ lam≤ -rho*p/m := by
  rw [← inactive_iff _ _ _ _ (sq_pos_of_pos hr) (sq_pos_of_pos hm),
    Real.sqrt_sq hr.le,Real.sqrt_sq hm.le,le_div_iff₀ hm]
  have heq1 : (2*n*lam)*m=(2*n)*(lam*m) := by ring
  have heq2 : -2*(n*p)*rho=(2*n)*(-rho*p) := by ring
  rw [heq1,heq2,mul_le_mul_iff_right₀ (by positivity : 0<2*n)]

theorem cap_radical (rho n p beta m lam : ℝ) (hb : 0≤beta)
    (hm : m^2=p^2+beta^2) (hc : 0≤rho^2-lam^2) :
    Real.sqrt ((n^2*m^2-(n*p)^2)*(4*n^2*rho^2-(2*n*lam)^2))=
      2*n^2*beta*Real.sqrt (rho^2-lam^2) := by
  have hpoly : (n^2*m^2-(n*p)^2)*(4*n^2*rho^2-(2*n*lam)^2)=
      (2*n^2*beta)^2*(rho^2-lam^2) := by rw [hm]; ring
  rw [hpoly,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

/-- Exact source-cap bridge, not an independently selected numerator/scale
pair. Zero direction and radius retain their constant branches. -/
theorem cap_chart (rho n p beta m lam t : ℝ) (hr : 0≤rho) (hn : 0<n)
    (hb : 0≤beta) (hm : 0≤m) (ht : 0<t) (hs : m^2=p^2+beta^2)
    (hl : lam≤rho) :
    value (rho^2) (m^2) (n*p) (2*n*lam) (n^2) t=
      lower rho lam p beta m/t := by
  by_cases hz : m=0
  · simp [value,lower,hz]
  · have hmp : 0<m := lt_of_le_of_ne hm (Ne.symm hz)
    by_cases hr0 : rho=0
    · subst rho
      simp [value,lower,hz,hl]
    · have hrp : 0<rho := lt_of_le_of_ne hr (Ne.symm hr0)
      have hbase : ¬(rho^2=0 ∨ m^2=0) := by
        simp only [sq_eq_zero_iff,not_or]; exact ⟨hr0,hz⟩
      have hn0 : n^2≠0 := ne_of_gt (sq_pos_of_pos hn)
      have hi := inactive_chart rho n p m lam hrp hn hmp
      simp only [value,if_neg hbase,hn0,false_or]
      by_cases hfree : lam≤ -rho*p/m
      · rw [if_pos (hi.mpr hfree),lower,if_neg hz,if_pos hfree]
        rw [show rho^2*m^2=(rho*m)^2 by ring,Real.sqrt_sq (mul_nonneg hr hm)]
        ring
      · rw [if_neg (fun h => hfree (hi.mp h)),lower,if_neg hz,if_neg hfree]
        have hleft := active_left rho lam p beta m hr hmp hs (lt_of_not_ge hfree)
        have hc : 0≤rho^2-lam^2 := by
          have hh := mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0≤rho+lam)
          nlinarith only [hh]
        rw [cap_radical rho n p beta m lam hb hs hc]
        field_simp
        <;> ring

theorem zero_reference (rho m L t : ℝ) (hr : 0≤rho) (hm : 0≤m) :
    value (rho^2) (m^2) 0 L 0 t= -rho*m/t := by
  by_cases hz : rho^2=0 ∨ m^2=0
  · rcases hz with hz | hz
    · have hr0 := sq_eq_zero_iff.mp hz
      simp [value,hr0]
    · have hm0 := sq_eq_zero_iff.mp hz
      simp [value,hm0]
  · rw [value,if_neg hz,if_pos (Or.inl rfl)]
    rw [show rho^2*m^2=(rho*m)^2 by ring,Real.sqrt_sq (mul_nonneg hr hm)]
    ring

end
end VerificationKernel.Mechanics.Recovered.PairedNormalizationScalar

end

section

/-! Exact range of a fixed normalized-plus-affine read on one enclosing ball.
The row can be an ideal derivative or an authenticated stored affine row.
Neither source reachability nor native primitive correctness is inferred. -/
namespace VerificationKernel.Mechanics.Recovered.PairedNormalizationBall
open NormalizationRadialGeometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def read (D eps b : ℝ) (a c x : E) : ℝ :=
  b+inner ℝ a x/Real.sqrt (eps+‖x‖^2/D)-inner ℝ c x

def axis (D eps rho : ℝ) (a c : E) : E :=
  (Real.sqrt (eps+rho^2/D))⁻¹ • a-c

def envelope (D eps b n r rho : ℝ) (e a c : E) : ℝ :=
  if n=0 then b-rho*‖axis D eps rho a c‖
  else b+NormalizationCap.minimum e (axis D eps rho a c) rho (height n r rho)

theorem read_at_radius (D eps b rho : ℝ) (a c x : E) (hx : ‖x‖=rho) :
    read D eps b a c x=b+inner ℝ (axis D eps rho a c) x := by
  simp only [read,axis,inner_sub_left,real_inner_smul_left,hx,div_eq_mul_inv]
  ring

/-- The minimum at each admitted radius is realized by a point in the same
ball. The perpendicular-unit premise supplies the actual carrier dimension. -/
theorem radial_attained (D eps b n r rho : ℝ) (e u a c : E)
    (he : ‖e‖=1) (hu : ‖u‖=1) (heu : inner ℝ e u=0)
    (hn : 0≤n) (ha : admitted n r rho) :
    (∀ x : E, ‖x‖=rho → ‖x-n • e‖^2≤r^2 →
      envelope D eps b n r rho e a c≤read D eps b a c x) ∧
    ∃ x : E, ‖x‖=rho ∧ ‖x-n • e‖^2≤r^2 ∧
      read D eps b a c x=envelope D eps b n r rho e a c := by
  by_cases hz : n=0
  · obtain ⟨hl,x,hx,hv⟩ := NormalizationCap.sphere_attained e
      (axis D eps rho a c) rho he ha.1
    constructor
    · intro y hy _
      rw [envelope,if_pos hz,read_at_radius D eps b rho a c y hy]
      have hb := hl y hy
      linarith only [hb]
    · refine ⟨x,hx,?_,?_⟩
      · simpa only [hz,zero_smul,sub_zero,hx] using ha.2
      · rw [envelope,if_pos hz,read_at_radius D eps b rho a c x hx,hv]
        ring
  · have hp : 0<n := lt_of_le_of_ne hn (Ne.symm hz)
    have hm := NormalizationCap.minimum_attained e (axis D eps rho a c) u
      rho (height n r rho) he hu heu ha.1 (height_le n r rho hp ha)
    constructor
    · intro x hx hb
      have hc : NormalizationCapGeometry.Cap e rho (height n r rho) x :=
        ⟨hx,(ball_cap_iff e x n r rho he hp hx).mp hb⟩
      have hl := hm.1 x hc
      rw [envelope,if_neg hz,read_at_radius D eps b rho a c x hx]
      linarith only [hl]
    · obtain ⟨x,hx,hv⟩ := hm.2
      refine ⟨x,hx.1,(ball_cap_iff e x n r rho he hp hx.1).mpr hx.2,?_⟩
      rw [envelope,if_neg hz,read_at_radius D eps b rho a c x hx.1,hv]

/-- Weak threshold: all source-ball points iff all admitted radii. -/
theorem threshold_iff (D eps b n r target : ℝ) (e u a c : E)
    (he : ‖e‖=1) (hu : ‖u‖=1) (heu : inner ℝ e u=0) (hn : 0≤n) :
    (∀ x : E, ‖x-n • e‖^2≤r^2 → target≤read D eps b a c x) ↔
    (∀ rho, admitted n r rho → target≤envelope D eps b n r rho e a c) := by
  constructor
  · intro h rho ha
    obtain ⟨x,_,hb,hv⟩ := (radial_attained D eps b n r rho e u a c he hu heu hn ha).2
    simpa only [hv] using h x hb
  · intro h x hx
    have ha := source_admitted e x n r he hn hx
    exact le_trans (h ‖x‖ ha)
      ((radial_attained D eps b n r ‖x‖ e u a c he hu heu hn ha).1 x rfl hx)

/-- Strict threshold preserves the equality boundaries; attainment is why the
reverse implication does not silently lose a zero-margin point. -/
theorem strict_threshold_iff (D eps b n r target : ℝ) (e u a c : E)
    (he : ‖e‖=1) (hu : ‖u‖=1) (heu : inner ℝ e u=0) (hn : 0≤n) :
    (∀ x : E, ‖x-n • e‖^2≤r^2 → target<read D eps b a c x) ↔
    (∀ rho, admitted n r rho → target<envelope D eps b n r rho e a c) := by
  constructor
  · intro h rho ha
    obtain ⟨x,_,hb,hv⟩ := (radial_attained D eps b n r rho e u a c he hu heu hn ha).2
    simpa only [hv] using h x hb
  · intro h x hx
    have ha := source_admitted e x n r he hn hx
    exact lt_of_lt_of_le (h ‖x‖ ha)
      ((radial_attained D eps b n r ‖x‖ e u a c he hu heu hn ha).1 x rfl hx)

end
end VerificationKernel.Mechanics.Recovered.PairedNormalizationBall

end

section

namespace VerificationKernel.Mechanics.Recovered.PairedNormalizationRemainder
open PairedNormalizationBall
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scale (D eps : ℝ) (x : E) : ℝ := Real.sqrt (eps+‖x‖^2/D)
def pure (D eps : ℝ) (a x : E) : ℝ := inner ℝ a x/scale D eps x
def affineRow (D s0 : ℝ) (a x0 : E) : E :=
  s0⁻¹ • a-(inner ℝ a x0/(D*s0^3)) • x0
def remainder (D eps f0 : ℝ) (a c x0 x : E) : ℝ :=
  pure D eps a x-f0-inner ℝ c (x-x0)

theorem scale_pos (D eps : ℝ) (x : E) (hD : 0<D) (heps : 0<eps) :
    0<scale D eps x := Real.sqrt_pos.mpr (by positivity)

theorem scale_sq (D eps : ℝ) (x : E) (hD : 0<D) (heps : 0<eps) :
    (scale D eps x)^2=eps+‖x‖^2/D := Real.sq_sqrt (by positivity)

/-- Any authenticated stored row and reference value fit the same complete
read. No equality to the ideal derivative is required by this identity. -/
theorem as_read (D eps f0 : ℝ) (a c x0 x : E) :
    remainder D eps f0 a c x0 x=
      read D eps (inner ℝ c x0-f0) a c x := by
  unfold remainder pure scale PairedNormalizationBall.read
  rw [inner_sub_right]
  ring

theorem reference_contact (D eps f0 : ℝ) (a c x0 : E) :
    remainder D eps f0 a c x0 x0=pure D eps a x0-f0 := by
  simp [remainder]

/-- If one chooses an ideal-row account instead, this is the complete point
and row discrepancy. Carry it once, not both here and in a stored-row read. -/
theorem stored_contact (D eps f0 fhat : ℝ) (a c chat x0 x : E) :
    remainder D eps fhat a chat x0 x=
      remainder D eps f0 a c x0 x+(f0-fhat)+inner ℝ (c-chat) (x-x0) := by
  simp only [remainder,inner_sub_left]
  ring

theorem native_contact (D eps fhat fnative affineNative : ℝ) (a chat x0 x : E) :
    fnative-fhat-affineNative = remainder D eps fhat a chat x0 x+
      (fnative-pure D eps a x)-(affineNative-inner ℝ chat (x-x0)) := by
  unfold remainder
  ring

theorem native_lower (D eps fhat fnative affineNative lower normLower affineUpper : ℝ)
    (a chat x0 x : E)
    (hr : lower≤remainder D eps fhat a chat x0 x)
    (hn : normLower≤fnative-pure D eps a x)
    (ha : affineNative-inner ℝ chat (x-x0)≤affineUpper) :
    lower+normLower-affineUpper≤fnative-fhat-affineNative := by
  rw [native_contact D eps fhat fnative affineNative a chat x0 x]
  linarith only [hr,hn,ha]

theorem affine_read (D s0 : ℝ) (a x0 delta : E) (hD : D≠0) (hs : s0≠0) :
    inner ℝ (affineRow D s0 a x0) delta=
      inner ℝ a delta/s0-(inner ℝ a x0/s0)*(inner ℝ x0 delta/(D*s0^2)) := by
  simp only [affineRow,inner_sub_left,real_inner_smul_left]
  field_simp
  <;> ring

/-- Source-bound LL1 relative coordinates; all quantities share this delta. -/
theorem relative_identity (D eps : ℝ) (a x0 delta : E)
    (hD : 0<D) (heps : 0<eps) :
    let s0 := scale D eps x0
    let q := scale D eps (x0+delta)/s0
    let A0 := inner ℝ a x0/s0
    let A1 := inner ℝ a delta/s0
    let u := inner ℝ x0 delta/(D*s0^2)
    remainder D eps (pure D eps a x0) a (affineRow D s0 a x0) x0 (x0+delta)=
      A0*(1/q-1+u)+A1*(1/q-1) := by
  dsimp
  have h0 := ne_of_gt (scale_pos D eps x0 hD heps)
  have h1 := ne_of_gt (scale_pos D eps (x0+delta) hD heps)
  simp only [remainder,add_sub_cancel_left,affine_read D _ a x0 delta (ne_of_gt hD) h0,
    pure,inner_add_right]
  field_simp
  <;> ring

theorem relative_scale (D eps : ℝ) (x0 delta : E) (hD : 0<D) (heps : 0<eps) :
    (scale D eps (x0+delta)/scale D eps x0)^2=
      1+2*(inner ℝ x0 delta/(D*(scale D eps x0)^2))+
        ‖delta‖^2/(D*(scale D eps x0)^2) := by
  have h0 := ne_of_gt (scale_pos D eps x0 hD heps)
  have hs0 := scale_sq D eps x0 hD heps
  have hs1 := scale_sq D eps (x0+delta) hD heps
  have hs0' : D*(scale D eps x0)^2=D*eps+‖x0‖^2 := by
    rw [hs0]
    field_simp
    <;> ring
  rw [div_pow,hs1,norm_add_sq_real]
  field_simp
  nlinarith only [hs0']

/-- Exact LL1 rearrangement. The remaining nonlinear factor is retained;
this is not a quadratic Taylor replacement. -/
theorem ll1_rationalized (A0 A1 u v2 q : ℝ) (hq : 0<q)
    (hs : q^2=1+2*u+v2) :
    A0*(1/q-1+u)+A1*(1/q-1)=
      (A0*(u*(q-1)*(q+2)-v2)-A1*(2*u+v2))/(q*(q+1)) := by
  have hq0 : q≠0 := ne_of_gt hq
  have hq1 : q+1≠0 := by positivity
  field_simp
  linear_combination -(A0+A1)*hs

/-- **The scale split of a normalized read** (P3R-NORM-SCALE-SPLIT): the change of `pure` from `x0` to `x0 + delta` is the read
of the write at the old scale, `A1`, plus both reads times the scale ratio's departure from one, `s0 / s1 - 1`. The `u` terms of
`relative_identity` cancel against `affine_read`'s. -/
theorem scale_split (D eps : ℝ) (a x0 delta : E) (hD : 0 < D) (heps : 0 < eps) :
    pure D eps a (x0 + delta) - pure D eps a x0 =
      inner ℝ a delta / scale D eps x0 +
        (inner ℝ a x0 / scale D eps x0) * (scale D eps x0 / scale D eps (x0 + delta) - 1) +
        (inner ℝ a delta / scale D eps x0) * (scale D eps x0 / scale D eps (x0 + delta) - 1) := by
  have h0 := ne_of_gt (scale_pos D eps x0 hD heps)
  have hr := relative_identity D eps a x0 delta hD heps
  dsimp only at hr
  rw [remainder, add_sub_cancel_left, affine_read D _ a x0 delta (ne_of_gt hD) h0, one_div_div] at hr
  linear_combination hr

/-- **The scale split, rationalized** (P3F-NORM-SCALE-RATIONALIZED): with `q` the scale ratio, `u` and `v2` the relative
coordinates of LL1, the change is `A1 - A0 u` (the affine row's read) plus LL1's rationalized remainder, whose only nonlinear
factor is `1 / (q (q + 1))`. -/
theorem scale_split_rationalized (D eps : ℝ) (a x0 delta : E) (hD : 0 < D) (heps : 0 < eps) :
    let s0 := scale D eps x0
    let q := scale D eps (x0 + delta) / s0
    let A0 := inner ℝ a x0 / s0
    let A1 := inner ℝ a delta / s0
    let u := inner ℝ x0 delta / (D * s0 ^ 2)
    let v2 := ‖delta‖ ^ 2 / (D * s0 ^ 2)
    pure D eps a (x0 + delta) - pure D eps a x0 =
      A1 - A0 * u + (A0 * (u * (q - 1) * (q + 2) - v2) - A1 * (2 * u + v2)) / (q * (q + 1)) := by
  dsimp only
  have h0 := ne_of_gt (scale_pos D eps x0 hD heps)
  have hq : 0 < scale D eps (x0 + delta) / scale D eps x0 :=
    div_pos (scale_pos D eps (x0 + delta) hD heps) (scale_pos D eps x0 hD heps)
  have hl := ll1_rationalized (inner ℝ a x0 / scale D eps x0) (inner ℝ a delta / scale D eps x0)
    (inner ℝ x0 delta / (D * scale D eps x0 ^ 2)) (‖delta‖ ^ 2 / (D * scale D eps x0 ^ 2)) _ hq
    (relative_scale D eps x0 delta hD heps)
  have hr := relative_identity D eps a x0 delta hD heps
  dsimp only at hr
  rw [remainder, add_sub_cancel_left, affine_read D _ a x0 delta (ne_of_gt hD) h0] at hr
  linear_combination hr + hl

/-- A closed instance (class toy): on the line, `D = eps = 1`, the read `a = 1` from `x0 = 1` by `delta = 1`. -/
theorem scale_split_toy :
    pure (E := ℝ) 1 1 1 (1 + 1) - pure (E := ℝ) 1 1 1 1 =
      inner ℝ (1 : ℝ) 1 / scale (E := ℝ) 1 1 1 +
        (inner ℝ (1 : ℝ) 1 / scale (E := ℝ) 1 1 1) * (scale (E := ℝ) 1 1 1 / scale (E := ℝ) 1 1 (1 + 1) - 1) +
        (inner ℝ (1 : ℝ) 1 / scale (E := ℝ) 1 1 1) * (scale (E := ℝ) 1 1 1 / scale (E := ℝ) 1 1 (1 + 1) - 1) :=
  scale_split 1 1 1 1 1 one_pos one_pos

/-! The collided statements (plan3f/statements.json), each the theorem above. -/

/-- P3R-NORM-SCALE-SPLIT -/
example (D eps : ℝ) (a x0 delta : E) (hD : 0 < D) (heps : 0 < eps) : pure D eps a (x0 + delta) - pure D eps a x0 = inner ℝ a delta / scale D eps x0 + (inner ℝ a x0 / scale D eps x0) * (scale D eps x0 / scale D eps (x0 + delta) - 1) + (inner ℝ a delta / scale D eps x0) * (scale D eps x0 / scale D eps (x0 + delta) - 1) :=
  scale_split D eps a x0 delta hD heps

/-- P3F-NORM-SCALE-RATIONALIZED -/
example (D eps : ℝ) (a x0 delta : E) (hD : 0 < D) (heps : 0 < eps) : let s0 := scale D eps x0; let q := scale D eps (x0 + delta) / s0; let A0 := inner ℝ a x0 / s0; let A1 := inner ℝ a delta / s0; let u := inner ℝ x0 delta / (D * s0 ^ 2); let v2 := ‖delta‖ ^ 2 / (D * s0 ^ 2); pure D eps a (x0 + delta) - pure D eps a x0 = A1 - A0 * u + (A0 * (u * (q - 1) * (q + 2) - v2) - A1 * (2 * u + v2)) / (q * (q + 1)) :=
  scale_split_rationalized D eps a x0 delta hD heps

/-- The exact quadratic constituent depends on a scalar norm and the span
of a and the normalized reference. This is not the complete remainder. -/
theorem quadratic_span (A0 alpha beta n D s t w2 : ℝ) (hD : D≠0)
    (hA : A0=n*alpha) :
    A0*(3*(n*s/D)^2/2-(s^2+t^2+w2)/2/D)-
        (alpha*s+beta*t)*(n*s/D)=
      (-3*A0*(1-n^2/D)*s^2-A0*(t^2+w2)-2*beta*n*s*t)/(2*D) := by
  rw [hA]
  field_simp
  <;> ring

end
end VerificationKernel.Mechanics.Recovered.PairedNormalizationRemainder

end

section

namespace VerificationKernel.Mechanics.Recovered.PairedNormalizationGram
open NormalizationCapGeometry NormalizationRadialGeometry PairedNormalizationBall
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem attained_unique (e h : E) (rho lam v w : ℝ)
    (hv : Attained e h rho lam v) (hw : Attained e h rho lam w) : v=w := by
  obtain ⟨x,hx,hvx⟩ := hv.2
  obtain ⟨y,hy,hwy⟩ := hw.2
  have h1 := hv.1 y hy
  have h2 := hw.1 x hx
  rw [hwy] at h1
  rw [hvx] at h2
  exact le_antisymm h1 h2

theorem attained_smul (e h : E) (rho lam v k : ℝ) (hk : 0≤k)
    (hv : Attained e h rho lam v) : Attained e (k • h) rho lam (k*v) := by
  constructor
  · intro x hx
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hv.1 x hx) hk
  · obtain ⟨x,hx,hv⟩ := hv.2
    exact ⟨x,hx,by rw [real_inner_smul_left,hv]⟩

theorem minimum_smul (e u h : E) (rho lam k : ℝ) (he : ‖e‖=1)
    (hu : ‖u‖=1) (heu : inner ℝ e u=0) (hr : 0≤rho) (hl : lam≤rho) (hk : 0≤k) :
    NormalizationCap.minimum e (k • h) rho lam=k*NormalizationCap.minimum e h rho lam := by
  exact attained_unique e (k • h) rho lam _ _
    (NormalizationCap.minimum_attained e _ u rho lam he hu heu hr hl)
    (attained_smul e h rho lam _ k hk
      (NormalizationCap.minimum_attained e h u rho lam he hu heu hr hl))

theorem norm_relation (e h : E) (he : ‖e‖=1) :
    ‖h‖^2=(inner ℝ e h)^2+‖h-(inner ℝ e h) • e‖^2 := by
  obtain ⟨ho,hr⟩ := NormalizedReadBall.chart e h he
  have hh := NormalizedReadSlice.orthogonal_sq e (h-(inner ℝ e h) • e)
    (inner ℝ e h) he ho
  rw [hr] at hh
  exact hh

def radialValue (b n r rho t : ℝ) (e a c : E) : ℝ :=
  let g := a-t • c
  b+PairedNormalizationScalar.value (rho^2) (‖g‖^2) (inner ℝ g (n • e))
    (rho^2+n^2-r^2) (n^2) t

/-- This is the attained cap law expressed without normalized directions in
the coefficients. The same t determines both the row and the normalization. -/
theorem envelope_gram (D eps b n r rho : ℝ) (e u a c : E)
    (hD : 0<D) (heps : 0<eps) (he : ‖e‖=1) (hu : ‖u‖=1)
    (heu : inner ℝ e u=0) (hn : 0≤n) (ha : admitted n r rho) :
    envelope D eps b n r rho e a c=
      radialValue b n r rho (Real.sqrt (eps+rho^2/D)) e a c := by
  let t := Real.sqrt (eps+rho^2/D)
  let g := a-t • c
  have ht : 0<t := Real.sqrt_pos.mpr (by positivity)
  have haxis : axis D eps rho a c=t⁻¹ • g := by
    dsimp [axis,g]
    rw [smul_sub,smul_smul,inv_mul_cancel₀ (ne_of_gt ht),one_smul]
  have hp : inner ℝ g (n • e)=n*inner ℝ e g := by
    rw [real_inner_smul_right,real_inner_comm g e]
  change envelope D eps b n r rho e a c=radialValue b n r rho t e a c
  by_cases hz : n=0
  · simp only [envelope,if_pos hz,haxis,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ht.le)]
    simp only [radialValue,hz,zero_smul,inner_zero_right]
    norm_num only [zero_pow,zero_add]
    rw [PairedNormalizationScalar.zero_reference rho ‖g‖ _ t ha.1 (norm_nonneg _)]
    rw [div_eq_mul_inv]
    ring
  · have hnpos : 0<n := lt_of_le_of_ne hn (Ne.symm hz)
    have hl := height_le n r rho hnpos ha
    have hL : rho^2+n^2-r^2=2*n*height n r rho := by
      unfold height
      field_simp
    simp only [envelope,if_neg hz,haxis]
    rw [minimum_smul e u g rho (height n r rho) (t⁻¹) he hu heu ha.1 hl
      (inv_nonneg.mpr ht.le)]
    unfold radialValue
    change b+t⁻¹*NormalizationCap.minimum e g rho (height n r rho)=
      b+PairedNormalizationScalar.value (rho^2) (‖g‖^2) (inner ℝ g (n • e))
        (rho^2+n^2-r^2) (n^2) t
    rw [hp,hL,PairedNormalizationScalar.cap_chart rho n (inner ℝ e g)
      ‖g-(inner ℝ e g) • e‖ ‖g‖ (height n r rho) t ha.1 hnpos (norm_nonneg _)
      (norm_nonneg _) ht (norm_relation e g he) hl]
    unfold NormalizationCap.minimum
    rw [div_eq_mul_inv,mul_comm (t⁻¹)]

def commonValue (AA AC CC AX CX R r D eps b t : ℝ) : ℝ :=
  let U := D*(t^2-eps)
  let B := AA-2*AC*t+CC*t^2
  let P := AX-CX*t
  b+PairedNormalizationScalar.value U B P (U+R-r^2) R t

def sourceValue (D eps b r : ℝ) (a c x0 : E) (t : ℝ) : ℝ :=
  commonValue (‖a‖^2) (inner ℝ a c) (‖c‖^2)
    (inner ℝ a x0) (inner ℝ c x0) (‖x0‖^2) r D eps b t

theorem norm_affine_sq (a c : E) (t : ℝ) :
    ‖a-t • c‖^2=‖a‖^2-2*inner ℝ a c*t+‖c‖^2*t^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem scalar_radius (D eps rho : ℝ) (hD : 0<D) (heps : 0<eps) :
    D*((Real.sqrt (eps+rho^2/D))^2-eps)=rho^2 := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  <;> ring

/-- Six common-source Gram entries suffice for this scalar range. No claim
of state/continuation sufficiency or low rank of the whole model follows. -/
theorem source_binding (D eps b n r rho : ℝ) (e a c : E)
    (hD : 0<D) (heps : 0<eps) (he : ‖e‖=1) :
    sourceValue D eps b r a c (n • e) (Real.sqrt (eps+rho^2/D))=
      radialValue b n r rho (Real.sqrt (eps+rho^2/D)) e a c := by
  have hx : ‖n • e‖^2=n^2 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,he]; ring
  unfold sourceValue commonValue radialValue
  dsimp only
  rw [scalar_radius D eps rho hD heps,hx,norm_affine_sq,inner_sub_left,real_inner_smul_left]
  congr 2
  ring

end
end VerificationKernel.Mechanics.Recovered.PairedNormalizationGram

end

section

namespace VerificationKernel.Mechanics.Recovered.PairedNormalizationCover
open NormalizationRadialGeometry PairedNormalizationBall PairedNormalizationGram
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def admittedScale (D eps R r t : ℝ) : Prop :=
  let U := D*(t^2-eps)
  let L := U+R-r^2
  0<t ∧ 0≤U ∧ (L≤0 ∨ 0≤4*R*U-L^2)

theorem inverse_scale (D eps t : ℝ) (hD : 0<D) (ht : 0<t)
    (hU : 0≤D*(t^2-eps)) :
    Real.sqrt (eps+(Real.sqrt (D*(t^2-eps)))^2/D)=t := by
  rw [Real.sq_sqrt hU]
  have hh : eps+D*(t^2-eps)/D=t^2 := by field_simp <;> ring
  rw [hh,Real.sqrt_sq ht.le]

theorem scale_admitted (D eps n r rho : ℝ) (hD : 0<D) (heps : 0<eps)
    (hn : 0≤n) (ha : admitted n r rho) :
    admittedScale D eps (n^2) r (Real.sqrt (eps+rho^2/D)) := by
  unfold admittedScale
  rw [scalar_radius D eps rho hD heps]
  exact ⟨Real.sqrt_pos.mpr (by positivity),sq_nonneg _,
    (PairedNormalizationRadicals.radial_domain rho n r ha.1 hn).mp ha.2⟩

theorem radius_admitted (D eps n r t : ℝ) (hn : 0≤n)
    (ha : admittedScale D eps (n^2) r t) :
    admitted n r (Real.sqrt (D*(t^2-eps))) := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  apply (PairedNormalizationRadicals.radial_domain _ n r (Real.sqrt_nonneg _) hn).mpr
  simpa only [Real.sq_sqrt ha.2.1] using ha.2.2

/-- Exact change of the single scalar variable, with both directions and all
boundary points. This prevents a sign cover from omitting feasible radii. -/
theorem all_scales (P : ℝ → Prop) (D eps b n r : ℝ) (e u a c : E)
    (hD : 0<D) (heps : 0<eps) (he : ‖e‖=1) (hu : ‖u‖=1)
    (heu : inner ℝ e u=0) (hn : 0≤n) :
    (∀ rho, admitted n r rho → P (envelope D eps b n r rho e a c)) ↔
    (∀ t, admittedScale D eps (n^2) r t → P (sourceValue D eps b r a c (n • e) t)) := by
  constructor
  · intro h t ht
    let rho := Real.sqrt (D*(t^2-eps))
    have ha := radius_admitted D eps n r t hn ht
    have hs := inverse_scale D eps t hD ht.1 ht.2.1
    have hh := (envelope_gram D eps b n r rho e u a c hD heps he hu heu hn ha).trans
      (source_binding D eps b n r rho e a c hD heps he).symm
    change envelope D eps b n r rho e a c=
      sourceValue D eps b r a c (n • e) (Real.sqrt (eps+rho^2/D)) at hh
    rw [show Real.sqrt (eps+rho^2/D)=t from hs] at hh
    rw [← hh]
    exact h rho ha
  · intro h rho ha
    have hh := (envelope_gram D eps b n r rho e u a c hD heps he hu heu hn ha).trans
      (source_binding D eps b n r rho e a c hD heps he).symm
    rw [hh]
    exact h _ (scale_admitted D eps n r rho hD heps hn ha)

theorem gram_nonneg (a c x0 : E) (t : ℝ) :
    0≤‖x0‖^2*(‖a‖^2-2*inner ℝ a c*t+‖c‖^2*t^2)-
      (inner ℝ a x0-inner ℝ c x0*t)^2 := by
  let g := a-t • c
  have hp : inner ℝ a x0-inner ℝ c x0*t=inner ℝ g x0 := by
    simp only [g,inner_sub_left,real_inner_smul_left]; ring
  rw [← norm_affine_sq a c t,hp]
  have hh := (sq_le_sq₀ (abs_nonneg (inner ℝ g x0))
    (mul_nonneg (norm_nonneg g) (norm_nonneg x0))).mpr (abs_real_inner_le_norm g x0)
  rw [sq_abs,mul_pow] at hh
  nlinarith only [hh]

theorem active_cap_nonneg (U B P L R : ℝ) (hU : 0≤U) (hB : 0≤B)
    (hW : 0≤R*B-P^2) (hd : L≤0 ∨ 0≤4*R*U-L^2)
    (ha : ¬(R=0 ∨ PairedNormalizationRadicals.Inactive P L U B)) :
    0≤4*R*U-L^2 := by
  rcases hd with hl | hc
  · have hp : 0<P := by
      by_contra h
      exact ha (Or.inr (Or.inl ⟨le_of_not_gt h,hl⟩))
    have hT : PairedNormalizationRadicals.T P L U B<0 := by
      by_contra h
      exact ha (Or.inr (Or.inr (Or.inr ⟨hp,hl,le_of_not_gt h⟩)))
    have hm := mul_le_mul_of_nonneg_left (sub_nonneg.mp hW) (by positivity : 0≤4*U)
    by_contra hC
    have hc : 0≤L^2-4*R*U := by linarith
    have hh := mul_nonneg hB hc
    unfold PairedNormalizationRadicals.T at hT
    nlinarith only [hm,hh,hT]
  · exact hc

def weakSource (D eps b r target : ℝ) (a c x0 : E) (t : ℝ) : Prop :=
  let U := D*(t^2-eps)
  let B := ‖a‖^2-2*inner ℝ a c*t+‖c‖^2*t^2
  let P := inner ℝ a x0-inner ℝ c x0*t
  let R := ‖x0‖^2
  PairedNormalizationScalar.Weak U B P (U+R-r^2) R t (target-b)

def strictSource (D eps b r target : ℝ) (a c x0 : E) (t : ℝ) : Prop :=
  let U := D*(t^2-eps)
  let B := ‖a‖^2-2*inner ℝ a c*t+‖c‖^2*t^2
  let P := inner ℝ a x0-inner ℝ c x0*t
  let R := ‖x0‖^2
  PairedNormalizationScalar.Strict U B P (U+R-r^2) R t (target-b)

theorem weak_point (D eps b r target t : ℝ) (a c x0 : E)
    (ha : admittedScale D eps (‖x0‖^2) r t) :
    target≤sourceValue D eps b r a c x0 t ↔ weakSource D eps b r target a c x0 t := by
  have hb : 0≤‖a‖^2-2*inner ℝ a c*t+‖c‖^2*t^2 := by
    rw [← norm_affine_sq]; exact sq_nonneg _
  have h := PairedNormalizationScalar.weak_iff (D*(t^2-eps))
    (‖a‖^2-2*inner ℝ a c*t+‖c‖^2*t^2) (inner ℝ a x0-inner ℝ c x0*t)
    (D*(t^2-eps)+‖x0‖^2-r^2) (‖x0‖^2) t (target-b) ha.2.1 hb (sq_nonneg _) ha.1
  unfold sourceValue commonValue weakSource
  rw [← h]
  constructor <;> intro hh <;> linarith only [hh]

theorem strict_point (D eps b r target t : ℝ) (a c x0 : E)
    (ha : admittedScale D eps (‖x0‖^2) r t) :
    target<sourceValue D eps b r a c x0 t ↔ strictSource D eps b r target a c x0 t := by
  have hb : 0≤‖a‖^2-2*inner ℝ a c*t+‖c‖^2*t^2 := by
    rw [← norm_affine_sq]; exact sq_nonneg _
  have hw := gram_nonneg a c x0 t
  have hc := active_cap_nonneg _ _ _ _ _ ha.2.1 hb hw ha.2.2
  have h := PairedNormalizationScalar.strict_iff (D*(t^2-eps))
    (‖a‖^2-2*inner ℝ a c*t+‖c‖^2*t^2) (inner ℝ a x0-inner ℝ c x0*t)
    (D*(t^2-eps)+‖x0‖^2-r^2) (‖x0‖^2) t (target-b) ha.2.1 hb (sq_nonneg _) ha.1 hw hc
  unfold sourceValue commonValue strictSource
  rw [← h]
  constructor <;> intro hh <;> linarith only [hh]

theorem complete_weak (D eps b n r target : ℝ) (e u a c : E)
    (hD : 0<D) (heps : 0<eps) (he : ‖e‖=1) (hu : ‖u‖=1)
    (heu : inner ℝ e u=0) (hn : 0≤n) :
    (∀ x : E, ‖x-n • e‖^2≤r^2 → target≤PairedNormalizationBall.read D eps b a c x) ↔
    (∀ t, admittedScale D eps (n^2) r t → weakSource D eps b r target a c (n • e) t) := by
  rw [PairedNormalizationBall.threshold_iff D eps b n r target e u a c he hu heu hn,
    all_scales (fun v => target≤v) D eps b n r e u a c hD heps he hu heu hn]
  have hx : ‖n • e‖^2=n^2 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,he]; ring
  constructor <;> intro h t ht
  · exact (weak_point D eps b r target t a c (n • e) (by simpa only [hx] using ht)).mp (h t ht)
  · exact (weak_point D eps b r target t a c (n • e) (by simpa only [hx] using ht)).mpr (h t ht)

theorem complete_strict (D eps b n r target : ℝ) (e u a c : E)
    (hD : 0<D) (heps : 0<eps) (he : ‖e‖=1) (hu : ‖u‖=1)
    (heu : inner ℝ e u=0) (hn : 0≤n) :
    (∀ x : E, ‖x-n • e‖^2≤r^2 → target<PairedNormalizationBall.read D eps b a c x) ↔
    (∀ t, admittedScale D eps (n^2) r t → strictSource D eps b r target a c (n • e) t) := by
  rw [PairedNormalizationBall.strict_threshold_iff D eps b n r target e u a c he hu heu hn,
    all_scales (fun v => target<v) D eps b n r e u a c hD heps he hu heu hn]
  have hx : ‖n • e‖^2=n^2 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,he]; ring
  constructor <;> intro h t ht
  · exact (strict_point D eps b r target t a c (n • e) (by simpa only [hx] using ht)).mp (h t ht)
  · exact (strict_point D eps b r target t a c (n • e) (by simpa only [hx] using ht)).mpr (h t ht)

end
end VerificationKernel.Mechanics.Recovered.PairedNormalizationCover

end

section

namespace VerificationKernel.Mechanics.Recovered.PairedNormalizationSigns
open PolynomialSignCover PairedNormalizationRadicals PairedNormalizationScalar
noncomputable section

theorem nonpos_sign {x y : ℝ} (h : SameSign x y) : (x≤0 ↔ y≤0) := by
  simpa only [not_lt] using not_congr h.2

theorem negative_sign {x y : ℝ} (h : SameSign x y) : (x<0 ↔ y<0) := by
  simpa only [not_le] using not_congr h.1

theorem zero_sign {x y : ℝ} (h : SameSign x y) : (x=0 ↔ y=0) := by
  rw [le_antisymm_iff,le_antisymm_iff,nonpos_sign h,h.1]

theorem inactive_sign (P L U B P' L' U' B' : ℝ)
    (hp : SameSign P P') (hl : SameSign L L')
    (ht : SameSign (T P L U B) (T P' L' U' B')) :
    Inactive P L U B ↔ Inactive P' L' U' B' := by
  simp only [Inactive,nonpos_sign hp,negative_sign hp,hp.2,
    nonpos_sign hl,hl.2,nonpos_sign ht,ht.1]

theorem domain_sign (t U L C t' U' L' C' : ℝ)
    (ht : SameSign t t') (hu : SameSign U U') (hl : SameSign L L')
    (hc : SameSign C C') :
    (0<t ∧ 0≤U ∧ (L≤0 ∨ 0≤C)) ↔ (0<t' ∧ 0≤U' ∧ (L'≤0 ∨ 0≤C')) := by
  simp only [ht.2,hu.1,nonpos_sign hl,hc.1]

theorem weak_sign (U B P L R t U' B' P' L' t' tau : ℝ)
    (hu : SameSign U U') (hb : SameSign B B') (hp : SameSign P P')
    (hl : SameSign L L') (hT : SameSign (T P L U B) (T P' L' U' B'))
    (ha : SameSign (P*L-2*R*tau*t) (P'*L'-2*R*tau*t'))
    (hj : SameSign ((P*L-2*R*tau*t)^2-(R*B-P^2)*(4*R*U-L^2))
      ((P'*L'-2*R*tau*t')^2-(R*B'-P'^2)*(4*R*U'-L'^2)))
    (hv : SameSign (tau^2*t^2-U*B) (tau^2*t'^2-U'*B')) :
    Weak U B P L R t tau ↔ Weak U' B' P' L' R t' tau := by
  have hi : Inactive P L U B=Inactive P' L' U' B' :=
    propext (inactive_sign P L U B P' L' U' B' hp hl hT)
  simp only [Weak,zero_sign hu,zero_sign hb,
    hi,ha.1,hj.1,hv.1]
  split_ifs <;> simp_all [hi]

theorem strict_sign (U B P L R t U' B' P' L' t' tau : ℝ)
    (hu : SameSign U U') (hb : SameSign B B') (hp : SameSign P P')
    (hl : SameSign L L') (hT : SameSign (T P L U B) (T P' L' U' B'))
    (ha : SameSign (P*L-2*R*tau*t) (P'*L'-2*R*tau*t'))
    (hj : SameSign ((P*L-2*R*tau*t)^2-(R*B-P^2)*(4*R*U-L^2))
      ((P'*L'-2*R*tau*t')^2-(R*B'-P'^2)*(4*R*U'-L'^2)))
    (hv : SameSign (tau^2*t^2-U*B) (tau^2*t'^2-U'*B')) :
    Strict U B P L R t tau ↔ Strict U' B' P' L' R t' tau := by
  have hi : Inactive P L U B=Inactive P' L' U' B' :=
    propext (inactive_sign P L U B P' L' U' B' hp hl hT)
  simp only [Strict,zero_sign hu,zero_sign hb,
    hi,ha.2,hj.2,hv.2]
  split_ifs <;> simp_all [hi]

end
end VerificationKernel.Mechanics.Recovered.PairedNormalizationSigns

end
