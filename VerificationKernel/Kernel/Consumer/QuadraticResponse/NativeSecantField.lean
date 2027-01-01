import VerificationKernel.Kernel.Consumer.QuadraticResponse.ConstraintAndJoinedSector
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.MeanValue

/-! Rational paired fields, complete signed endpoint residuals, and clipped sigmoid finite sectors. -/

section

/-! Rational paired fields and their complete signed endpoint residuals.
The comparison field may be continuous while the native source is not. -/
namespace VerificationKernel.Mechanics.Recovered.NativeSecantField
open Finset

theorem rational_pair_identity (nx ny dx dy x y q : ℝ)
    (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (identity : (x-y)*q=nx*dy-ny*dx) :
    nx/dx-ny/dy=(x-y)*(q/(dx*dy)) := by
  calc
    _ = (nx*dy-ny*dx)/(dx*dy) := by field_simp
    _ = _ := by rw [← identity]; ring

theorem rational_pair_sector (q radius dx dy L : ℝ)
    (hr : 0 < radius) (hx : 0 < dx) (hy : 0 < dy)
    (lower : 0 ≤ q) (upper : q ≤ L*(radius*dx*dy)) :
    0 ≤ q/(radius*dx*dy) ∧ q/(radius*dx*dy) ≤ L := by
  have hd : 0 < radius*dx*dy := mul_pos (mul_pos hr hx) hy
  exact ⟨div_nonneg lower (le_of_lt hd),(div_le_iff₀ hd).mpr upper⟩

/-- Choose a representation offset; no change is made to the actual native map. -/
theorem seam_stitches (left right shift next : ℝ)
    (choice : next=shift+left-right) : left+shift=right+next := by
  rw [choice]
  ring

/-- Central increments and constant tails share a complete finite sector. -/
theorem segment_sector {I : Type*} (s : Finset I) (change length : I → ℝ)
    (L : ℝ) (lower : ∀ i ∈ s, 0 ≤ change i)
    (upper : ∀ i ∈ s, change i ≤ L*length i) :
    0 ≤ (∑ i ∈ s, change i) ∧ (∑ i ∈ s, change i) ≤ L*(∑ i ∈ s, length i) := by
  constructor
  · exact sum_nonneg lower
  · simpa only [mul_sum] using (sum_le_sum upper)

theorem endpoint_interval (ex ey lx ux ly uy : ℝ)
    (hlx : lx ≤ ex) (hux : ex ≤ ux) (hly : ly ≤ ey) (huy : ey ≤ uy) :
    lx-uy ≤ ex-ey ∧ ex-ey ≤ ux-ly := by constructor <;> linarith

/-- The residual is the same field evaluated at the two actual source arguments. -/
theorem native_pair (gx gy sx sy ex ey d L lower upper : ℝ)
    (hL : 0 ≤ L) (source_x : gx=sx+ex) (source_y : gy=sy+ey)
    (sector_lo : min 0 (L*d) ≤ sx-sy) (sector_hi : sx-sy ≤ max 0 (L*d))
    (hlx : lower ≤ ex) (hux : ex ≤ upper)
    (hly : lower ≤ ey) (huy : ey ≤ upper) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ L ∧
      gx-gy=k*d+(ex-ey) ∧ |ex-ey| ≤ upper-lower := by
  obtain ⟨k,r,hk,hkL,hr,he⟩ := JoinedSourceSector.finite_sector d (sx-sy) L 0 hL
    (le_refl 0) (by simpa using sector_lo) (by simpa using sector_hi)
  have hz : r=0 := abs_eq_zero.mp (le_antisymm hr (abs_nonneg r))
  subst r
  refine ⟨k,hk,hkL,?_,?_⟩
  · rw [source_x,source_y]
    linarith
  · exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Preserve each current/reference chart until the complete signed read is made. -/
theorem complete_signed_pair_lower {C : Type*} [Fintype C]
    (price ex ey lx ux ly uy : C → ℝ)
    (hlx : ∀ c, lx c ≤ ex c) (hux : ∀ c, ex c ≤ ux c)
    (hly : ∀ c, ly c ≤ ey c) (huy : ∀ c, ey c ≤ uy c) :
    (∑ c, min (price c*(lx c-uy c)) (price c*(ux c-ly c))) ≤
      ∑ c, price c*(ex c-ey c) := by
  apply sum_le_sum
  intro c _
  have h := endpoint_interval (ex c) (ey c) (lx c) (ux c) (ly c) (uy c)
    (hlx c) (hux c) (hly c) (huy c)
  rcases le_total 0 (price c) with hp | hp
  · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left h.1 hp)
  · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left h.2 hp)

end VerificationKernel.Mechanics.Recovered.NativeSecantField

namespace VerificationKernel.Mechanics.Recovered.NativeSecantField

/-- Only the comparison field is clipped. Its finite slope is globally bounded;
the native source remains unchanged and retains a separate residual field. -/
theorem clipped_sigmoid_sector (a b x y : ℝ) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1/4 ∧
      Real.sigmoid (min b (max a x))-Real.sigmoid (min b (max a y))=k*(x-y) := by
  have hs : LipschitzWith (1/4 : NNReal) Real.sigmoid :=
    lipschitzWith_of_nnnorm_deriv_le differentiable_sigmoid fun z => by
      rw [← NNReal.coe_le_coe]
      change ‖deriv Real.sigmoid z‖ ≤ (1/4 : ℝ)
      rw [Real.deriv_sigmoid, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (le_of_lt (Real.sigmoid_pos z)) (sub_nonneg.mpr (le_of_lt (Real.sigmoid_lt_one z))))]
      nlinarith [sq_nonneg (Real.sigmoid z - 1/2)]
  have hsc := hs.comp ((LipschitzWith.id.const_max a).const_min b)
  obtain ⟨k, r, hk, hkL, hr, he⟩ := JoinedSourceSector.oriented_sector
    (fun z : ℝ => z) (fun z => Real.sigmoid (min b (max a z))) (1/4) 0 (by norm_num) le_rfl
    (fun x y hxy => by
      have hm := Real.sigmoid_strictMono.monotone (min_le_min_left b (max_le_max_left a hxy))
      have hb := hsc.dist_le_mul x y
      simp only [Function.comp_apply, id_eq, Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, mul_one,
        abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hm)] at hb
      constructor <;> linarith) x y
  exact ⟨k, hk, hkL, by simpa [abs_eq_zero.mp (le_antisymm hr (abs_nonneg r))] using he⟩

/-- Source-range enclosures choose a proof slope. No derivative bound on the
discontinuous native implementation is asserted. -/
theorem sigmoid_deriv_range_bound (a b lower upper z : ℝ)
    (hl : lower ≤ Real.sigmoid a) (hu : Real.sigmoid b ≤ upper)
    (hz : z ∈ Set.Icc a b) :
    ‖deriv Real.sigmoid z‖ ≤ min (1/4) (min upper (1-lower)) := by
  have hq0 := le_of_lt (Real.sigmoid_pos z)
  have hq1 := le_of_lt (Real.sigmoid_lt_one z)
  have hql := hl.trans (Real.sigmoid_strictMono.monotone hz.1)
  have hqu := (Real.sigmoid_strictMono.monotone hz.2).trans hu
  rw [Real.deriv_sigmoid, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hq1))]
  refine le_min ?_ (le_min ?_ ?_)
  · nlinarith [sq_nonneg (Real.sigmoid z-1/2)]
  · nlinarith [sq_nonneg (Real.sigmoid z)]
  · nlinarith [sq_nonneg (1-Real.sigmoid z)]

/-- The owned mean-value reader can retain both derivative endpoints. This is
the comparison sigmoid, not a derivative of its discontinuous native store. -/
theorem sigmoid_deriv_band (lower upper z : ℝ)
    (hl : 0 ≤ lower) (hu : upper ≤ 1)
    (hql : lower ≤ Real.sigmoid z) (hqu : Real.sigmoid z ≤ upper) :
    lower*(1-upper) ≤ deriv Real.sigmoid z ∧
      deriv Real.sigmoid z ≤ upper*(1-lower) := by
  rw [Real.deriv_sigmoid]
  constructor
  · exact mul_le_mul hql (by linarith) (by linarith) (le_of_lt (Real.sigmoid_pos z))
  · exact mul_le_mul hqu (by linarith)
      (sub_nonneg.mpr (le_of_lt (Real.sigmoid_lt_one z))) (by linarith)

set_option linter.unusedVariables false in
/-- A uniform two-sided derivative enclosure yields a centered finite read.
Both actual arguments must belong to the same admitted interval. -/
theorem sigmoid_centered_increment (a b lower upper x y : ℝ)
    (hl : 0 ≤ lower) (hu : upper ≤ 1) (hlh : lower ≤ upper)
    (range : ∀ z ∈ Set.Icc a b, lower ≤ Real.sigmoid z ∧ Real.sigmoid z ≤ upper)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |Real.sigmoid x-Real.sigmoid y-
      ((lower*(1-upper)+upper*(1-lower))/2)*(x-y)| ≤
      ((upper*(1-lower)-lower*(1-upper))/2)*|x-y| := by
  let k := (lower*(1-upper)+upper*(1-lower))/2
  let r := (upper*(1-lower)-lower*(1-upper))/2
  have hd (z : ℝ) : HasDerivAt (fun t => Real.sigmoid t-k*t)
      (deriv Real.sigmoid z-k) z := by
    convert! (differentiable_sigmoid z).hasDerivAt.sub
      ((hasDerivAt_id z).const_mul k) using 1; simp
  have bound (z : ℝ) (hz : z ∈ Set.Icc a b) :
      ‖deriv (fun t => Real.sigmoid t-k*t) z‖ ≤ r := by
    rw [(hd z).deriv, Real.norm_eq_abs]
    have h := sigmoid_deriv_band lower upper z hl hu (range z hz).1 (range z hz).2
    exact abs_le.mpr (by dsimp [k, r]; constructor <;> linarith [h.1, h.2])
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hd z).differentiableAt) bound hy hx
  simp only [Real.norm_eq_abs] at h; dsimp [k, r] at h
  convert h using 1; congr 1; ring

/-- Compose the centered comparison read with one native residual field.
Its supplied width is retained; this is not bitwise or zero-width equality. -/
theorem native_centered_increment (gx gy sx sy ex ey d k radius width : ℝ)
    (source_x : gx=sx+ex) (source_y : gy=sy+ey)
    (comparison : |sx-sy-k*d| ≤ radius*|d|)
    (contact : |ex-ey| ≤ width) :
    |gx-gy-k*d| ≤ radius*|d|+width := by
  have h := abs_add_le (sx-sy-k*d) (ex-ey)
  have he : gx-gy-k*d=(sx-sy-k*d)+(ex-ey) := by rw [source_x,source_y]; ring
  rw [he]
  linarith

/-- Retain the actual reference residual instead of assigning it another
independent adverse endpoint. Both residual intervals and the comparison
bound are source premises; their widths are not claimed zero. -/
theorem anchored_native_increment (gx gy sx sy ex ey d k radius lo hi alo ahi : ℝ)
    (source_x : gx=sx+ex) (source_y : gy=sy+ey)
    (comparison : |sx-sy-k*d| ≤ radius)
    (contact : lo≤ex ∧ ex≤hi) (anchor : alo≤ey ∧ ey≤ahi) :
    k*d+lo-ahi-radius≤gx-gy ∧ gx-gy≤k*d+hi-alo+radius := by
  have hc := abs_le.mp comparison
  constructor <;> linarith [contact.1,contact.2,anchor.1,anchor.2,hc.1,hc.2]

/-- The same clipped comparison admits a smaller uniform sector when its
source interval excludes the steep central region. The endpoints are proof
premises, not sampled native observations. -/
theorem clipped_sigmoid_interval_sector (a b lower upper x y : ℝ)
    (hab : a ≤ b) (hl : lower ≤ Real.sigmoid a) (hu : Real.sigmoid b ≤ upper) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ min (1/4) (min upper (1-lower)) ∧
      Real.sigmoid (min b (max a x))-Real.sigmoid (min b (max a y))=k*(x-y) := by
  let L : ℝ := min (1/4) (min upper (1-lower))
  have hL : 0 ≤ L := le_min (by norm_num) (le_min ((le_of_lt (Real.sigmoid_pos b)).trans hu)
    (sub_nonneg.mpr (hl.trans (le_of_lt (Real.sigmoid_lt_one a)))))
  have hc : LipschitzWith 1 (fun z : ℝ => min b (max a z)) := (LipschitzWith.id.const_max a).const_min b
  obtain ⟨k, r, hk, hkL, hr, he⟩ := JoinedSourceSector.oriented_sector
    (fun z : ℝ => z) (fun z => Real.sigmoid (min b (max a z))) L 0 hL le_rfl
    (fun x y hxy => by
      have hm := Real.sigmoid_strictMono.monotone (min_le_min_left b (max_le_max_left a hxy))
      have hb := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => differentiable_sigmoid z)
        (fun z hz => sigmoid_deriv_range_bound a b lower upper z hl hu hz)
        ⟨le_min hab (le_max_left a y), min_le_left b (max a y)⟩
        ⟨le_min hab (le_max_left a x), min_le_left b (max a x)⟩
      have hd := hc.dist_le_mul x y
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hxy)] at hd
      have bound := hb.trans (mul_le_mul_of_nonneg_left hd hL)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm)] at bound
      constructor <;> linarith) x y
  exact ⟨k, hk, hkL, by simpa [abs_eq_zero.mp (le_antisymm hr (abs_nonneg r))] using he⟩

/-- Join central native accuracy and whole-carrier native tails into ONE
residual field. The bounds are premises about the actual source, not new
ideal-function assumptions inferred from endpoint agreement. -/
theorem clipped_native_residual {X : Type*} (argument native : X → ℝ)
    (a b radius : ℝ) (hab : a ≤ b)
    (leftIdeal : Real.sigmoid a ≤ radius) (rightIdeal : 1-Real.sigmoid b ≤ radius)
    (leftNative : ∀ x, argument x < a → 0 ≤ native x ∧ native x ≤ radius)
    (rightNative : ∀ x, b < argument x → 1-radius ≤ native x ∧ native x ≤ 1)
    (central : ∀ x, a ≤ argument x → argument x ≤ b →
      |native x-Real.sigmoid (argument x)| ≤ radius) :
    ∀ x, |native x-Real.sigmoid (min b (max a (argument x)))| ≤ radius := by
  intro x
  by_cases hl : argument x < a
  · rw [max_eq_left (le_of_lt hl), min_eq_right hab]
    have hn := leftNative x hl
    have hp := Real.sigmoid_pos a
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · by_cases hu : b < argument x
    · rw [max_eq_right (le_of_not_gt hl), min_eq_left (le_of_lt hu)]
      have hn := rightNative x hu
      have hp := Real.sigmoid_lt_one b
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [max_eq_right (le_of_not_gt hl), min_eq_right (le_of_not_gt hu)]
      exact central x (le_of_not_gt hl) (le_of_not_gt hu)

/-- A global native finite sector retains the actual endpoint residual
difference. No derivative of the discontinuous native function is used. -/
theorem clipped_native_pair {X : Type*} (argument native : X → ℝ)
    (a b radius : ℝ)
    (bound : ∀ x, |native x-Real.sigmoid (min b (max a (argument x)))| ≤ radius)
    (x y : X) :
    ∃ k r : ℝ, 0 ≤ k ∧ k ≤ 1/4 ∧ |r| ≤ 2*radius ∧
      native x-native y=k*(argument x-argument y)+r := by
  obtain ⟨k,hk,hkL,he⟩ := clipped_sigmoid_sector a b (argument x) (argument y)
  let ex := native x-Real.sigmoid (min b (max a (argument x)))
  let ey := native y-Real.sigmoid (min b (max a (argument y)))
  have hx : |ex| ≤ radius := bound x
  have hy : |ey| ≤ radius := bound y
  refine ⟨k,ex-ey,hk,hkL,?_,?_⟩
  · exact (abs_sub ex ey).trans (by linarith)
  · dsimp [ex,ey]
    linarith

/-- The executable coefficient is obtained by clamping the literal secant.
It needs no access to the ideal comparison value: projection onto [0,L]
cannot increase the residual of the sector witness. Division at zero is 0. -/
theorem clamped_finite_sector (d v L E : ℝ) (hL : 0 ≤ L)
    (sector : ∃ k r : ℝ, 0 ≤ k ∧ k ≤ L ∧ |r| ≤ E ∧ v=k*d+r) :
    let k := min L (max 0 (v/d))
    0 ≤ k ∧ k ≤ L ∧ |v-k*d| ≤ E := by
  dsimp
  obtain ⟨k,r,hk,hkL,hr,he⟩ := sector
  refine ⟨le_min hL (le_max_left _ _),min_le_left _ _,?_⟩
  by_cases hd : d=0
  · have hv : v=r := by simpa [hd] using he
    simpa [hd,hv] using hr
  · have nearest (t : ℝ) : |t-min L (max 0 t)| ≤ |t-k| := by
      by_cases ht : t < 0
      · rw [max_eq_left (le_of_lt ht),min_eq_right hL,sub_zero,
          abs_of_nonpos (le_of_lt ht),abs_of_nonpos (by linarith : t-k ≤ 0)]
        linarith
      · by_cases hu : L < t
        · rw [max_eq_right (le_of_not_gt ht),min_eq_left (le_of_lt hu),
            abs_of_nonneg (by linarith : 0 ≤ t-L),abs_of_nonneg (by linarith : 0 ≤ t-k)]
          linarith
        · rw [max_eq_right (le_of_not_gt ht),min_eq_right (le_of_not_gt hu),sub_self,abs_zero]
          exact abs_nonneg _
    have factor (c : ℝ) : v-c*d=(v/d-c)*d := by rw [sub_mul,div_mul_cancel₀ v hd]
    calc
      _ = |v/d-min L (max 0 (v/d))| * |d| := by rw [factor,abs_mul]
      _ ≤ |v/d-k| * |d| := mul_le_mul_of_nonneg_right (nearest _) (abs_nonneg _)
      _ = |r| := by rw [← abs_mul,← factor]; congr 1; linarith
      _ ≤ E := hr

/-- Orient the owned finite sector into linear source rows before pricing
the complete gain/proposal correction. This retains its native width. -/
theorem native_pair_rows (d v L E : ℝ)
    (sector : ∃ k r : ℝ, 0 ≤ k ∧ k ≤ L ∧ |r| ≤ E ∧ v=k*d+r) :
    min 0 (L*d)-E ≤ v ∧ v ≤ max 0 (L*d)+E := by
  obtain ⟨k, r, hk, hkL, hr, hv⟩ := sector
  have re := abs_le.mp hr
  rcases le_total 0 d with hd | hd
  · have a := mul_nonneg hk hd; have b := mul_le_mul_of_nonneg_right hkL hd
    rw [min_eq_left (a.trans b), max_eq_right (a.trans b)]; constructor <;> linarith
  · have a := mul_nonpos_of_nonneg_of_nonpos hk hd; have b := mul_le_mul_of_nonpos_right hkL hd
    rw [min_eq_right (b.trans a), max_eq_left (b.trans a)]; constructor <;> linarith

end VerificationKernel.Mechanics.Recovered.NativeSecantField

end
