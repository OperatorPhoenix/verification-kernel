import VerificationKernel.Kernel.Consumer.MomentRevision

/-! Source constraint transport and joined native finite sectors from graph rectangles. -/

section

/-! A polynomial outer carrier can certify a discontinuous native source.
Source inclusion and a complete nonnegative certificate remain explicit. -/
namespace VerificationKernel.Mechanics.Recovered.SourceConstraintTransport
open Finset

/-- Exact real response graph, not just its two epigraph inequalities. -/
theorem positive_graph (x y : ℝ) :
    y=max x 0 ↔ 0 ≤ y ∧ x ≤ y ∧ y*(y-x)=0 := by
  constructor
  · intro h
    rw [h]
    refine ⟨le_max_right _ _,le_max_left _ _,?_⟩
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx]; ring
    · rw [max_eq_left hx]; ring
  · rintro ⟨hy,hxy,hprod⟩
    rcases mul_eq_zero.mp hprod with hz | hz
    · rw [hz] at hxy ⊢
      exact (max_eq_right hxy).symm
    · have he : y=x := sub_eq_zero.mp hz
      rw [he] at hy ⊢
      exact (max_eq_left hy).symm

/-- One nonnegative energy equality retains every response on the SAME
prepared vector. No independent assignment or sign-mask enumeration. -/
theorem collective_positive_graph {I : Type*} [Fintype I] (z y : I → ℝ) :
    (∀ i, y i=max (z i) 0) ↔
      (∀ i, 0≤y i ∧ z i≤y i) ∧ (∑ i, y i*(y i-z i))=0 := by
  constructor
  · intro h
    refine ⟨fun i => ⟨((positive_graph _ _).mp (h i)).1,
      ((positive_graph _ _).mp (h i)).2.1⟩,?_⟩
    exact sum_eq_zero fun i _ => ((positive_graph _ _).mp (h i)).2.2
  · rintro ⟨h,hzero⟩ i
    have nonnegative : ∀ j, 0≤y j*(y j-z j) :=
      fun j => mul_nonneg (h j).1 (sub_nonneg.mpr (h j).2)
    have upper := single_le_sum (fun j (_ : j∈univ) => nonnegative j) (mem_univ i)
    rw [hzero] at upper
    exact (positive_graph _ _).mpr ⟨(h i).1,(h i).2,le_antisymm upper (nonnegative i)⟩

/-- A sharp rational relation is polynomial after its denominator is retained. -/
theorem rational_graph (g n d contact : ℝ) (hd : d ≠ 0) :
    g=n/d+contact ↔ d*(g-contact)=n :=
  ⟨fun h => by rw [h]; field_simp; ring,
   fun h => (sub_eq_iff_eq_add).mp ((eq_div_iff hd).mpr (by nlinarith))⟩

/-- A centered stored intercept must not receive the shift a second time. -/
theorem centered_residual (g a x b shift : ℝ) :
    g-a*x-(b+shift)=(g-a*x-b)-shift := by ring

theorem centered_piece_bounds (rho lo hi shift : ℝ)
    (hl : lo ≤ rho) (hu : rho ≤ hi) :
    lo-shift ≤ rho-shift ∧ rho-shift ≤ hi-shift := by constructor <;> linarith

/-- Existing nonnegative-certificate algebra, applied to all joined constraints.
The equality multipliers have no sign restriction. -/
theorem constraint_certificate {I J : Type*} (si : Finset I) (sj : Finset J)
    (g sigma : I → ℝ) (e price : J → ℝ) (target base : ℝ)
    (identity : target=base+(∑ i ∈ si, sigma i*g i)+(∑ j ∈ sj, price j*e j))
    (hb : 0 ≤ base) (hg : ∀ i ∈ si, 0 ≤ g i)
    (hs : ∀ i ∈ si, 0 ≤ sigma i) (he : ∀ j ∈ sj, e j=0) :
    0 ≤ target := by
  have positive : 0 ≤ ∑ i ∈ si, sigma i*g i :=
    sum_nonneg fun i hi => mul_nonneg (hs i hi) (hg i hi)
  have zero : (∑ j ∈ sj, price j*e j)=0 := by
    apply sum_eq_zero
    intro j hj
    rw [he j hj,mul_zero]
  rw [identity,zero]
  linarith

/-- No continuity hypothesis is imposed on the actual source assignment. -/
theorem source_cover {X A C : Type*} (domain : Set X) (source : X → A)
    (carrier : C → Set A) (condition : A → Prop)
    (embedding : ∀ x∈domain, ∃ c, source x∈carrier c)
    (certificate : ∀ c a, a∈carrier c → condition a) :
    ∀ x∈domain, condition (source x) := by
  intro x hx
  obtain ⟨c,hc⟩ := embedding x hx
  exact certificate c (source x) hc

/-- The homogeneous complete predicate retains its positive scale. -/
theorem positive_scale_condition (margin target d numerator : ℝ)
    (hd : 0 < d) (identity : numerator=d*(margin-target))
    (nonnegative : 0 ≤ numerator) : target ≤ margin := by
  rw [identity] at nonnegative
  nlinarith

end VerificationKernel.Mechanics.Recovered.SourceConstraintTransport

end

section

/-! A native finite sector extracted from graph rectangles, and the shared
controller contribution to a complete signed read. No native derivative or
source-attaining rectangle extremum is asserted. -/
namespace VerificationKernel.Mechanics.Recovered.JoinedSourceSector
open Finset

theorem different_cells (x y gx gy a b lo hi L E : ℝ)
    (hL : 0 ≤ L) (hx : a ≤ x) (hy : y ≤ b)
    (hgx : gx ≤ hi) (hgy : lo ≤ gy)
    (certificate : hi-lo-L*(a-b) ≤ E) :
    gx-gy ≤ L*(x-y)+E := by
  have h : 0 ≤ L*((x-y)-(a-b)) := mul_nonneg hL (by linarith)
  nlinarith

theorem downward_cells (gx gy lo hi E : ℝ)
    (hx : lo ≤ gx) (hy : gy ≤ hi) (certificate : hi-lo ≤ E) :
    -E ≤ gx-gy := by linarith

theorem same_cell (x y gx gy lo hi L E : ℝ)
    (hL : 0 ≤ L) (hxy : y ≤ x)
    (hlx : lo ≤ gx) (hux : gx ≤ hi)
    (hly : lo ≤ gy) (huy : gy ≤ hi) (certificate : hi-lo ≤ E) :
    -E ≤ gx-gy ∧ gx-gy ≤ L*(x-y)+E := by
  have h : 0 ≤ L*(x-y) := mul_nonneg hL (sub_nonneg.mpr hxy)
  constructor <;> linarith

theorem positive_sector (d v L E : ℝ) (hd : 0 < d)
    (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hl : -E ≤ v) (hu : v ≤ L*d+E) :
    ∃ k r : ℝ, 0 ≤ k ∧ k ≤ L ∧ |r| ≤ E ∧ v=k*d+r := by
  by_cases hn : v < 0
  · refine ⟨0,v,le_rfl,hL,?_,by ring⟩
    exact abs_le.mpr ⟨hl,by linarith⟩
  · by_cases hh : L*d < v
    · refine ⟨L,v-L*d,hL,le_rfl,?_,by ring⟩
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · refine ⟨v/d, 0, div_nonneg (le_of_not_gt hn) (le_of_lt hd),
        (div_le_iff₀ hd).mpr (le_of_not_gt hh), by simpa using hE, by field_simp; ring⟩

theorem finite_sector (d v L E : ℝ) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hl : min 0 (L*d)-E ≤ v) (hu : v ≤ max 0 (L*d)+E) :
    ∃ k r : ℝ, 0 ≤ k ∧ k ≤ L ∧ |r| ≤ E ∧ v=k*d+r := by
  rcases lt_trichotomy 0 d with hd | hd | hd
  · have hLd : 0 ≤ L*d := mul_nonneg hL (le_of_lt hd)
    rw [min_eq_left hLd] at hl
    rw [max_eq_right hLd] at hu
    exact positive_sector d v L E hd hL hE (by simpa using hl) hu
  · subst d
    simp only [mul_zero,min_self,max_self,zero_sub,zero_add] at hl hu
    exact ⟨0,v,le_rfl,hL,abs_le.mpr ⟨hl,hu⟩,by ring⟩
  · have hLd : L*d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL (le_of_lt hd)
    rw [min_eq_right hLd] at hl
    rw [max_eq_left hLd] at hu
    obtain ⟨k,r,hk,hkL,hr,he⟩ := positive_sector (-d) (-v) L E
      (by linarith) hL hE (by linarith) (by nlinarith)
    refine ⟨k,-r,hk,hkL,by simpa using hr,?_⟩
    nlinarith

/-- A complete ordered native graph inclusion gives a sector in both
directions. No continuity, derivative or ideal-function accuracy is assumed.
The residual width remains the width of the supplied graph certificate. -/
theorem oriented_sector {X : Type*} (argument response : X → ℝ) (L E : ℝ)
    (hL : 0 ≤ L) (hE : 0 ≤ E)
    (ordered : ∀ x y, argument y ≤ argument x →
      -E ≤ response x-response y ∧
      response x-response y ≤ L*(argument x-argument y)+E) (x y : X) :
    ∃ k r : ℝ, 0 ≤ k ∧ k ≤ L ∧ |r| ≤ E ∧
      response x-response y=k*(argument x-argument y)+r := by
  apply finite_sector _ _ L E hL hE
  · rcases le_total (argument y) (argument x) with h | h
    · have hd := mul_nonneg hL (sub_nonneg.mpr h)
      simpa only [min_eq_left hd, zero_sub] using (ordered x y h).1
    · have hd := mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr h)
      rw [min_eq_right hd]
      have hu := (ordered y x h).2
      nlinarith
  · rcases le_total (argument y) (argument x) with h | h
    · have hd := mul_nonneg hL (sub_nonneg.mpr h)
      simpa only [max_eq_right hd] using (ordered x y h).2
    · have hd := mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr h)
      rw [max_eq_left hd]
      have hl := (ordered y x h).1
      linarith

/-- The sector does not permit two different realized gains at the same input. -/
theorem identical_argument (G : ℝ → ℝ) (z z0 : ℝ) (h : z=z0) :
    G z-G z0=0 := by rw [h]; ring

/-- No choice of slope repairs a rectangle's within-argument ambiguity. -/
theorem rectangle_width_floor (L E lo hi z : ℝ)
    (certificate : hi-lo ≤ L*(z-z)+E) : hi-lo ≤ E := by linarith

/-- Across two rational charts, retain their seam and only endpoint contacts. -/
theorem chart_seam_transport (gx gy rx ry rb_left rb_right ex ey : ℝ)
    (hx : gx=rx+ex) (hy : gy=ry+ey) :
    gx-gy=(rx-rb_right)+(rb_right-rb_left)+(rb_left-ry)+(ex-ey) := by
  rw [hx,hy]
  ring

/-- Stitching offsets move a seam into one residual function, not a new source. -/
theorem stitched_field (g r shift contact : ℝ) (h : g=r+contact) :
    g=(r+shift)+(contact-shift) := by rw [h]; ring

/-- One scalar recipient, retaining the controller's gain AND offset path. -/
theorem recipient_transport (p p0 g g0 x x0 b b0 h h0 k wg wb eg eb r : ℝ)
    (gain : g-g0=k*(wg*(h-h0)+eg)+r)
    (offset : b-b0=wb*(h-h0)+eb) :
    (x+g*p+b)-(x0+g0*p0+b0) =
      (x-x0)+g*(p-p0)+(p0*k*wg+wb)*(h-h0)+p0*(k*eg+r)+eb := by
  calc
    _ = (x-x0)+g*(p-p0)+p0*(g-g0)+(b-b0) := by ring
    _ = _ := by rw [gain,offset]; ring

/-- Complete gain/content and offset reads meet BEFORE mean/error support. -/
theorem joined_controller_read {C I : Type*} [Fintype C] [Fintype I]
    (u t : C → ℝ) (wg wb : C → I → ℝ) (dh : I → ℝ) :
    (∑ c, (u c*(∑ i, wg c i*dh i)+t c*(∑ i, wb c i*dh i))) =
      ∑ i, (∑ c, (u c*wg c i+t c*wb c i))*dh i := by
  calc
    _ = ∑ c, ∑ i, (u c*wg c i+t c*wb c i)*dh i := by
      apply sum_congr rfl
      intro c _
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = ∑ i, ∑ c, (u c*wg c i+t c*wb c i)*dh i := sum_comm
    _ = _ := by simp only [sum_mul]

/-- A complete signed spatial read sees the common controller through two
channel moments, joined in the SAME hidden coordinates before any support.
The row, rectifier secant, proposal and actuator secant may depend on the
same source pair. This is an exact contraction, not independent role effects. -/
theorem joint_controller_moments {I S H : Type*}
    [Fintype I] [Fintype S] [Fintype H]
    (a d p : I → S → ℝ) (k : I → ℝ)
    (wg wb : I → H → ℝ) (dh : H → ℝ) :
    (∑ i, ∑ s, a i s * d i s *
      (p i s * k i * (∑ h, wg i h * dh h) + ∑ h, wb i h * dh h)) =
    ∑ h, (∑ i, ((∑ s, a i s * d i s * p i s) * k i * wg i h +
      (∑ s, a i s * d i s) * wb i h)) * dh h := by
  calc
    _ = ∑ i, ((∑ s, a i s * d i s * p i s) * k i * (∑ h, wg i h * dh h) +
        (∑ s, a i s * d i s) * (∑ h, wb i h * dh h)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := joined_controller_read
      (fun i => (∑ s, a i s * d i s * p i s) * k i)
      (fun i => ∑ s, a i s * d i s) wg wb dh

end VerificationKernel.Mechanics.Recovered.JoinedSourceSector

end
