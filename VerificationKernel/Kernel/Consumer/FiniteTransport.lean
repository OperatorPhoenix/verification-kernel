import VerificationKernel.Kernel.Consumer.MomentRevision
import VerificationKernel.Kernel.Consumer.QuadraticResponse
import VerificationKernel.Kernel.Consumer.SignedRead
import VerificationKernel.Kernel.Decisions.Coupling
import VerificationKernel.Kernel.Numerics.NativeAlgebra
import VerificationKernel.Kernel.Numerics.PolynomialKnot

/-!
# Finite Transport

Transport the whole source change along a joint chord and retain the ordered prefix rounding contacts.
-/

section

/-! Application of owned finite expansion/grouping to complete source-operation
records. The source definitions of the records remain hypotheses. No finite
value domain, independent attainability, or zero support gap is assumed. -/
namespace VerificationKernel.Mechanics.Recovered.SourceOperationRead
open Finset
open DecidingComposition.SourceCeiling
noncomputable section

theorem complete_source_read {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (state native nonlinear : ℕ → E)
    (operator : ℕ → E →ₗ[ℝ] E) (read : ℕ → E →ₗ[ℝ] ℝ)
    (source : ∀ i<n, state (i+1)=operator i (state i)+native i+nonlinear i)
    (pullback : ∀ i<n, read i=(read (i+1)).comp (operator i)) :
    read n (state n)=read 0 (state 0)+
      (∑ i∈range n,read (i+1) (native i))+
      ∑ i∈range n,read (i+1) (nonlinear i) :=
  JoinedFixedRead.complete_expansion n state native nonlinear operator read source pullback

/-- Different routes can name one source quantity. Their sum is formed first. -/
theorem source_partition {K G X : Type*} [Fintype K] [Fintype G] [DecidableEq G]
    (origin : K → G) (coefficient : K → ℝ) (record : G → X → ℝ) (actual : X) :
    (∑ g,groupedField origin (fun k x => coefficient k*record (origin k) x) g actual)=
      ∑ k,coefficient k*record (origin k) actual :=
  groupedField_total origin (fun k x => coefficient k*record (origin k) x) actual

/-- Bounds apply at the SAME actual source; joint attainability is unnecessary. -/
theorem grouped_source_lower {K G X : Type*} [Fintype K] [Fintype G] [DecidableEq G]
    (origin : K → G) (coefficient : K → ℝ) (record : G → X → ℝ)
    (actual : X) (reference value : ℝ) (lower : G → ℝ)
    (source : value=reference+∑ k,coefficient k*record (origin k) actual)
    (support : ∀ g, lower g≤groupedField origin
      (fun k x => coefficient k*record (origin k) x) g actual) :
    reference+∑ g,lower g≤value := by
  have h := Finset.sum_le_sum (fun g (_ : g∈(Finset.univ : Finset G)) => support g)
  rw [source_partition origin coefficient record actual] at h
  rw [source]
  linarith

/-- Refining a bound on one actual argument permits a tighter own-error premise. -/
theorem source_local_admission {X Y : Type*} (x : X) (actual : Y)
    (region : X → Prop) (law : X → Y → Prop) (allowance : Y → Prop)
    (input : region x) (equation : law x actual)
    (contract : ∀ a, region a → ∀ y,law a y → allowance y) : allowance actual :=
  contract x input actual equation

/-- A strict source enclosure certifies the actual selector, including its tie
policy. This is stronger than zero defect of a chosen linear comparison. -/
theorem interval_selector (lower actual upper : ℝ) (active : Prop)
    [Decidable active] (lo : lower≤actual) (hi : actual≤upper)
    (on : active → 0<lower) (off : ¬active → upper<0) :
    (0<actual ↔ active) ∧ max actual 0=(if active then actual else 0) := by
  by_cases h : active
  · have hp : 0<actual := lt_of_lt_of_le (on h) lo
    simp [h,hp,max_eq_left hp.le]
  · have hn : actual<0 := lt_of_le_of_lt hi (off h)
    simp [h,not_lt.mpr hn.le,max_eq_right hn.le]

/-- All joint output rows consume one admitted response regime. The native
projection contact remains; the active coordinates are not independent ports. -/
theorem projection_in_regime {I : Type*} [Fintype I] [DecidableEq I]
    (active : Finset I) (lower actual upper weight : I → ℝ)
    (bias contact output : ℝ)
    (lo : ∀ i,lower i≤actual i) (hi : ∀ i,actual i≤upper i)
    (on : ∀ i,i∈active → 0<lower i)
    (off : ∀ i,i∉active → upper i<0)
    (source : output=bias+contact+∑ i,weight i*max (actual i) 0) :
    output=bias+contact+∑ i∈active,weight i*actual i := by
  have same : ∀ i,max (actual i) 0=(if i∈active then actual i else 0) := by
    intro i
    exact (interval_selector (lower i) (actual i) (upper i) (i∈active)
      (lo i) (hi i) (on i) (off i)).2
  rw [source]
  simp_rw [same,mul_ite,mul_zero]
  simp

/-- Exact composition of the same actual mean/test/response/projection. It
does not replace native evaluation by reassociated arithmetic. -/
theorem native_preparation_in_regime
    {E C V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup V] [Module ℝ V]
    (K : E →ₗ[ℝ] C) (D : C →ₗ[ℝ] C) (W : C →ₗ[ℝ] V)
    (mean : E) (test response testBias testContact : C)
    (output projectionBias projectionContact : V)
    (testLaw : test=K mean+testBias+testContact)
    (regime : response=D test)
    (projectionLaw : output=W response+projectionBias+projectionContact) :
    output=(W.comp (D.comp K)) mean+W (D testBias)+W (D testContact)
      +projectionBias+projectionContact := by
  rw [projectionLaw,regime,testLaw]
  simp only [map_add,LinearMap.comp_apply]

end
end VerificationKernel.Mechanics.Recovered.SourceOperationRead

end

section

/-! Two anchors constrain one actual source. Native residuals are a shared
field, not independent copies. This supplies source constraints and exact
update identities; a whole-original signed consumer certificate is separate. -/
namespace VerificationKernel.Mechanics.Recovered.JointChordSource
open Finset

noncomputable def chord (t x0 x1 : ℝ) : ℝ := (1-t)*x0+t*x1
noncomputable def defect (t x x0 x1 : ℝ) : ℝ := x-chord t x0 x1
noncomputable def responseGap (t a0 a1 : ℝ) : ℝ :=
  chord t (max a0 0) (max a1 0)-max (chord t a0 a1) 0

/-- Adding two quantities evaluated on the same three operands adds their chord defects. -/
theorem defect_add (t x x₀ x₁ y y₀ y₁ : ℝ) :
    defect t (x+y) (x₀+y₀) (x₁+y₁) = defect t x x₀ x₁ + defect t y y₀ y₁ := by
  unfold defect chord
  ring

theorem product_chord (t g g0 g1 p p0 p1 : ℝ) :
    defect t (g*p) (g0*p0) (g1*p1) =
      g*defect t p p0 p1+chord t p0 p1*defect t g g0 g1-
        t*(1-t)*(g1-g0)*(p1-p0) := by
  unfold defect chord
  ring

theorem response_gap_nonnegative (t a0 a1 : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    0≤responseGap t a0 a1 := by
  have ht : 0≤1-t := by linarith
  have ha := add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left a0 0) ht)
    (mul_le_mul_of_nonneg_left (le_max_left a1 0) ht0)
  have hz : 0≤chord t (max a0 0) (max a1 0) :=
    add_nonneg (mul_nonneg ht (le_max_right _ _))
      (mul_nonneg ht0 (le_max_right _ _))
  exact sub_nonneg.mpr (max_le ha hz)

/-- The native argument may depart from its chord and cross either endpoint sign. -/
theorem response_chord (t a a0 a1 : ℝ) :
    ∃ theta : ℝ, 0≤theta ∧ theta≤1 ∧
      defect t (max a 0) (max a0 0) (max a1 0)=
        theta*defect t a a0 a1-responseGap t a0 a1 := by
  obtain ⟨theta,h0,h1,h⟩ := JoinedNativeRevisions.rectifier_gain
    (chord t a0 a1) (defect t a a0 a1)
  have arg : chord t a0 a1+defect t a a0 a1=a := by unfold defect; ring
  rw [arg] at h
  refine ⟨theta,h0,h1,?_⟩
  unfold defect responseGap
  rw [h]
  unfold defect
  ring

theorem crossing_gap (t a0 a1 : ℝ)
    (ha0 : a0≤0) (ha1 : 0≤a1) :
    responseGap t a0 a1=min (t*a1) (-(1-t)*a0) := by
  unfold responseGap
  rw [max_eq_right ha0,max_eq_left ha1]
  by_cases h : 0≤chord t a0 a1
  · rw [max_eq_left h]
    have order : -(1-t)*a0≤t*a1 := by dsimp [chord] at h; linarith
    rw [min_eq_right order]
    unfold chord
    ring
  · have hn : chord t a0 a1≤0 := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right hn]
    have order : t*a1≤-(1-t)*a0 := by dsimp [chord] at hn; linarith
    rw [min_eq_left order]
    unfold chord
    ring

/-- The cubic source-weighted terms cancel exactly. -/
theorem joined_sector_identity (t L r w D V : ℝ) :
    (1-t)*((w+t*V)*(L*(r+t*D)-(w+t*V)))+
      t*((w-(1-t)*V)*(L*(r-(1-t)*D)-(w-(1-t)*V))) =
        L*r*w-w^2+t*(1-t)*V*(L*D-V) := by ring

theorem joined_sector_bound (t L r w D V : ℝ) (ht0 : 0≤t) (ht1 : t≤1)
    (left : 0≤(w+t*V)*(L*(r+t*D)-(w+t*V)))
    (right : 0≤(w-(1-t)*V)*(L*(r-(1-t)*D)-(w-(1-t)*V))) :
    w^2-L*r*w≤t*(1-t)*V*(L*D-V) := by
  have h := add_nonneg (mul_nonneg (by linarith : 0≤1-t) left)
    (mul_nonneg ht0 right)
  rw [joined_sector_identity] at h
  linarith

/-- Reuse the paid finite-sector theorem twice, on one comparison field. -/
theorem field_chord_bound (S : ℝ → ℝ) (L t x x0 x1 : ℝ) (hL : 0≤L)
    (ht0 : 0≤t) (ht1 : t≤1)
    (field : ∀ a b, ∃ k : ℝ, 0≤k ∧ k≤L ∧ S a-S b=k*(a-b)) :
    (defect t (S x) (S x0) (S x1))^2-
      L*defect t x x0 x1*defect t (S x) (S x0) (S x1) ≤
        t*(1-t)*(S x1-S x0)*(L*(x1-x0)-(S x1-S x0)) := by
  have pair (a b : ℝ) : 0≤(S a-S b)*(L*(a-b)-(S a-S b)) := by
    obtain ⟨k,hk,hkL,h⟩ := field a b
    simpa only [sub_zero] using (CompleteQuadraticCondition.finite_sector_iff (a-b) (S a-S b) 0 L hL).mp
      ⟨k,hk,hkL,by simpa using h⟩
  apply joined_sector_bound t L (defect t x x0 x1)
    (defect t (S x) (S x0) (S x1)) (x1-x0) (S x1-S x0) ht0 ht1
  · convert pair x x0 using 1 <;> unfold defect chord <;> ring
  · convert pair x x1 using 1 <;> unfold defect chord <;> ring

theorem native_residual_coherence (e e0 e1 : ℝ) :
    (e-e0)-(e-e1)=e1-e0 := by ring

/-- No native monotonicity: remove the same residual field at all three points. -/
theorem native_chord_bound (G S E : ℝ → ℝ) (L t x x0 x1 : ℝ) (hL : 0≤L)
    (ht0 : 0≤t) (ht1 : t≤1) (native : ∀ a, G a=S a+E a)
    (field : ∀ a b, ∃ k : ℝ, 0≤k ∧ k≤L ∧ S a-S b=k*(a-b)) :
    (defect t (G x) (G x0) (G x1)-defect t (E x) (E x0) (E x1))^2-
      L*defect t x x0 x1*
        (defect t (G x) (G x0) (G x1)-defect t (E x) (E x0) (E x1)) ≤
      t*(1-t)*((G x1-G x0)-(E x1-E x0))*
        (L*(x1-x0)-((G x1-G x0)-(E x1-E x0))) := by
  simp only [native, defect_add, add_sub_cancel_right]
  convert field_chord_bound S L t x x0 x1 hL ht0 ht1 field using 1
  ring

/-- Keep the signed projection term in the complete weighted field. -/
theorem collective_chord_bound {I : Type*} [Fintype I]
    (weight r w budget : I → ℝ) (L t : ℝ)
    (weights : ∀ i, 0≤weight i)
    (sources : ∀ i, (w i)^2-L*r i*w i≤t*(1-t)*budget i) :
    (∑ i, weight i*((w i)^2-L*r i*w i))≤
      t*(1-t)*(∑ i, weight i*budget i) := by
  have h := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (sources i) (weights i)
  calc
    _ ≤ ∑ i, weight i*(t*(1-t)*budget i) := h
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring

/-- Complete ordered product/add/add update; one contact per actual store. -/
theorem complete_update_chord
    (t x x0 x1 g g0 g1 p p0 p1 b b0 b1 e e0 e1 : ℝ) :
    ∃ theta : ℝ, 0≤theta ∧ theta≤1 ∧
      defect t (max (x+g*p+b+e) 0)
        (max (x0+g0*p0+b0+e0) 0) (max (x1+g1*p1+b1+e1) 0) =
      theta*(defect t x x0 x1+g*defect t p p0 p1+
        chord t p0 p1*defect t g g0 g1+defect t b b0 b1+
        defect t e e0 e1-t*(1-t)*(g1-g0)*(p1-p0))-
      responseGap t (x0+g0*p0+b0+e0) (x1+g1*p1+b1+e1) := by
  obtain ⟨theta,h0,h1,h⟩ := response_chord t (x+g*p+b+e)
    (x0+g0*p0+b0+e0) (x1+g1*p1+b1+e1)
  refine ⟨theta,h0,h1,?_⟩
  rw [h]
  simp only [defect_add, product_chord]
  ring

end VerificationKernel.Mechanics.Recovered.JointChordSource

end

section

/-! CD: the owned comparison field at a source argument chord supplies a
known forcing; the remaining finite slope is still actual-source conditioned. -/
namespace VerificationKernel.Mechanics.Recovered.SharedChordDynamics
open Finset JointChordSource

noncomputable def forcing (S : ℝ → ℝ) (t a0 a1 : ℝ) : ℝ :=
  S (chord t a0 a1)-chord t (S a0) (S a1)

theorem field_deviation (G S E : ℝ → ℝ) (L t a a0 a1 : ℝ)
    (native : ∀ x, G x=S x+E x)
    (field : ∀ x y, ∃ k : ℝ, 0≤k ∧ k≤L ∧ S x-S y=k*(x-y)) :
    ∃ k : ℝ, 0≤k ∧ k≤L ∧
      defect t (G a) (G a0) (G a1)=
        k*defect t a a0 a1+forcing S t a0 a1+defect t (E a) (E a0) (E a1) := by
  obtain ⟨k,h0,h1,h⟩ := field a (chord t a0 a1)
  refine ⟨k,h0,h1,?_⟩
  simp only [defect,forcing,chord,native] at *
  nlinarith

theorem forcing_endpoints (S : ℝ → ℝ) (a0 a1 : ℝ) :
    forcing S 0 a0 a1=0 ∧ forcing S 1 a0 a1=0 := by
  simp [forcing,chord]

/-- A signed coefficient range retains the exact common endpoint factor. -/
theorem forcing_factor_bounds (t sigma H lo hi : ℝ) (ht0 : 0≤t) (ht1 : t≤1)
    (identity : sigma=t*(1-t)*H) (lower : lo≤H) (upper : H≤hi) :
    t*(1-t)*lo≤sigma ∧ sigma≤t*(1-t)*hi := by
  have ht : 0≤t*(1-t) := mul_nonneg ht0 (by linarith)
  rw [identity]
  exact ⟨mul_le_mul_of_nonneg_left lower ht,mul_le_mul_of_nonneg_left upper ht⟩

/-- Gain and offset use the same controller response and common source row. -/
theorem joined_controller {I : Type*} [Fintype I]
    (wg wb h : I → ℝ) (barP k eg sigma er eb : ℝ) :
    barP*(k*((∑ i, wg i*h i)+eg)+sigma+er)+((∑ i, wb i*h i)+eb) =
      (∑ i, (barP*k*wg i+wb i)*h i)+barP*(k*eg+sigma+er)+eb := by
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

/-- Substitute the coupled source row into the full ordered revision. -/
theorem complete_revision {I : Type*} [Fintype I]
    (wg wb h : I → ℝ)
    (theta rx g rp barP k eg sigma er eb contact covariance gap : ℝ) :
    theta*(rx+g*rp+barP*(k*((∑ i, wg i*h i)+eg)+sigma+er)+
      ((∑ i, wb i*h i)+eb)+contact-covariance)-gap =
    theta*(rx+g*rp+(∑ i, (barP*k*wg i+wb i)*h i)+
      barP*(k*eg+sigma+er)+eb+contact-covariance)-gap := by
  have hjoin := joined_controller wg wb h barP k eg sigma er eb
  have h := congrArg (fun x : ℝ => theta*x) hjoin
  nlinarith

/-- The known forcing and source product covariance meet before support. -/
theorem collective_forcing {I : Type*} [Fintype I]
    (w p H covariance : I → ℝ) (t : ℝ) :
    (∑ i, w i*(p i*(t*(1-t)*H i)-t*(1-t)*covariance i)) =
      t*(1-t)*(∑ i, w i*(p i*H i-covariance i)) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

end VerificationKernel.Mechanics.Recovered.SharedChordDynamics

end

section

/-! COF: one complete source read separates known original-parameter forcing
from actual native/response departure. This applies existing finite expansion,
CD factor bounds and the quadratic knot theorem. No source continuity assumed. -/
namespace VerificationKernel.Mechanics.Recovered.CommonOriginalField
open Finset
noncomputable section

theorem complete_source_forcing {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (state native remainder forcing : ℕ → E)
    (operator : ℕ → E →ₗ[ℝ] E) (read : ℕ → E →ₗ[ℝ] ℝ)
    (source : ∀ i<n,state (i+1)=operator i (state i)+native i+remainder i+forcing i)
    (pullback : ∀ i<n,read i=(read (i+1)).comp (operator i)) :
    read n (state n)=read 0 (state 0)+
      (∑ i∈range n,read (i+1) (native i))+
      (∑ i∈range n,read (i+1) (remainder i))+
      ∑ i∈range n,read (i+1) (forcing i) := by
  have h := SourceOperationRead.complete_source_read n state native
    (fun i => remainder i+forcing i) operator read
    (by intro i hi; simpa only [add_assoc] using source i hi) pullback
  simpa only [map_add,sum_add_distrib,add_assoc] using h

/-- The source's two repeated input-store roles are shared scalars. -/
theorem paired_original_read {I J : Type*} (plus : Finset I) (minus : Finset J)
    (a : I → ℝ) (b : J → ℝ) (eplus eminus : ℝ) :
    (∑ i∈plus,a i*eplus)+(∑ j∈minus,b j*eminus)=
      (∑ i∈plus,a i)*eplus+(∑ j∈minus,b j)*eminus := by
  simp only [sum_mul]

/-- All source covariance and gain forcing share the same original factor. -/
theorem common_factor_bounds (t spline H covariance lower upper : ℝ)
    (ht0 : 0≤t) (ht1 : t≤1) (lo : lower≤H) (hi : H≤upper) :
    spline+t*(1-t)*(lower-covariance)≤spline+t*(1-t)*(H-covariance) ∧
    spline+t*(1-t)*(H-covariance)≤spline+t*(1-t)*(upper-covariance) := by
  have h := SharedChordDynamics.forcing_factor_bounds t (t*(1-t)*(H-covariance))
    (H-covariance) (lower-covariance) (upper-covariance) ht0 ht1 rfl
    (by linarith) (by linarith)
  constructor <;> linarith [h.1,h.2]

/-- Existing endpoint/stationary-point theorem, specialized to COF's field. -/
theorem quadratic_field_lower (a b q left right x bound : ℝ)
    (hx0 : left≤x) (hx1 : x≤right)
    (candidates : ∀ y,
      (y=left ∨ y=right ∨ (left<y ∧ y<right ∧ -2*q*y+(b+q)=0)) →
      bound≤a+b*y+q*y*(1-y)) :
    bound≤a+b*x+q*x*(1-x) := by
  obtain ⟨y,hy,hvalue⟩ := quadratic_piece_min
    (a := -q) (b := b+q) (c := a) hx0 hx1
  have hy' : y=left ∨ y=right ∨ (left<y ∧ y<right ∧ -2*q*y+(b+q)=0) := by
    rcases hy with h|h|⟨h0,h1,h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h0,h1,by nlinarith only [h2]⟩)
  have hb := candidates y hy'
  nlinarith only [hvalue,hb]

/-- Known forcing alone is insufficient; the complete actual remainder is
still required at the same original parameter. -/
theorem complete_source_lower (output known remainder lower budget : ℝ)
    (source : output=known+remainder) (hk : lower≤known)
    (hr : -budget≤remainder) : lower-budget≤output := by
  rw [source]
  linarith

theorem complete_source_positive (output known remainder lower budget : ℝ)
    (source : output=known+remainder) (hk : lower≤known)
    (hr : -budget≤remainder) (slack : budget<lower) : 0<output := by
  have h := complete_source_lower output known remainder lower budget source hk hr
  linarith

end
end VerificationKernel.Mechanics.Recovered.CommonOriginalField

end

section

/-! Reuse complete source expansion around the prepared original field.
The prepared field need not satisfy the nonlinear source equations. Its
deterministic defect is retained separately from the native correction. -/
namespace VerificationKernel.Mechanics.Recovered.PreparedSourceCorrection
noncomputable section

theorem necessary_correction_interval (output known native nonlinear flo fhi klo khi cap : ℝ)
    (source : output=known+native+nonlinear)
    (hf : flo≤output ∧ output≤fhi) (hk : klo≤known ∧ known≤khi)
    (hn : -cap≤native ∧ native≤cap) :
    flo-khi≤native+nonlinear ∧ native+nonlinear≤fhi-klo ∧
    flo-khi-cap≤nonlinear ∧ nonlinear≤fhi-klo+cap := by
  constructor
  · linarith [hf.1,hk.2]
  constructor
  · linarith [hf.2,hk.1]
  constructor <;> linarith [hf.1,hf.2,hk.1,hk.2,hn.1,hn.2]

theorem native_only_excluded (output known native nonlinear flo fhi klo khi cap : ℝ)
    (source : output=known+native+nonlinear)
    (hf : flo≤output ∧ output≤fhi) (hk : klo≤known ∧ known≤khi)
    (hn : -cap≤native ∧ native≤cap) (gap : 0<flo-khi-cap) :
    0<nonlinear := by
  have h := necessary_correction_interval output known native nonlinear flo fhi klo khi cap
    source hf hk hn
  exact lt_of_lt_of_le gap h.2.2.1

/-- A paid nonzero interior correction rules out an affine remainder with
the authenticated zero endpoint contacts. No continuity hypothesis is used. -/
theorem correction_not_affine (correction : ℝ → ℝ) (t : ℝ)
    (ht : t∈Set.Icc (0:ℝ) 1)
    (left : correction 0=0) (right : correction 1=0)
    (interior : correction t≠0) :
    ¬∃ a b : ℝ,∀ x∈Set.Icc (0:ℝ) 1,correction x=a+b*x := by
  intro h
  obtain ⟨a,b,h⟩ := h
  have h0 := h 0 (by constructor <;> norm_num)
  have h1 := h 1 (by constructor <;> norm_num)
  have ha : a=0 := by simpa [left] using h0.symm
  have hb : b=0 := by simpa [right,ha] using h1.symm
  exact interior (by simpa [ha,hb] using h t ht)

/-- Even when the endpoint errors need only be bounded, a nonzero midpoint
forces a uniform affine approximation error. This is not a decision rule
obstruction and does not require continuity of the source. -/
theorem affine_correction_error_floor (value a b error gap : ℝ)
    (left : |a|≤error) (right : |a+b|≤error)
    (middle : |value-(a+b/2)|≤error) (witness : gap≤|value|) :
    gap/2≤error := by
  obtain ⟨l0,l1⟩ := abs_le.mp left
  obtain ⟨r0,r1⟩ := abs_le.mp right
  obtain ⟨m0,m1⟩ := abs_le.mp middle
  have h : |value|≤2*error := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

theorem prepared_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (actual next prepared preparedNext forcing native remainder : E)
    (operator : E →ₗ[ℝ] E)
    (source : next=operator actual+forcing+native+remainder)
    (comparison : preparedNext=operator prepared+forcing) :
    next-preparedNext=operator (actual-prepared)+native+remainder := by
  rw [source,comparison,map_sub]
  abel

/-- Recentring does not delete the response defect of the prepared argument. -/
theorem rectifier_prepared (base prepared error mask : ℝ) :
    ∃ theta : ℝ, 0≤theta ∧ theta≤1 ∧
    max (base+prepared+error) 0-max base 0-mask*(prepared+error)=
      (max (base+prepared) 0-max base 0-mask*prepared)+(theta-mask)*error := by
  obtain ⟨theta,h0,h1,h⟩ := JoinedNativeRevisions.rectifier_gain (base+prepared) error
  refine ⟨theta,h0,h1,?_⟩
  rw [h]
  ring

theorem finite_response_prepared (S : ℝ → ℝ) (L base prepared error slope : ℝ)
    (field : ∀ a b,∃ k : ℝ,0≤k ∧ k≤L ∧ S a-S b=k*(a-b)) :
    ∃ k : ℝ,0≤k ∧ k≤L ∧
      S (base+prepared+error)-S base-slope*(prepared+error)=
        (S (base+prepared)-S base-slope*prepared)+(k-slope)*error := by
  obtain ⟨k,h0,h1,h⟩ := field (base+prepared+error) (base+prepared)
  refine ⟨k,h0,h1,?_⟩
  have he : base+prepared+error-(base+prepared)=error := by ring
  rw [he] at h
  nlinarith only [h]

/-- Every known/prepared and actual-error product is retained. -/
theorem product_prepared (t dG dP pG pP eG eP : ℝ) :
    (t*dG*(pP+eP)+t*dP*(pG+eG)+(pG+eG)*(pP+eP))-
      (t*dG*pP+t*dP*pG+pG*pP)=
        (t*dG+pG)*eP+(t*dP+pP)*eG+eG*eP := by ring

/-- Gain and offset use one controller change. The gain's fresh defect is
read by actual content, not by an independently selected payload. -/
theorem joined_prepared_controller
    (ex cg ep cp k wg wb controller gainContact gainDefect offsetDefect productDefect : ℝ) :
    ex+cg*ep+cp*(k*(wg*controller+gainContact)+gainDefect)+
      ep*(k*(wg*controller+gainContact)+gainDefect)+wb*controller+
      offsetDefect+productDefect =
    ex+cg*ep+((cp+ep)*k*wg+wb)*controller+
      (cp+ep)*(k*gainContact+gainDefect)+offsetDefect+productDefect := by ring

end
end VerificationKernel.Mechanics.Recovered.PreparedSourceCorrection

end

section

/-! A signed-prefix native contact, conditional on the owned finite RNE
store inequalities. This neither implements IEEE rounding nor admits a
host kernel. Prefixes use the same source operands in their original order. -/
namespace VerificationKernel.Mechanics.Recovered.OrderedPrefixContact
noncomputable section
open Finset

theorem step (u eta a s d mu rho : ℝ) (hu : 0≤u)
    (product : |mu|≤u*|a|+eta)
    (addition : |rho|≤u*|s+d+mu|+eta) :
    |d+mu+rho|≤(1+u)*|d|+(1+u)*u*|a|+u*|s|+(2+u)*eta := by
  have h1 := abs_add_le (s+d) mu
  have h2 := abs_add_le s d
  have h3 := abs_add_le (d+mu) rho
  have h4 := abs_add_le d mu
  have h5 : u*|s+d+mu|≤u*(|s|+|d|+|mu|) :=
    mul_le_mul_of_nonneg_left (by linarith) hu
  have h6 : (1+u)*|mu|≤(1+u)*(u*|a|+eta) :=
    mul_le_mul_of_nonneg_left product (by linarith)
  nlinarith

theorem source_step (R : ℝ → ℝ) (u eta a s y : ℝ) (hu : 0≤u)
    (product : |R a-a|≤u*|a|+eta)
    (addition : |R (y+R a)-(y+R a)|≤u*|y+R a|+eta) :
    |R (y+R a)-(s+a)|≤(1+u)*|y-s|+(1+u)*u*|a|+u*|s+a|+(2+u)*eta := by
  have h := step u eta a (s+a) (y-s) (R a-a)
    (R (y+R a)-(y+R a)) hu product
    (by
      have he : s+a+(y-s)+(R a-a)=y+R a := by ring
      rw [he]
      exact addition)
  have hd : y-s+(R a-a)+(R (y+R a)-(y+R a))=R (y+R a)-(s+a) := by ring
  rw [hd] at h
  exact h

theorem zero_step (R : ℝ → ℝ) (native exactSum : ℝ)
    (zero : R 0=0) (fixed : R native=native) :
    R (native+R 0)-(exactSum+0)=native-exactSum := by
  simp [zero,fixed]

/-- Covers both a genuine step and a proved-zero step without shortening n. -/
theorem zero_majorant (q e : ℝ) (hq : 1≤q) (he : 0≤e) : e≤q*e := by
  nlinarith

/-- The final bias multiplies accumulated error by q once. Keeping that
factor here gives q^n, not a silently missing factor or q^(n+1). -/
theorem accumulated (q : ℝ) (hq : 1≤q) (error cost : ℕ → ℝ)
    (initial : error 0=0) (nonneg : ∀ j,0≤cost j)
    (recurrence : ∀ j,error (j+1)≤q*error j+cost j) :
    ∀ n,q*error n≤q^n*∑ j∈range n,cost j := by
  intro n
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    have hq0 : 0≤q := by linarith
    have hpow : 1≤q^n := one_le_pow₀ hq
    have hterm : q*cost n≤q^(n+1)*cost n := by
      rw [pow_succ]
      nlinarith [nonneg n,mul_nonneg (sub_nonneg.mpr hpow) (nonneg n)]
    calc
      q*error (n+1) ≤ q*(q*error n+cost n) :=
        mul_le_mul_of_nonneg_left (recurrence n) hq0
      _ ≤ q*(q^n*∑ j∈range n,cost j)+q*cost n := by
        nlinarith [mul_le_mul_of_nonneg_left ih hq0]
      _ ≤ q^(n+1)*∑ j∈range (n+1),cost j := by
        rw [pow_succ] at hterm
        rw [sum_range_succ,pow_succ]
        nlinarith [hterm]

theorem final_store (u eta exact error rho : ℝ) (hu : 0≤u)
    (rounding : |rho|≤u*|exact+error|+eta) :
    |error+rho|≤(1+u)*|error|+u*|exact|+eta := by
  have h1 := abs_add_le exact error
  have h2 := abs_add_le error rho
  have h3 := mul_le_mul_of_nonneg_left h1 hu
  nlinarith

/-- A finite complete reduction and its final bias, with outward growth. -/
theorem complete_budget (u eta exact G : ℝ) (hu : 0≤u)
    (error cost : ℕ → ℝ) (initial : error 0=0)
    (nonneg : ∀ j,0≤cost j)
    (recurrence : ∀ j,error (j+1)≤(1+u)*error j+cost j)
    (n : ℕ) (growth : (1+u)^n≤G) (outputError : ℝ)
    (last : outputError≤(1+u)*error n+u*|exact|+eta) :
    outputError≤G*(∑ j∈range n,cost j)+u*|exact|+eta := by
  have ha := accumulated (1+u) (by linarith) error cost initial nonneg recurrence n
  have hs : 0≤∑ j∈range n,cost j := sum_nonneg (fun j _ => nonneg j)
  have hg := mul_le_mul_of_nonneg_right growth hs
  linarith

theorem minimum_contact (error old fresh : ℝ)
    (ho : |error|≤old) (hn : |error|≤fresh) : |error|≤min old fresh :=
  le_min ho hn

/-- OP2 with the complete signed prefixes and source-proved zero mask.
The recurrence is supplied by source_step or zero_step at each position. -/
theorem signed_prefix_budget (u eta exact G : ℝ) (hu : 0≤u) (heta : 0≤eta)
    (error term signedPrefix mask : ℕ → ℝ) (initial : error 0=0)
    (hm : ∀ j,0≤mask j)
    (recurrence : ∀ j,error (j+1)≤(1+u)*error j+
      ((1+u)*u*|term j|+u*(mask j*|signedPrefix j|)+(2+u)*eta*mask j))
    (n : ℕ) (growth : (1+u)^n≤G) (outputError : ℝ)
    (last : outputError≤(1+u)*error n+u*|exact|+eta) :
    outputError≤G*((1+u)*u*(∑ j∈range n,|term j|)+
      u*(∑ j∈range n,mask j*|signedPrefix j|)+(2+u)*eta*(∑ j∈range n,mask j))+
      u*|exact|+eta := by
  let cost := fun j => (1+u)*u*|term j|+u*(mask j*|signedPrefix j|)+(2+u)*eta*mask j
  have hc : ∀ j,0≤cost j := by
    intro j
    dsimp [cost]
    have := hm j
    positivity
  have h := complete_budget u eta exact G hu error cost initial hc recurrence n growth outputError last
  simpa only [cost, sum_add_distrib, ← mul_sum] using h

/-- Complete signed consumer; minima do not split the actual contact. -/
theorem complete_read {ι : Type*} [Fintype ι]
    (row contact cap : ι → ℝ) (bound : ∀ i,|contact i|≤cap i) :
    |∑ i,row i*contact i|≤∑ i,|row i| * cap i := by
  calc
    |∑ i,row i*contact i|≤∑ i,|row i*contact i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,|row i| * cap i := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)

end
end VerificationKernel.Mechanics.Recovered.OrderedPrefixContact

end
