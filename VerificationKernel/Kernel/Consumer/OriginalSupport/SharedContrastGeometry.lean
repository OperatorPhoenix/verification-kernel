import VerificationKernel.Kernel.Consumer.OriginalSupport.CollectiveAndChannelFeasibility
import VerificationKernel.Kernel.Discovery.SpatialRead

/-! Source-shared spatial contrast budgets and single-path contrast accounts. -/

section

/-! Source-shared spatial contrast constraints. Native product/contact wires
are retained, so the consumer-facing consequences have degree two. -/
namespace VerificationKernel.Mechanics.Recovered.SharedContrastBudget
open Finset

theorem response_complementarity (z : ℝ) : max z 0*(max z 0-z)=0 := by
  rcases le_total 0 z with h | h
  · rw [max_eq_left h]; ring
  · rw [max_eq_right h]; ring

def cross (yi yj vi vj : ℝ) : ℝ := yi*(yj+vi-vj-yi)

set_option linter.unusedVariables false in
theorem cross_identity (vi vj b yi yj : ℝ)
    (hi : yi=max (vi+b) 0) (hj : yj=max (vj+b) 0) :
    cross yi yj vi vj=yi*(yj-(vj+b)) := by
  have h := response_complementarity (vi+b)
  rw [← hi] at h; unfold cross; nlinarith

theorem cross_nonnegative (vi vj b yi yj : ℝ)
    (hi : yi=max (vi+b) 0) (hj : yj=max (vj+b) 0) :
    0≤cross yi yj vi vj := by
  rw [cross_identity vi vj b yi yj hi hj]
  apply mul_nonneg
  · rw [hi]; exact le_max_right _ _
  · rw [hj]; exact sub_nonneg.mpr (le_max_left _ _)

theorem pair_slack (yi yj vi vj : ℝ) :
    (yi-yj)*(vi-vj)-(yi-yj)^2=
      cross yi yj vi vj+cross yj yi vj vi := by unfold cross; ring

theorem pair_budget (vi vj b yi yj : ℝ)
    (hi : yi=max (vi+b) 0) (hj : yj=max (vj+b) 0) :
    (yi-yj)^2≤(yi-yj)*(vi-vj) := by
  have h1 := cross_nonnegative vi vj b yi yj hi hj
  have h2 := cross_nonnegative vj vi b yj yi hj hi
  have he := pair_slack yi yj vi vj
  linarith

theorem native_cross (xi xj mi mj esi esj eri erj b yi yj : ℝ)
    (hi : yi=max (xi+mi+b+esi+eri) 0)
    (hj : yj=max (xj+mj+b+esj+erj) 0) :
    0≤cross yi yj (xi+mi+esi+eri) (xj+mj+esj+erj) := by
  apply cross_nonnegative _ _ b yi yj
  · convert hi using 1; congr 1; ring
  · convert hj using 1; congr 1; ring

theorem native_product_minor (g pi pj mi mj epi epj : ℝ)
    (hi : mi=g*pi+epi) (hj : mj=g*pj+epj) :
    (mi-epi)*pj-(mj-epj)*pi=0 := by rw [hi,hj]; ring

theorem weighted_budget {I : Type*} (edges : Finset (I×I))
    (w : I×I → ℝ) (y v : I → ℝ) (b : ℝ)
    (hw : ∀ e∈edges,0≤w e) (hy : ∀ i,y i=max (v i+b) 0) :
    (∑ e∈edges,w e*(y e.1-y e.2)^2)≤
      ∑ e∈edges,w e*((y e.1-y e.2)*(v e.1-v e.2)) := by
  apply sum_le_sum
  intro e he
  exact mul_le_mul_of_nonneg_left
    (pair_budget (v e.1) (v e.2) b (y e.1) (y e.2) (hy e.1) (hy e.2)) (hw e he)

theorem weighted_slack {I : Type*} (edges : Finset (I×I))
    (w : I×I → ℝ) (y v : I → ℝ) :
    (∑ e∈edges,w e*((y e.1-y e.2)*(v e.1-v e.2)))-
      (∑ e∈edges,w e*(y e.1-y e.2)^2)=
    ∑ e∈edges,w e*(cross (y e.1) (y e.2) (v e.1) (v e.2)+
      cross (y e.2) (y e.1) (v e.2) (v e.1)) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  rw [← pair_slack]
  ring

theorem centered_pair_sum {I : Type*} (s : Finset I) (y v : I → ℝ)
    (hy : (∑ i∈s,y i)=0) (hv : (∑ i∈s,v i)=0) :
    (∑ i∈s,∑ j∈s,(y i-y j)*(v i-v j))=
      2*(s.card:ℝ)*(∑ i∈s,y i*v i) := by
  have expand : ∀ i j,(y i-y j)*(v i-v j)=
      y i*v i-y i*v j-y j*v i+y j*v j := by intros; ring
  simp_rw [expand,sum_add_distrib,sum_sub_distrib]
  simp [← sum_mul,← mul_sum,hy,hv,sum_const,nsmul_eq_mul]
  ring

theorem centered_budget {I : Type*} (s : Finset I) (y v : I → ℝ)
    (hne : s.Nonempty) (hy : (∑ i∈s,y i)=0) (hv : (∑ i∈s,v i)=0)
    (pairs : ∀ i∈s,∀ j∈s,(y i-y j)^2≤(y i-y j)*(v i-v j)) :
    (∑ i∈s,(y i)^2)≤∑ i∈s,y i*v i := by
  have h : (∑ i∈s,∑ j∈s,(y i-y j)^2)≤
      ∑ i∈s,∑ j∈s,(y i-y j)*(v i-v j) := by
    apply sum_le_sum
    intro i hi
    exact sum_le_sum fun j hj => pairs i hi j hj
  have hs : (∑ i∈s,∑ j∈s,(y i-y j)^2)=
      2*(s.card:ℝ)*(∑ i∈s,(y i)^2) := by
    simpa only [pow_two] using centered_pair_sum s y y hy hy
  rw [hs,centered_pair_sum s y v hy hv] at h
  have hn : 0<(s.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  nlinarith

theorem translated_pair_budget (vi vj b yi yj my mv : ℝ)
    (hi : yi=max (vi+b) 0) (hj : yj=max (vj+b) 0) :
    ((yi-my)-(yj-my))^2≤((yi-my)-(yj-my))*((vi-mv)-(vj-mv)) := by
  simpa only [sub_sub_sub_cancel_right] using pair_budget vi vj b yi yj hi hj

theorem diameter_ball_identity {I : Type*} (s : Finset I) (y v : I → ℝ) :
    (∑ i∈s,(y i-v i/2)^2)-(∑ i∈s,(v i)^2)/4=
      (∑ i∈s,(y i)^2)-(∑ i∈s,y i*v i) := by
  have h : (∑ i∈s,(y i-v i/2)^2)=
      ∑ i∈s,((y i)^2-y i*v i+(v i)^2/4) :=
    sum_congr rfl fun i _ => by ring
  rw [h,sum_add_distrib,sum_sub_distrib,sum_div]
  ring

/-- Exact response on a common prepared vector, reusing the diameter identity.
Both the epigraph and the collective equality are required. -/
theorem collective_energy_graph {I : Type*} [Fintype I] (z y : I → ℝ) :
    (∀ i, y i=max (z i) 0) ↔
      (∀ i, 0≤y i ∧ z i≤y i) ∧
        (∑ i, (y i-z i/2)^2)=(∑ i, (z i)^2)/4 := by
  rw [SourceConstraintTransport.collective_positive_graph]
  have energy : (∑ i, (y i-z i/2)^2)-(∑ i, (z i)^2)/4 =
      ∑ i, y i*(y i-z i) := by
    calc
      _ = (∑ i, (y i)^2)-(∑ i, y i*z i) := by
        simpa using diameter_ball_identity univ y z
      _ = _ := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
  constructor
  · rintro ⟨h,hzero⟩
    exact ⟨h,by linarith⟩
  · rintro ⟨h,heq⟩
    exact ⟨h,by linarith⟩

/-- Two exact response fields constrain their complete difference even when
individual argument signs change. This reuses the common-offset pair law. -/
theorem response_difference_energy {I : Type*} (s : Finset I) (z r : I → ℝ) :
    (∑ i∈s, (2*(max (z i) 0-max (r i) 0)-(z i-r i))^2) ≤
      ∑ i∈s, (z i-r i)^2 := by
  apply sum_le_sum
  intro i hi
  have h := pair_budget (z i) (r i) 0 (max (z i) 0) (max (r i) 0)
    (by simp) (by simp)
  nlinarith

/-- Contract the complete signed consumer before supporting the response
difference. No sign mask, independent extrema or differentiability premise. -/
theorem signed_response_difference {I : Type*} (s : Finset I) (w z r : I → ℝ) :
    (2*(∑ i∈s, w i*(max (z i) 0-max (r i) 0))-
      (∑ i∈s, w i*(z i-r i)))^2 ≤
      (∑ i∈s, (w i)^2)*(∑ i∈s, (z i-r i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq s w
    (fun i => 2*(max (z i) 0-max (r i) 0)-(z i-r i))
  have expand : (∑ i∈s, w i*(2*(max (z i) 0-max (r i) 0)-(z i-r i))) =
      2*(∑ i∈s, w i*(max (z i) 0-max (r i) 0))-(∑ i∈s, w i*(z i-r i)) := by
    calc
      _ = ∑ i∈s, (2*(w i*(max (z i) 0-max (r i) 0))-w i*(z i-r i)) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_sub_distrib, mul_sum]
  rw [expand] at h
  exact h.trans (mul_le_mul_of_nonneg_left (response_difference_energy s z r)
    (sum_nonneg fun i _ => sq_nonneg (w i)))

/-- Uniform source-ball corollary of the same pair budget; all signed
coefficients remain in the consumer before its squared norm is taken. -/
theorem signed_response_nonexpansive {I : Type*} (s : Finset I) (w z r : I → ℝ) :
    (∑ i∈s, w i*(max (z i) 0-max (r i) 0))^2 ≤
      (∑ i∈s, (w i)^2)*(∑ i∈s, (z i-r i)^2) := by
  have hv : (∑ i∈s, (max (z i) 0-max (r i) 0)^2)≤∑ i∈s, (z i-r i)^2 := by
    apply sum_le_sum
    intro i hi
    have h := pair_budget (z i) (r i) 0 (max (z i) 0) (max (r i) 0)
      (by simp) (by simp)
    nlinarith [sq_nonneg (max (z i) 0-max (r i) 0-(z i-r i))]
  exact (sum_mul_sq_le_sq_mul_sq s w (fun i => max (z i) 0-max (r i) 0)).trans
    (mul_le_mul_of_nonneg_left hv (sum_nonneg fun i _ => sq_nonneg (w i)))

theorem response_ball_strict (actual reference read contact allowance energy target : ℝ)
    (head : actual=reference+read+contact) (native : -allowance≤contact)
    (source : read^2≤energy) (orientation : 0<reference-target-allowance)
    (ball : energy<(reference-target-allowance)^2) : target<actual := by
  by_contra h
  have ha : actual≤target := le_of_not_gt h
  have negative : read≤-(reference-target-allowance) := by linarith
  nlinarith

/-- The original orientation must be retained when the radical is removed.
The native contact difference and its allowance are separate premises. -/
theorem response_cone_lower (actual reference read direct contact allowance energy target : ℝ)
    (head : actual=reference+read+contact) (native : -allowance≤contact)
    (source : (2*read-direct)^2≤energy)
    (orientation : 0≤2*(reference-target-allowance)+direct)
    (cone : energy≤(2*(reference-target-allowance)+direct)^2) : target≤actual := by
  by_contra h
  have ha : actual<target := lt_of_not_ge h
  have negative : 2*read-direct < -(2*(reference-target-allowance)+direct) := by linarith
  nlinarith

theorem response_cone_strict (actual reference read direct contact allowance energy target : ℝ)
    (head : actual=reference+read+contact) (native : -allowance≤contact)
    (source : (2*read-direct)^2≤energy)
    (orientation : 0<2*(reference-target-allowance)+direct)
    (cone : energy<(2*(reference-target-allowance)+direct)^2) : target<actual := by
  by_contra h
  have ha : actual≤target := le_of_not_gt h
  have negative : 2*read-direct ≤ -(2*(reference-target-allowance)+direct) := by linarith
  nlinarith

theorem diameter_ball {I : Type*} (s : Finset I) (y v : I → ℝ)
    (h : (∑ i∈s,(y i)^2)≤∑ i∈s,y i*v i) :
    (∑ i∈s,(y i-v i/2)^2)≤(∑ i∈s,(v i)^2)/4 := by
  have he := diameter_ball_identity s y v
  linarith

theorem norm_square_account {I : Type*} (s : Finset I) (y v : I → ℝ) :
    (∑ i∈s,(v i)^2)-(∑ i∈s,(y i)^2)=
      (∑ i∈s,(v i-y i)^2)+2*((∑ i∈s,y i*v i)-(∑ i∈s,(y i)^2)) := by
  have h : (∑ i∈s,(v i-y i)^2)=
      ∑ i∈s,((v i)^2+(y i)^2-2*(y i*v i)) :=
    sum_congr rfl fun i _ => by ring
  rw [h,sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

theorem norm_square_budget {I : Type*} (s : Finset I) (y v : I → ℝ)
    (h : (∑ i∈s,(y i)^2)≤∑ i∈s,y i*v i) :
    (∑ i∈s,(y i)^2)≤∑ i∈s,(v i)^2 := by
  have he := norm_square_account s y v
  have hn : 0≤∑ i∈s,(v i-y i)^2 := sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem complete_consumer {A I J : Type*}
    (sa : Finset A) (si : Finset I) (sj : Finset J)
    (d read : A → ℝ) (q lambda : I → ℝ) (e nu : J → ℝ)
    (actual polynomial target : ℝ) (head : polynomial≤actual)
    (identity : polynomial-target=(∑ a∈sa,d a*(read a)^2)+
      (∑ i∈si,lambda i*q i)+(∑ j∈sj,nu j*e j))
    (hd : ∀ a∈sa,0≤d a) (hq : ∀ i∈si,0≤q i)
    (hl : ∀ i∈si,0≤lambda i) (he : ∀ j∈sj,e j=0) : target≤actual := by
  have h := CompleteQuadraticCondition.complete_certificate sa si sj d read q lambda e nu
    (polynomial-target) identity hd hq hl he
  linarith

theorem native_contact_cannot_be_erased :
    ((1:ℝ)-0)*1-((2:ℝ)-1)*1=0 ∧ (1:ℝ)*1-2*1≠0 := by norm_num

end VerificationKernel.Mechanics.Recovered.SharedContrastBudget

end

section

/-! A single source path joins the four refinement contrast accounts.
The path equalities are not replaced by separate realizability claims. -/
namespace VerificationKernel.Mechanics.Recovered.SharedContrastPath
open Finset

theorem coordinate_energy_account (x y w : ℝ) :
    2*y*w-(y-x)^2-(y^2-x^2)=2*(y*(x+w)-y^2) := by ring

theorem complete_energy_account {I : Type*} (s : Finset I) (x y w : I → ℝ) :
    2*(∑ i∈s,y i*w i)-(∑ i∈s,(y i-x i)^2)-
      ((∑ i∈s,(y i)^2)-(∑ i∈s,(x i)^2))=
    2*((∑ i∈s,y i*(x i+w i))-(∑ i∈s,(y i)^2)) := by
  have h : (∑ i∈s,(2*y i*w i-(y i-x i)^2-((y i)^2-(x i)^2)))=
      ∑ i∈s,2*(y i*(x i+w i)-(y i)^2) :=
    sum_congr rfl fun i _ => coordinate_energy_account (x i) (y i) (w i)
  simpa only [sum_sub_distrib,← mul_sum,mul_assoc] using h

theorem complete_energy_budget {I : Type*} (s : Finset I) (x y w : I → ℝ)
    (firm : (∑ i∈s,(y i)^2)≤∑ i∈s,y i*(x i+w i)) :
    (∑ i∈s,(y i)^2)-(∑ i∈s,(x i)^2)≤
      2*(∑ i∈s,y i*w i)-(∑ i∈s,(y i-x i)^2) := by
  have h := complete_energy_account s x y w
  linarith

theorem four_refinement_account
    (E0 E1 E2 E3 E4 W0 W1 W2 W3 D0 D1 D2 D3 G0 G1 G2 G3 : ℝ)
    (h0 : W0-D0-(E1-E0)=2*G0) (h1 : W1-D1-(E2-E1)=2*G1)
    (h2 : W2-D2-(E3-E2)=2*G2) (h3 : W3-D3-(E4-E3)=2*G3) :
    (W0-D0+W1-D1+W2-D2+W3-D3)-(E4-E0)=2*(G0+G1+G2+G3) := by
  linarith

theorem four_refinement_budget
    (E0 E1 E2 E3 E4 W0 W1 W2 W3 D0 D1 D2 D3 G0 G1 G2 G3 : ℝ)
    (h0 : W0-D0-(E1-E0)=2*G0) (h1 : W1-D1-(E2-E1)=2*G1)
    (h2 : W2-D2-(E3-E2)=2*G2) (h3 : W3-D3-(E4-E3)=2*G3)
    (g0 : 0≤G0) (g1 : 0≤G1) (g2 : 0≤G2) (g3 : 0≤G3) :
    E4-E0≤W0-D0+W1-D1+W2-D2+W3-D3 := by
  have h := four_refinement_account E0 E1 E2 E3 E4 W0 W1 W2 W3
    D0 D1 D2 D3 G0 G1 G2 G3 h0 h1 h2 h3
  linarith

/-- The owned firm response law applies to departure from a common reference,
not only to two positions in one field. Every update and native contact is
inside `w`; it cannot be chosen independently of the original source. -/
theorem response_work_gap_nonnegative {I : Type*} (s : Finset I)
    (prior update referencePrior referenceUpdate : I → ℝ) :
    0 ≤ ∑ i ∈ s,
      ((max (prior i + update i) 0 - max (referencePrior i + referenceUpdate i) 0) *
        ((prior i - referencePrior i) + (update i - referenceUpdate i)) -
      (max (prior i + update i) 0 - max (referencePrior i + referenceUpdate i) 0)^2) := by
  apply sum_nonneg
  intro i hi
  have h := SharedContrastBudget.pair_budget
    (prior i + update i) (referencePrior i + referenceUpdate i) 0
    (max (prior i + update i) 0) (max (referencePrior i + referenceUpdate i) 0)
    (by simp) (by simp)
  nlinarith

/-- The whole path has one exact work account. This is an algebraic identity
at every admitted source assignment, not a bound on the work over a region. -/
theorem path_energy_account (energy work movement gap : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, energy (i+1) - energy i = work i - movement i - 2 * gap i) :
    energy n = energy 0 + ∑ i ∈ range n, (work i - movement i - 2 * gap i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hprior := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
      have hlast := step n (Nat.lt_succ_self n)
      rw [sum_range_succ]
      linarith

/-- Source-wide upper bounds on the JOINT accumulated work can discharge the
next demand. Nonnegative movements and response gaps refund, rather than
multiply, the budget. Obtaining such an upper bound is a separate premise. -/
theorem path_energy_ceiling (energy work movement gap : ℕ → ℝ) (n : ℕ) (cap : ℝ)
    (step : ∀ i < n, energy (i+1) - energy i = work i - movement i - 2 * gap i)
    (bound : energy 0 + ∑ i ∈ range n, (work i - movement i - 2 * gap i) ≤ cap) :
    energy n ≤ cap := by
  rw [path_energy_account energy work movement gap n step]
  exact bound

end VerificationKernel.Mechanics.Recovered.SharedContrastPath

end
