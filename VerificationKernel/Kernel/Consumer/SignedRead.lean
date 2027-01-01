import VerificationKernel.Kernel.Algebra.Extrema
import VerificationKernel.Kernel.Semantics.Simulation
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Signed Read

Pull complete signed controller and proposal reads backward, keeping equality prices and source corrections.
-/

section

/-! Complete signed controller/proposal reads. Native order and rounding facts
are explicit premises; this module does not model an opaque floating kernel. -/
namespace VerificationKernel.Mechanics.Recovered.JoinedControllerConsumer
open Finset
noncomputable section

theorem denominator_upper (round : ℝ → ℝ) (mono : Monotone round)
    (tie : round (2 + 1 / 2^23) = 2) {e : ℝ}
    (bound : e ≤ 1 + 1 / 2^23) : round (1 + e) ≤ 2 := by
  rw [← tie]
  exact mono (by linarith)

theorem denominator_lower (round : ℝ → ℝ) (mono : Monotone round)
    (tie : round (2 - 1 / 2^24) = 2) {e : ℝ}
    (bound : 1 - 1 / 2^24 ≤ e) : 2 ≤ round (1 + e) := by
  rw [← tie]
  exact mono (by linarith)

theorem gain_above_half (round : ℝ → ℝ) (mono : Monotone round)
    (half : round (1/2) = 1/2) {d : ℝ} (pos : 0 < d) (bound : d ≤ 2) :
    1/2 ≤ round (1/d) := by
  have h : (1:ℝ)/2 ≤ 1/d := (div_le_div_iff₀ (by norm_num) pos).2 (by nlinarith)
  rw [← half]
  exact mono h

theorem gain_below_half (round : ℝ → ℝ) (mono : Monotone round)
    (half : round (1/2) = 1/2) {d : ℝ} (pos : 0 < d) (bound : 2 ≤ d) :
    round (1/d) ≤ 1/2 := by
  have h : (1:ℝ)/d ≤ 1/2 := (div_le_div_iff₀ pos (by norm_num)).2 (by nlinarith)
  rw [← half]
  exact mono h

theorem central_sector {z g : ℝ}
    (positive : 0 ≤ z → 1/2 ≤ g) (negative : z ≤ 0 → g ≤ 1/2) :
    0 ≤ (g-1/2)*z := by
  by_cases hz : 0 ≤ z
  · exact mul_nonneg (sub_nonneg.mpr (positive hz)) hz
  · have hz' : z ≤ 0 := le_of_lt (lt_of_not_ge hz)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (negative hz')) hz'

theorem central_zero {g : ℝ} (positive : (1:ℝ)/2 ≤ g) (negative : g ≤ 1/2) :
    g = 1/2 := le_antisymm negative positive

def contact (delta down up : ℝ) : ℝ :=
  down * max delta 0 + up * max (-delta) 0

def sector (g anchor delta down up : ℝ) : ℝ :=
  (g-anchor)*delta + contact delta down up

theorem anchored_sector_nonneg {g anchor delta down up : ℝ}
    (positive : 0 ≤ delta → anchor-down ≤ g)
    (negative : delta ≤ 0 → g ≤ anchor+up) :
    0 ≤ sector g anchor delta down up := by
  by_cases hd : 0 ≤ delta
  · have hm : -delta ≤ 0 := by linarith
    have hp := mul_nonneg (show 0 ≤ g-anchor+down by linarith [positive hd]) hd
    simp only [sector, contact, max_eq_left hd, max_eq_right hm, mul_zero, add_zero]
    nlinarith
  · have hd' : delta ≤ 0 := le_of_lt (lt_of_not_ge hd)
    have hm : 0 ≤ -delta := by linarith
    have hp := mul_nonneg (show 0 ≤ anchor+up-g by linarith [negative hd']) hm
    simp only [sector, contact, max_eq_right hd', max_eq_left hm, mul_zero, zero_add]
    nlinarith

theorem central_contact (delta : ℝ) : contact delta 0 0 = 0 := by
  simp [contact]

theorem joined_identity (g anchor moment multiplier delta down up : ℝ) :
    g*moment = multiplier*(anchor*delta-contact delta down up) +
      g*(moment-multiplier*delta) + multiplier*sector g anchor delta down up := by
  unfold sector
  ring

def boxLower (lower upper value : ℝ) : ℝ :=
  lower*value - (upper-lower)*max (-value) 0

def boxSlack (g lower upper value : ℝ) : ℝ :=
  (g-lower)*max value 0 + (upper-g)*max (-value) 0

theorem box_identity (g lower upper value : ℝ) :
    g*value = boxLower lower upper value + boxSlack g lower upper value := by
  rw [mul_comm g value, coord_split value g lower upper, coord_support_eq_sub]
  simp only [boxLower, boxSlack]
  ring

theorem box_slack_nonneg {g lower upper value : ℝ}
    (lo : lower ≤ g) (hi : g ≤ upper) : 0 ≤ boxSlack g lower upper value := by
  simpa only [boxSlack, mul_comm] using
    (coord_slack_nonneg (r := value) (x := g) (fun _ => lo) (fun _ => hi))

def joinedLower (_g anchor moment multiplier delta down up lower upper : ℝ) : ℝ :=
  multiplier*(anchor*delta-contact delta down up) +
    boxLower lower upper (moment-multiplier*delta)

theorem joined_slack_identity (g anchor moment multiplier delta down up lower upper : ℝ) :
    g*moment - joinedLower g anchor moment multiplier delta down up lower upper =
      multiplier*sector g anchor delta down up +
        boxSlack g lower upper (moment-multiplier*delta) := by
  have hj := joined_identity g anchor moment multiplier delta down up
  have hb := box_identity g lower upper (moment-multiplier*delta)
  unfold joinedLower
  linarith

theorem joined_lower_valid {g anchor moment multiplier delta down up lower upper : ℝ}
    (nonneg : 0 ≤ multiplier) (graph : 0 ≤ sector g anchor delta down up)
    (lo : lower ≤ g) (hi : g ≤ upper) :
    joinedLower g anchor moment multiplier delta down up lower upper ≤ g*moment := by
  have h := joined_slack_identity g anchor moment multiplier delta down up lower upper
  have hs := mul_nonneg nonneg graph
  have hb := box_slack_nonneg (value := moment-multiplier*delta) lo hi
  linarith

/-- Bound the controller product after subtracting its SAME source argument
from the complete signed moment. The three slacks name every relaxation. -/
theorem prepared_product_slack
    (g anchor moment multiplier delta down up edge remainder cap : ℝ) :
    g*moment - (edge*moment + multiplier*(anchor-edge)*delta +
      remainder*(g-edge) - multiplier*cap) =
      (g-edge)*(moment-multiplier*delta-remainder) +
      multiplier*sector g anchor delta down up +
      multiplier*(cap-contact delta down up) := by
  unfold sector
  ring

/-- Use either paired corner of a proved joint prepared-moment enclosure.
The enclosure must bind moment and argument to one actual source assignment. -/
theorem prepared_product_lower
    {g anchor moment multiplier delta down up edge remainder cap : ℝ}
    (nonneg : 0≤multiplier)
    (graph : 0≤sector g anchor delta down up)
    (corner : 0≤(g-edge)*(moment-multiplier*delta-remainder))
    (width : contact delta down up≤cap) :
    edge*moment + multiplier*(anchor-edge)*delta + remainder*(g-edge) -
      multiplier*cap ≤ g*moment := by
  have identity := prepared_product_slack g anchor moment multiplier delta down up edge remainder cap
  have hs := mul_nonneg nonneg graph
  have hw := mul_nonneg nonneg (sub_nonneg.mpr width)
  linarith

theorem zero_multiplier (g anchor moment delta down up lower upper : ℝ) :
    joinedLower g anchor moment 0 delta down up lower upper = boxLower lower upper moment := by
  simp [joinedLower]

theorem complete_lower {I : Type*} (s : Finset I) (base : ℝ)
    (g anchor moment multiplier delta down up lower upper : I → ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ multiplier i)
    (graph : ∀ i ∈ s, 0 ≤ sector (g i) (anchor i) (delta i) (down i) (up i))
    (lo : ∀ i ∈ s, lower i ≤ g i) (hi : ∀ i ∈ s, g i ≤ upper i) :
    base + ∑ i ∈ s, joinedLower (g i) (anchor i) (moment i) (multiplier i)
      (delta i) (down i) (up i) (lower i) (upper i) ≤ base + ∑ i ∈ s, g i*moment i := by
  exact add_le_add (le_refl base) (Finset.sum_le_sum
    (fun i h => joined_lower_valid (nonneg i h) (graph i h) (lo i h) (hi i h)))

theorem native_complete_read {actual base approximation lower error allowance : ℝ}
    (identity : actual = base + approximation + error)
    (support : lower ≤ base + approximation) (native : -allowance ≤ error) :
    lower-allowance ≤ actual := by linarith

theorem strict_observation {actual lower target : ℝ}
    (support : lower ≤ actual) (condition : target < lower) : target < actual :=
  lt_of_lt_of_le condition support

theorem weak_observation {actual lower target : ℝ}
    (support : lower ≤ actual) (condition : target ≤ lower) : target ≤ actual :=
  condition.trans support

theorem paired_value {value lower upper lowCertificate highCertificate : ℝ}
    (low : lowCertificate ≤ value-lower) (high : highCertificate ≤ upper-value)
    (lowPositive : 0 ≤ lowCertificate) (highPositive : 0 ≤ highCertificate) :
    lower ≤ value ∧ value ≤ upper := by constructor <;> linarith

end
end VerificationKernel.Mechanics.Recovered.JoinedControllerConsumer

end

section

/-! The amended complete read, not four independently frozen suffixes, is
carried backwards. All linear maps may depend on the same original source. -/
namespace VerificationKernel.Mechanics.Recovered.JoinedControllerPullback
noncomputable section

variable {E C : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup C] [Module ℝ C]

/-- Exact one-stage identity. The caller binds d to the native graph sector. -/
theorem step_identity
    (A D R : E →ₗ[ℝ] E) (J : C →ₗ[ℝ] E) (B Z : E →ₗ[ℝ] C)
    (a : E →ₗ[ℝ] ℝ) (d : C →ₗ[ℝ] ℝ)
    (X P next p eP eu : E) (b z b0 z0 eb ez : C) (beta : ℝ)
    (proposal : P = A X + p + eP)
    (offset : b = B P + b0 + eb) (argument : z = Z P + z0 + ez)
    (revision : next = D (X + R P + J b + eu)) :
    let w := a.comp D
    let t := w.comp J
    let v := w.comp R + t.comp B - d.comp Z
    let previous := w + v.comp A
    let betaPrevious := beta + t b0 - d z0 + v p + w eu + t eb - d ez + v eP
    beta + a next = betaPrevious + previous X + d z := by
  dsimp
  rw [revision, offset, argument, proposal]
  simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  ring

/-- Complete finite transition with ONE shared controller response. The maps
and contacts are source-pair dependent; this does not free their assignments.
The native product split uses the new gain and old proposal, not a tangent. -/
theorem joined_finite_stage {U : Type*} [AddCommGroup U] [Module ℝ U]
    (A D R : E →ₗ[ℝ] E) (H : E →ₗ[ℝ] C)
    (G B : C →ₗ[ℝ] U) (V J : U →ₗ[ℝ] E)
    (dx dp dy ep eu : E) (dh eh : C) (dg db eg eb : U)
    (proposal : dp = A dx + ep) (shared : dh = H dp + eh)
    (gain : dg = G dh + eg) (offset : db = B dh + eb)
    (response : dy = D (dx + R dp + V dg + J db + eu)) :
    let K := V.comp G + J.comp B
    let Q := R + K.comp H
    dy = D (dx + Q (A dx)) +
      D (Q ep + K eh + V eg + J eb + eu) := by
  dsimp
  rw [response, gain, offset, shared, proposal]
  simp only [map_add]
  abel

/-- The complete consumer is amended by the SAME hidden contribution before
the proposal is pulled back. This is a dual factorization for any signed row,
including every rival and every protected value row. All factors may depend
on the common source pair; uniform source support is a separate premise. -/
theorem joined_finite_read {U : Type*} [AddCommGroup U] [Module ℝ U]
    (A D R : E →ₗ[ℝ] E) (H : E →ₗ[ℝ] C)
    (G B : C →ₗ[ℝ] U) (V J : U →ₗ[ℝ] E) (a : E →ₗ[ℝ] ℝ)
    (dx dp dy ep eu : E) (dh eh : C) (dg db eg eb : U)
    (proposal : dp = A dx + ep) (shared : dh = H dp + eh)
    (gain : dg = G dh + eg) (offset : db = B dh + eb)
    (response : dy = D (dx + R dp + V dg + J db + eu)) :
    let w := a.comp D
    let q := (w.comp V).comp G + (w.comp J).comp B
    let v := w.comp R + q.comp H
    a dy = (w + v.comp A) dx + v ep + q eh +
      (w.comp V) eg + (w.comp J) eb + w eu := by
  have h := joined_finite_stage A D R H G B V J
    dx dp dy ep eu dh eh dg db eg eb proposal shared gain offset response
  dsimp at h ⊢
  rw [h]
  simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply]
  ring

/-- Absolute source read after substituting the SAME hidden preparation into
the offset. R contains the actual gain; it need not be constant on a source
family. All masks, operators and contacts must be rebound on that source.
This is the existing joined law with no separate gain-variation port. -/
theorem absolute_shared_read {U : Type*} [AddCommGroup U] [Module ℝ U]
    (A D R : E →ₗ[ℝ] E) (H : E →ₗ[ℝ] C)
    (B : C →ₗ[ℝ] U) (J : U →ₗ[ℝ] E) (a : E →ₗ[ℝ] ℝ)
    (x p y ep eu : E) (h eh : C) (b eb : U)
    (proposal : p = A x + ep) (shared : h = H p + eh)
    (offset : b = B h + eb)
    (response : y = D (x + R p + J b + eu)) :
    let w := a.comp D
    let q := (w.comp J).comp B
    let v := w.comp R + q.comp H
    a y = (w + v.comp A) x + v ep + q eh + (w.comp J) eb + w eu := by
  have joined := joined_finite_read A D R H (0 : C →ₗ[ℝ] U) B
    (0 : U →ₗ[ℝ] E) J a x p y ep eu h eh 0 b 0 eb
    proposal shared (by simp) offset (by simpa using response)
  simpa using joined

/-- Fixing proof operators leaves a complete response defect outside D.
The shared product and native contacts remain inside eu. This is the same
joined law, not an assumption that the source's gates or gains stay fixed. -/
theorem joined_corrected_read {U : Type*} [AddCommGroup U] [Module ℝ U]
    (A D R : E →ₗ[ℝ] E) (H : E →ₗ[ℝ] C)
    (G B : C →ₗ[ℝ] U) (V J : U →ₗ[ℝ] E) (a : E →ₗ[ℝ] ℝ)
    (dx dp dy ep eu eta : E) (dh eh : C) (dg db eg eb : U)
    (proposal : dp = A dx + ep) (shared : dh = H dp + eh)
    (gain : dg = G dh + eg) (offset : db = B dh + eb)
    (response : dy = D (dx + R dp + V dg + J db + eu) + eta) :
    let w := a.comp D
    let q := (w.comp V).comp G + (w.comp J).comp B
    let v := w.comp R + q.comp H
    a dy = (w + v.comp A) dx + v ep + q eh +
      (w.comp V) eg + (w.comp J) eb + w eu + a eta := by
  have h := joined_finite_read A D R H G B V J a
    dx dp (dy-eta) ep eu dh eh dg db eg eb proposal shared gain offset
    (by rw [response]; abel)
  dsimp at h ⊢
  rw [map_sub] at h
  linarith only [h]

/-- Cancel the combined controller read, not independently bounded gain and
offset contributions. Other consumers and source contacts keep their contracts. -/
theorem joint_controller_null_read {U : Type*} [AddCommGroup U] [Module ℝ U]
    (D R : E →ₗ[ℝ] E) (G B : C →ₗ[ℝ] U) (V J : U →ₗ[ℝ] E)
    (a : E →ₗ[ℝ] ℝ) (dx dp dy eu : E) (dh : C) (dg db eg eb : U)
    (gain : dg = G dh + eg) (offset : db = B dh + eb)
    (response : dy = D (dx + R dp + V dg + J db + eu))
    (annihilates : (a.comp D).comp (V.comp G + J.comp B) = 0) :
    a dy = a (D (dx + R dp + V eg + J eb + eu)) := by
  have h := congrArg (fun f : C →ₗ[ℝ] ℝ => f dh) annihilates
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
    LinearMap.zero_apply] at h
  rw [response, gain, offset]
  simp only [map_add]
  linarith


variable {I : Type*} [Fintype I]

/-- A complete channel contraction, as a linear functional. -/
def row (d : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ i, d i * z i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem graph_read_eq (multiplier gain argument : I → ℝ) :
    row (fun i => multiplier i * (gain i - 1/2)) argument =
      ∑ i, multiplier i * ((gain i - 1/2) * argument i) := by
  simp only [row, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem graph_read_nonneg {multiplier gain argument : I → ℝ}
    (hl : ∀ i, 0 ≤ multiplier i)
    (hg : ∀ i, 0 ≤ (gain i - 1/2) * argument i) :
    0 ≤ row (fun i => multiplier i * (gain i - 1/2)) argument := by
  rw [graph_read_eq]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hl i) (hg i))

/-- No inequality is discarded until the complete recurrence is assembled. -/
theorem telescope (potential slack : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, potential (i+1) = potential i + slack i) :
    potential n = potential 0 + ∑ i ∈ Finset.range n, slack i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [step n (Nat.lt_succ_self n),
        ih (fun i hi => step i (Nat.lt_succ_of_lt hi)), Finset.sum_range_succ]
      ring

theorem complete_lower (potential slack : ℕ → ℝ) (n : ℕ) (lower : ℝ)
    (step : ∀ i < n, potential (i+1) = potential i + slack i)
    (positive : ∀ i < n, 0 ≤ slack i) (baseline : lower ≤ potential 0) :
    lower ≤ potential n := by
  rw [telescope potential slack n step]
  have h : 0 ≤ ∑ i ∈ Finset.range n, slack i :=
    Finset.sum_nonneg (fun i hi => positive i (Finset.mem_range.mp hi))
  linarith

/-- A uniform source implication retains the source in every premise. -/
theorem uniform_source_lower {X : Type*} (domain : Set X)
    (potential slack : X → ℕ → ℝ) (n : ℕ) (lower : ℝ)
    (step : ∀ x ∈ domain, ∀ i < n,
      potential x (i+1) = potential x i + slack x i)
    (positive : ∀ x ∈ domain, ∀ i < n, 0 ≤ slack x i)
    (baseline : ∀ x ∈ domain, lower ≤ potential x 0) :
    ∀ x ∈ domain, lower ≤ potential x n := by
  intro x hx
  exact complete_lower (potential x) (slack x) n lower
    (step x hx) (positive x hx) (baseline x hx)

/-- Index the actual roster by order; no numerical token ordering is assumed. -/
theorem ordered_rival_condition {R : Type*} [LinearOrder R]
    (score : R → ℝ) (eligible : Finset R) (winner : R)
    (present : winner ∈ eligible)
    (before : ∀ r ∈ eligible, r < winner → score r < score winner)
    (after : ∀ r ∈ eligible, winner < r → score r ≤ score winner) :
    firstMax score eligible = some winner := by
  cases h : firstMax score eligible with
  | none =>
      have he := firstMax_eq_none_iff.mp h
      rw [he] at present
      exact (Finset.notMem_empty winner present).elim
  | some selected =>
      obtain ⟨hs, hm, ht⟩ := firstMax_spec h
      have eq : selected = winner := by
        rcases lt_trichotomy selected winner with hlt | heq | hgt
        · exact False.elim ((not_lt_of_ge (hm winner present)) (before selected hs hlt))
        · exact heq
        · have scores : score selected = score winner :=
            le_antisymm (after selected hs hgt) (hm winner present)
          have order := ht winner present scores.symm
          exact False.elim ((not_le_of_gt hgt) order)
      exact congrArg some eq

end
end VerificationKernel.Mechanics.Recovered.JoinedControllerPullback

end

section

/-!
## Free equality prices and complete pivot conditions (JU/JD)

An equality price is any real number. The signs required for inequality
multipliers are not removed. These sufficient conditions retain all complete
consumer terms; their source guards still require source-specific proofs.
-/

namespace VerificationKernel.Mechanics.Recovered.JoinedEqualityPrice

open Finset JoinedControllerConsumer

theorem free_price_identity {I : Type*} (s : Finset I)
    (q g h : I → ℝ) (b0 b1 price : ℝ)
    (shared : b1-b0 = -(∑ i ∈ s, g i*h i)) :
    b0+(∑ i ∈ s, q i*h i) =
      (b0+price*(b1-b0)) + ∑ i ∈ s, (q i+price*g i)*h i := by
  have expand : (∑ i ∈ s, (q i+price*g i)*h i) =
      (∑ i ∈ s, q i*h i) + price*(∑ i ∈ s, g i*h i) := by
    simp only [add_mul, mul_assoc, sum_add_distrib, mul_sum]
  rw [expand, shared]
  ring

theorem free_price_lower {I : Type*} (s : Finset I)
    (q g h upper : I → ℝ) (b0 b1 price : ℝ)
    (shared : b1-b0 = -(∑ i ∈ s, g i*h i))
    (lo : ∀ i ∈ s, 0 ≤ h i) (hi : ∀ i ∈ s, h i ≤ upper i) :
    (b0+price*(b1-b0)) +
        (∑ i ∈ s, boxLower 0 (upper i) (q i+price*g i)) ≤
      b0+∑ i ∈ s, q i*h i := by
  rw [free_price_identity s q g h b0 b1 price shared]
  apply add_le_add (le_refl _)
  apply sum_le_sum
  intro i hi'
  have identity := box_identity (h i) 0 (upper i) (q i+price*g i)
  have nonnegative := box_slack_nonneg (value := q i+price*g i) (lo i hi') (hi i hi')
  nlinarith

/-- This clears one actual pivot. The sign choice must make s*gi positive. -/
theorem two_response_pivot (F b0 b1 qi qj gi gj hi hj s : ℝ)
    (source : F = b0+qi*hi+qj*hj)
    (shared : b1-b0 = -(gi*hi+gj*hj)) :
    (s*gi)*F = ((s*gi)*b0-s*qi*(b1-b0)) + s*(qj*gi-qi*gj)*hj := by
  rw [source, shared]
  ring

/-- Two corners suffice on a one-dimensional remaining response interval. -/
theorem pivot_weak {F D N d h upper target : ℝ}
    (positive : 0 < D) (lo : 0 ≤ h) (hi : h ≤ upper)
    (identity : D*F = N+d*h)
    (corner0 : target*D ≤ N) (corner1 : target*D ≤ N+d*upper) : target ≤ F := by
  have support := (DirectSourceResidual.signed_price d 0 h upper lo hi).1
  rw [mul_zero] at support
  have corners : target*D-N ≤ min 0 (d*upper) := le_min (by linarith) (by linarith)
  apply (mul_le_mul_iff_right₀ positive).mp
  linarith only [corners.trans support, identity]

theorem pivot_strict {F D N d h upper target : ℝ}
    (positive : 0 < D) (lo : 0 ≤ h) (hi : h ≤ upper)
    (identity : D*F = N+d*h)
    (corner0 : target*D < N) (corner1 : target*D < N+d*upper) : target < F := by
  have support := (DirectSourceResidual.signed_price d 0 h upper lo hi).1
  rw [mul_zero] at support
  have corners : target*D-N < min 0 (d*upper) := lt_min (by linarith) (by linarith)
  apply (mul_lt_mul_iff_right₀ positive).mp
  linarith only [corners.trans_le support, identity]

/-- A shared complete correction retains coefficient one before pivot scaling. -/
theorem unchanged_correction (B C correction D s qi : ℝ) :
    D*(B+correction)-s*qi*((C+correction)-(B+correction)) =
      (D*B-s*qi*(C-B))+D*correction := by ring

theorem pivot_with_complete_correction {F D N d h upper target correction lower : ℝ}
    (positive : 0 < D) (lo : 0 ≤ h) (hi : h ≤ upper)
    (identity : D*F = N+D*correction+d*h) (support : lower ≤ correction)
    (corner0 : target*D ≤ N+D*lower)
    (corner1 : target*D ≤ N+D*lower+d*upper) : target ≤ F := by
  have term := mul_le_mul_of_nonneg_left support positive.le
  exact pivot_weak positive lo hi identity (by linarith) (by linarith)

end VerificationKernel.Mechanics.Recovered.JoinedEqualityPrice

end

section

/-!
## A fixed complete proof read with the whole source correction (FS)

Fixed proof operators do not fix the actual source's gates or gains. Every
operation defect remains a function of that same original source. A DAG can
use its live frontier as the state here; shared suppliers must first have
their complete read merged. No discrepancy is inferred by output subtraction.
-/

namespace VerificationKernel.Mechanics.Recovered.JoinedFixedRead

open Finset JoinedControllerConsumer

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Exact expansion through any number of fixed proof operators. -/
theorem complete_expansion (n : ℕ) (state bias defect : ℕ → E)
    (operator : ℕ → E →ₗ[ℝ] E) (read : ℕ → E →ₗ[ℝ] ℝ)
    (source : ∀ i < n, state (i+1) = operator i (state i)+bias i+defect i)
    (pullback : ∀ i < n, read i = (read (i+1)).comp (operator i)) :
    read n (state n) = read 0 (state 0) +
      (∑ i ∈ range n, read (i+1) (bias i)) +
      ∑ i ∈ range n, read (i+1) (defect i) := by
  have step : ∀ i < n, read (i+1) (state (i+1)) = read i (state i) +
      (read (i+1) (bias i)+read (i+1) (defect i)) := by
    intro i hi
    rw [source i hi, map_add, map_add, pullback i hi]
    simp only [LinearMap.comp_apply]
    ring
  have total := JoinedControllerPullback.telescope
    (fun i => read i (state i))
    (fun i => read (i+1) (bias i)+read (i+1) (defect i)) n step
  simpa only [sum_add_distrib, add_assoc] using total

/-- Gain variation stays coupled to the actual proposal, including its contact. -/
theorem gain_defect (gain reference proposal contact : ℝ) :
    gain*proposal+contact = reference*proposal+((gain-reference)*proposal+contact) := by
  ring

/-- The actuator defect and proposal interaction use ONE gain change.
The proposal moment is taken over the complete signed channel first. -/
theorem joined_gain_defect (moment change gain slope argument : ℝ) :
    moment*(gain-slope*argument)+gain*change =
      gain*(moment+change)-slope*moment*argument := by ring

/-- Two certified endpoint reads suffice for the remaining proposal moment.
The endpoint certificates may use the SAME gain/argument source constraints;
neither endpoint need be source-attained. -/
theorem joined_gain_defect_lower (moment proposal gain slope argument lower upper target : ℝ)
    (lo : lower ≤ proposal) (hi : proposal ≤ upper)
    (left : target ≤ gain*lower-slope*moment*argument)
    (right : target ≤ gain*upper-slope*moment*argument) :
    target ≤ moment*(gain-slope*argument)+gain*(proposal-moment) := by
  rw [joined_gain_defect]
  by_cases positive : 0 ≤ gain
  · have h := mul_le_mul_of_nonneg_left lo positive
    nlinarith only [left, h]
  · have h := mul_le_mul_of_nonpos_left hi (le_of_not_ge positive)
    nlinarith only [right, h]

def responseDefect (selector : Bool) (argument : ℝ) : ℝ :=
  max argument 0 - if selector then argument else 0

theorem response_defect_false (argument : ℝ) :
    responseDefect false argument = max argument 0 := by simp [responseDefect]

theorem response_defect_true (argument : ℝ) :
    responseDefect true argument = max (-argument) 0 := by
  change max argument 0 - argument = max (-argument) 0
  have parts : max argument 0 - max (-argument) 0 = argument := posPart_sub_negPart argument
  linarith only [parts]

theorem response_defect_nonneg (selector : Bool) (argument : ℝ) :
    0 ≤ responseDefect selector argument := by
  cases selector
  · rw [response_defect_false]; exact le_max_right _ _
  · rw [response_defect_true]; exact le_max_right _ _

/-- These are scalar interval bounds; no independent joint attainment follows. -/
theorem response_defect_false_range {argument lower upper : ℝ}
    (lo : lower ≤ argument) (hi : argument ≤ upper) :
    max lower 0 ≤ responseDefect false argument ∧
      responseDefect false argument ≤ max upper 0 := by
  rw [response_defect_false]
  exact ⟨max_le_max lo le_rfl, max_le_max hi le_rfl⟩

theorem response_defect_true_range {argument lower upper : ℝ}
    (lo : lower ≤ argument) (hi : argument ≤ upper) :
    max (-upper) 0 ≤ responseDefect true argument ∧
      responseDefect true argument ≤ max (-lower) 0 := by
  rw [response_defect_true]
  exact ⟨max_le_max (neg_le_neg hi) le_rfl, max_le_max (neg_le_neg lo) le_rfl⟩

/-- Reuse the owned signed box support; its slack is retained explicitly. -/
theorem bank_slack_identity {I : Type*} (s : Finset I)
    (value lower upper coefficient : I → ℝ) :
    (∑ i ∈ s, value i*coefficient i) =
      (∑ i ∈ s, boxLower (lower i) (upper i) (coefficient i)) +
      ∑ i ∈ s, boxSlack (value i) (lower i) (upper i) (coefficient i) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => box_identity _ _ _ _

theorem bank_lower {I : Type*} (s : Finset I)
    (value lower upper coefficient : I → ℝ)
    (lo : ∀ i ∈ s, lower i ≤ value i) (hi : ∀ i ∈ s, value i ≤ upper i) :
    (∑ i ∈ s, boxLower (lower i) (upper i) (coefficient i)) ≤
      ∑ i ∈ s, value i*coefficient i := by
  rw [bank_slack_identity s value lower upper coefficient]
  have h : 0 ≤ ∑ i ∈ s, boxSlack (value i) (lower i) (upper i) (coefficient i) :=
    sum_nonneg fun i hi' => box_slack_nonneg (lo i hi') (hi i hi')
  linarith

/-- A remainder must be COMPLETE before its support can certify the full read. -/
theorem complete_source_lower {S : Type*} (domain : Set S)
    (actual base correction baseline allowance : S → ℝ)
    (identity : ∀ x ∈ domain, actual x = base x+correction x)
    (baseSupport : ∀ x ∈ domain, baseline x ≤ base x)
    (correctionSupport : ∀ x ∈ domain, -allowance x ≤ correction x) :
    ∀ x ∈ domain, baseline x-allowance x ≤ actual x := by
  intro x hx
  have h := identity x hx
  have hb := baseSupport x hx
  have hc := correctionSupport x hx
  linarith

/-- Native contacts are one explicit part of the complete correction. -/
theorem correction_native_split {actual base response native lower allowance : ℝ}
    (identity : actual = base+response+native)
    (support : lower ≤ base+response) (contact : -allowance ≤ native) :
    lower-allowance ≤ actual :=
  native_complete_read identity support contact

end
end VerificationKernel.Mechanics.Recovered.JoinedFixedRead

end
