import VerificationKernel.Kernel.Consumer.NativeRegion.SoundBandCore

/-! Mode fidelity on rectifiers and weighted chains, stage seam joins, and rectifier chord bounds. -/

section
namespace VerificationKernel.Mechanics.Recovered.SoundBand
open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-! Mode fidelity on the rectifier and weighted chains. -/

/-! `rectifierModes` and `rectifierModes_next` are defined upstream in `SoundBandCore` alongside `switch_injection_le`. -/

/-- **The rectifier's mode-fidelity step:** (i) within one mode the deviation is exact (`certified_active`, `certified_inactive`), (ii) against the ideal's frozen mode the remainder is at most `|z - i|` (`gate_injection_le`), and (iii) against slope `1/2` it is at most `|z - i| / 2` (`switch_remainder`). -/
theorem rectifier_mode_step (z i : ℝ) :
    (rectifierModes.selector z = rectifierModes.selector i →
      max z 0 - max i 0 = cond (rectifierModes.selector i) 1 0 * (z - i)) ∧
    |(max z 0 - max i 0) - cond (rectifierModes.selector i) 1 0 * (z - i)| ≤ |z - i| ∧
    |(max z 0 - max i 0) - (1 / 2) * (z - i)| ≤ (1 / 2) * |z - i| := by
  have sel : ∀ x : ℝ, rectifierModes.selector x = decide (0 < x) := fun _ => rfl
  refine ⟨fun hsel => ?_, ?_, switch_remainder z i⟩
  · rw [sel, sel] at hsel
    by_cases hi : 0 < i
    · have hz : 0 < z := by
        rw [decide_eq_true hi] at hsel
        exact of_decide_eq_true hsel
      rw [sel, decide_eq_true hi, cond_true]
      exact certified_active hz hi
    · have hz : ¬ 0 < z := by
        rw [decide_eq_false hi] at hsel
        exact of_decide_eq_false hsel
      rw [sel, decide_eq_false hi, cond_false]
      exact certified_inactive (not_lt.1 hz) (not_lt.1 hi)
  · -- the mode law's one-sided charge: the jump at the realized state, the ideal mode's own remainder zero
    have hr : ‖rectifierModes.step (rectifierModes.selector i) z () -
        rectifierModes.step (rectifierModes.selector i) i () -
          AddMonoidHom.mulLeft (cond (rectifierModes.selector i) (1 : ℝ) 0) (z - i)‖ ≤ 0 := by
      have hm : ∀ m : Bool, cond m z 0 - cond m i 0 - cond m (1 : ℝ) 0 * (z - i) = 0 := by
        intro m
        cases m <;> simp
      show ‖cond (rectifierModes.selector i) z 0 - cond (rectifierModes.selector i) i 0 -
        cond (rectifierModes.selector i) (1 : ℝ) 0 * (z - i)‖ ≤ 0
      rw [hm, norm_zero]
    have h := gate_injection_le rectifierModes
      (AddMonoidHom.mulLeft (cond (rectifierModes.selector i) (1 : ℝ) 0)) i z () (rectifier_jump_le i z) hr
    rw [rectifierModes_next, rectifierModes_next, Real.norm_eq_abs, add_zero] at h
    exact h

/-- **Frozen-mode remainder as response defect** (`JoinedFixedRead.responseDefect`): against the ideal's mode, the deviation remainder equals the response defect at the realized pre-activation, while the ideal's own defect vanishes. -/
theorem frozen_mode_remainder (z i : ℝ) :
    (max z 0 - max i 0) - cond (rectifierModes.selector i) 1 0 * (z - i) =
        JoinedFixedRead.responseDefect (rectifierModes.selector i) z ∧
      JoinedFixedRead.responseDefect (rectifierModes.selector i) i = 0 := by
  have sel : rectifierModes.selector i = decide (0 < i) := rfl
  rw [sel]
  by_cases hi : 0 < i
  · rw [decide_eq_true hi, cond_true, JoinedFixedRead.response_defect_true,
      JoinedFixedRead.response_defect_true, max_eq_left hi.le, max_eq_right (by linarith : -i ≤ 0)]
    refine ⟨?_, rfl⟩
    rcases le_total 0 z with hz | hz
    · rw [max_eq_left hz, max_eq_right (by linarith : -z ≤ 0)]
      ring
    · rw [max_eq_right hz, max_eq_left (by linarith : 0 ≤ -z)]
      ring
  · rw [decide_eq_false hi, cond_false, JoinedFixedRead.response_defect_false,
      JoinedFixedRead.response_defect_false, max_eq_right (not_lt.1 hi)]
    exact ⟨by ring, rfl⟩

/-- **Derived rectifier gate criterion:** the sign read has no gate on the closed ball of radius `B` about `i` if and only if `B < |i|`, so an element switches precisely when its band reaches its margin. -/
theorem rectifier_noGate_iff (i W : ℝ) :
    NoGateOn rectifierModes.selector i (Metric.closedBall i W) ↔
      (0 < i → W < i) ∧ (i ≤ 0 → W ≤ -i) := by
  have sel : ∀ x : ℝ, rectifierModes.selector x = decide (0 < x) := fun _ => rfl
  unfold NoGateOn
  constructor
  · intro h
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · by_contra hW
      have hq : i - W ∈ Metric.closedBall i W := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith
      have e := h _ hq
      rw [sel, sel, decide_eq_true hi, decide_eq_false (not_lt.2 (by linarith : i - W ≤ 0))] at e
      exact absurd e (by decide)
    · by_contra hW
      have hq : i + W ∈ Metric.closedBall i W := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith
      have e := h _ hq
      rw [sel, sel, decide_eq_false (not_lt.2 hi), decide_eq_true (by linarith : 0 < i + W)] at e
      exact absurd e (by decide)
  · rintro ⟨h1, h2⟩ q hq
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hq
    rw [sel, sel]
    by_cases hi : 0 < i
    · rw [decide_eq_true hi, decide_eq_true (by linarith [h1 hi, hq.1] : 0 < q)]
    · rw [decide_eq_false hi,
        decide_eq_false (not_lt.2 (by linarith [h2 (not_lt.1 hi), hq.2] : q ≤ 0))]

namespace WeightedChain

variable {S₁ S₂ E M O₁ O₂ P : Type*} [PseudoMetricSpace P] {A : ModeSystem S₁ E M}
  {B : ModeSystem S₂ E M} {out₁ : S₁ → E → O₁} {out₂ : S₂ → E → O₂} {obs₁ : S₁ → P}
  {obs₂ : S₂ → P}

/-- **The weighted chain as the defect half of the unified object**: a weighted chain between
the transducers of two mode systems whose selectors one read takes from the observation. -/
def toModeFidelity (C : WeightedChain (A.toTransducer out₁ obs₁) (B.toTransducer out₂ obs₂))
    (read : P → M) (hA : ∀ s, A.selector s = read (obs₁ s))
    (hB : ∀ t, B.selector t = read (obs₂ t)) : ModeFidelity A B out₁ out₂ obs₁ obs₂ where
  toDefectSimulation := C.toDefectSimulation
  read := read
  read_ideal := hA
  read_real := hB

/-- **End-of-word mode agreement on a weighted chain:** the realized mode matches the ideal trajectory's whenever the read has no gate on the chain's band (`ModeFidelity.mode_agreement` via `band_eq_sum`). -/
theorem chain_mode_agreement
    (C : WeightedChain (A.toTransducer out₁ obs₁) (B.toTransducer out₂ obs₂)) (read : P → M)
    (hA : ∀ s, A.selector s = read (obs₁ s)) (hB : ∀ t, B.selector t = read (obs₂ t))
    (w : List E) {t : S₂} (ht : C.Inv t)
    (nogate : NoGateOn read (obs₁ (A.run (C.embed t) w))
      (Metric.closedBall (obs₁ (A.run (C.embed t) w)) ((w.map C.defect).sum))) :
    B.selector (B.run t w) = A.selector (A.run (C.embed t) w) := by
  rw [← C.band_eq_sum w] at nogate
  exact (C.toModeFidelity read hA hB).mode_agreement w ht nogate

end WeightedChain

/-! Joins between the fidelity law, the switch term, and the upstream stage-transducer roots. -/

/-! `stageTransducer`, `stageTransducer_run`, `stage_mixedObs`, and `stage_step` live upstream in `FiniteTransport`. -/

/-- **The fan over the stage word is a sum over stages**: each stage's charge times the
sensitivity of the stages after it. -/
theorem fan_range' (d : ℕ → ℝ) (sens : List ℕ → ℝ) (m j : ℕ) :
    fan d sens (List.range' m j) =
      ∑ i ∈ Finset.range j, d (m + i) * sens (List.range' (m + i + 1) (j - i - 1)) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
      rw [List.range'_succ, fan_cons, ih (m + 1), Finset.sum_range_succ', add_comm (d m * _)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show m + 1 + i = m + (i + 1) by omega, show j + 1 - (i + 1) - 1 = j - i - 1 by omega]

/-- **Norm bound on the reference fan:** any termwise bounds on the carried injections of `reference_deviation_fan` sum to bound the realized deviation norm (`Transducer.fidelity_along` at `stageTransducer`). -/
theorem reference_fan_norm_le {α : Type*} [SeminormedAddCommGroup α] (f : ℕ → α → α)
    (g : ℕ → α →+ α) (n : ℕ) (c : ℕ → ℝ)
    (hc : ∀ k < n,
      ‖flow (fun k => g k) n (k + 1) (g k (flow f k 0 0) - f k (flow f k 0 0))‖ ≤ c k) :
    ‖flow f n 0 0‖ ≤ ∑ k ∈ Finset.range n, c k := by
  have hz : flow (fun k => g k) n 0 (0 : α) = 0 := by
    have e := flow_map_sub g n 0 (0 : α) 0
    simp only [sub_self] at e
    exact e
  have law := (stageTransducer fun k => (g k : α → α)).fidelity_along (stageTransducer f) id 0
    (List.range n) c rfl fun k hk => by
      rw [(stage_step f (fun k => (g k : α → α)) hk 0).1,
        (stage_step f (fun k => (g k : α → α)) hk 0).2, dist_eq_norm, ← flow_map_sub]
      exact hc k (by simpa using hk)
  have e1 : (stageTransducer fun k => (g k : α → α)).obs
      ((stageTransducer fun k => (g k : α → α)).run (id 0) (List.range n)) = 0 :=
    (stageTransducer_run_range _ n 0).trans hz
  have e2 : (stageTransducer f).obs ((stageTransducer f).run 0 (List.range n)) = flow f n 0 0 :=
    stageTransducer_run_range f n 0
  rw [e1, e2, List.length_range, dist_zero_left] at law
  exact law

/-- In a normed deviation space, the distance bound `reference_fan_norm_le` also follows directly by taking the norm of `reference_deviation_fan`. -/
example {α : Type*} [SeminormedAddCommGroup α] (f : ℕ → α → α) (g : ℕ → α →+ α) (n : ℕ) (c : ℕ → ℝ)
    (hc : ∀ k < n,
      ‖flow (fun k => g k) n (k + 1) (g k (flow f k 0 0) - f k (flow f k 0 0))‖ ≤ c k) :
    ‖flow f n 0 0‖ ≤ ∑ k ∈ Finset.range n, c k := by
  rw [reference_deviation_fan f g n, norm_neg]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hc k (Finset.mem_range.1 hk))

/-- **The exact reference fan, term by term, inside the bounded one** (B4). -/
theorem reference_fan_le {α : Type*} [SeminormedAddCommGroup α] (f : ℕ → α → α) (g : ℕ → α →+ α)
    (n : ℕ) (s r d : ℕ → ℝ) (hs0 : ∀ k, 0 ≤ s k)
    (hs : ∀ k < n, ∀ y, ‖flow (fun k => g k) n (k + 1) y‖ ≤ s k * ‖y‖)
    (hinj : ∀ k < n, ‖g k (flow f k 0 0) - f k (flow f k 0 0)‖ ≤ r k + d k) :
    (∀ k < n, ‖flow (fun k => g k) n (k + 1) (g k (flow f k 0 0) - f k (flow f k 0 0))‖ ≤
        (r k + d k) * s k) ∧
      ‖flow f n 0 0‖ ≤ ∑ k ∈ Finset.range n, (r k + d k) * s k := by
  have term : ∀ k < n, ‖flow (fun k => g k) n (k + 1) (g k (flow f k 0 0) - f k (flow f k 0 0))‖ ≤
      (r k + d k) * s k := fun k hk =>
    (hs k hk _).trans ((mul_le_mul_of_nonneg_left (hinj k hk) (hs0 k)).trans_eq (mul_comm _ _))
  exact ⟨term, reference_fan_norm_le f g n (fun k => (r k + d k) * s k) term⟩

/-- **Stage-word bound as dialect fan plus remainder fan:** taking each stage's sensitivity as the reference suffix bound over the remaining stages bounds the realized deviation by `DefectReference.band_split`'s right-hand side. -/
theorem reference_fan_le_band {α : Type*} [SeminormedAddCommGroup α] (f : ℕ → α → α)
    (g : ℕ → α →+ α) (n : ℕ) (sens : List ℕ → ℝ) (r d : ℕ → ℝ) (hs0 : ∀ v, 0 ≤ sens v)
    (hs : ∀ k < n, ∀ y,
      ‖flow (fun k => g k) n (k + 1) y‖ ≤ sens (List.range' (k + 1) (n - k - 1)) * ‖y‖)
    (hinj : ∀ k < n, ‖g k (flow f k 0 0) - f k (flow f k 0 0)‖ ≤ r k + d k) :
    ‖flow f n 0 0‖ ≤ fan d sens (List.range n) + fan r sens (List.range n) := by
  have h := (reference_fan_le f g n (fun k => sens (List.range' (k + 1) (n - k - 1))) r d
    (fun _ => hs0 _) hs hinj).2
  rw [List.range_eq_range', fan_range', fan_range', ← Finset.sum_add_distrib]
  refine h.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  simp only [zero_add]
  ring

/-- The B4 bridge inhabited: unit stages adding one per stage against the identity reference. -/
example (n : ℕ) : ‖flow (fun _ (y : ℝ) => y + 1) n 0 0‖ ≤
    ∑ _k ∈ Finset.range n, ((0 : ℝ) + 1) * 1 := by
  have hid : ∀ m j (y : ℝ),
      stageRun (fun _ => ((AddMonoidHom.id ℝ : ℝ →+ ℝ) : ℝ → ℝ)) m j y = y := by
    intro m j y
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  refine (reference_fan_le (fun _ (y : ℝ) => y + 1) (fun _ => AddMonoidHom.id ℝ) n
    (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => zero_le_one) (fun _ _ y => ?_)
    (fun _ _ => ?_)).2
  · rw [flow, hid, one_mul]
  · simp

/-- **The fan of a read about a reference, indexed by stage and element.** -/
theorem reference_read_fan {α ι : Type*} [AddCommGroup α] (C : Finset ι) (f : ℕ → α → α)
    (g : ℕ → α →+ α) (n : ℕ) (read : α →+ ℝ) (coord : ι → α →+ ℝ) (row δ : ℕ → ι → ℝ)
    (hrow : ∀ k < n, ∀ y, read (flow (fun k => g k) n (k + 1) y) = ∑ i ∈ C, row k i * coord i y)
    (hδ : ∀ k < n, ∀ i ∈ C, |coord i (g k (flow f k 0 0) - f k (flow f k 0 0))| ≤ δ k i) :
    read (flow f n 0 0) = -∑ k ∈ Finset.range n, ∑ i ∈ C,
        row k i * coord i (g k (flow f k 0 0) - f k (flow f k 0 0)) ∧
      |read (flow f n 0 0)| ≤ ∑ k ∈ Finset.range n, ∑ i ∈ C, |row k i| * δ k i := by
  have h : read (flow f n 0 0) = -∑ k ∈ Finset.range n, ∑ i ∈ C,
      row k i * coord i (g k (flow f k 0 0) - f k (flow f k 0 0)) := by
    have e := congrArg read (reference_deviation_fan f g n)
    rw [map_neg, map_sum] at e
    rw [e]
    congr 1
    exact Finset.sum_congr rfl fun k hk => hrow k (Finset.mem_range.1 hk) _
  refine ⟨h, ?_⟩
  rw [h, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hw := weighted_store_defect C (fun i => |row k i|) (δ k)
    (fun i => coord i (g k (flow f k 0 0) - f k (flow f k 0 0))) (fun _ => 0) (fun i _ => abs_nonneg _)
    (fun i hi => by rw [sub_zero]; exact hδ k (Finset.mem_range.1 hk) i hi)
  refine (Finset.sum_le_sum fun i _ => ?_).trans hw
  show |row k i * coord i (g k (flow f k 0 0) - f k (flow f k 0 0))| ≤
    |row k i| * |coord i (g k (flow f k 0 0) - f k (flow f k 0 0)) - 0|
  rw [abs_mul, sub_zero]

/-- The chord of slope `1/2` through the rectifier's value at `i`: a reference on the rectifier's
states. -/
noncomputable def halfChord (i : ℝ) : Transducer ℝ Unit Unit ℝ where
  step := fun z _ => max i 0 + (1 / 2) * (z - i)
  out := fun _ _ => ()
  obs := id

/-- The chord contracts displacements by half per event. -/
theorem halfChord_run_sub (i : ℝ) (v : List Unit) (x y : ℝ) :
    (halfChord i).run x v - (halfChord i).run y v = (1 / 2) ^ v.length * (x - y) := by
  induction v generalizing x y with
  | nil => simp
  | cons e v ih =>
      rw [Transducer.run_cons, Transducer.run_cons, ih, List.length_cons, pow_succ]
      show (1 / 2 : ℝ) ^ v.length * ((max i 0 + 1 / 2 * (x - i)) - (max i 0 + 1 / 2 * (y - i))) = _
      ring

/-- The rectifier as a transducer observed by its value. -/
noncomputable abbrev rectifierT : Transducer ℝ Unit Unit ℝ :=
  rectifierModes.toTransducer (fun _ _ => ()) id

/-- **Rectifier chord instance of `DefectReference`:** for any bounded-defect simulation of the rectifier whose reachable read-back states stay within `r` of `i`, the slope-`1/2` chord through `max i 0` is a reference with remainder at most `r / 2` and halving sensitivity. -/
noncomputable def rectifierChord {S₂ O₂ : Type*} {R : Transducer S₂ Unit O₂ ℝ}
    (D : DefectSimulation rectifierT R) (i r : ℝ) (hdisp : ∀ x y, D.disp x y = |x - y|)
    (hr : ∀ t, D.Inv t → |D.embed t - i| ≤ r) : DefectReference D (halfChord i) where
  Dom := fun _ => True
  sens := fun v => (1 / 2) ^ v.length
  rem := fun _ => (1 / 2) * r
  obs_eq := fun _ => rfl
  disp_triangle := fun x y z => by
    rw [hdisp, hdisp, hdisp]
    exact abs_sub_le x y z
  rem_step := fun t e ht => by
    rw [hdisp]
    have hn : rectifierT.step (D.embed t) e = max (D.embed t) 0 := rectifierModes_next _
    show |max i 0 + 1 / 2 * (D.embed t - i) - rectifierT.step (D.embed t) e| ≤ 1 / 2 * r
    rw [hn]
    calc |max i 0 + 1 / 2 * (D.embed t - i) - max (D.embed t) 0|
        = |(max (D.embed t) 0 - max i 0) - 1 / 2 * (D.embed t - i)| := by
          rw [← abs_neg]
          congr 1
          ring
      _ ≤ 1 / 2 * |D.embed t - i| := switch_remainder (D.embed t) i
      _ ≤ 1 / 2 * r := mul_le_mul_of_nonneg_left (hr t ht) (by norm_num)
  dom_ref := fun _ _ _ => trivial
  dom_real := fun _ _ _ => trivial
  sens_nonneg := fun _ => pow_nonneg (by norm_num) _
  sens_lip := fun v x y _ _ => by
    rw [hdisp, Real.dist_eq]
    have hp : (0 : ℝ) ≤ (1 / 2) ^ v.length := pow_nonneg (by norm_num) _
    calc |(halfChord i).obs ((halfChord i).run x v) - (halfChord i).obs ((halfChord i).run y v)|
        = (1 / 2) ^ v.length * |x - y| := by
          show |(halfChord i).run x v - (halfChord i).run y v| = _
          rw [halfChord_run_sub, abs_mul, abs_of_nonneg hp]
      _ ≤ (1 / 2) ^ v.length * |x - y| := le_rfl

/-- The rectifier is `1`-Lipschitz along every word. -/
theorem rectifierT_run_lip (v : List Unit) (x y : ℝ) :
    |rectifierT.run x v - rectifierT.run y v| ≤ |x - y| := by
  induction v generalizing x y with
  | nil => simp
  | cons e v ih =>
      cases e
      rw [Transducer.run_cons, Transducer.run_cons]
      refine (ih _ _).trans ?_
      show |rectifierModes.next x () - rectifierModes.next y ()| ≤ |x - y|
      rw [rectifierModes_next, rectifierModes_next]
      exact abs_max_sub_max_le_abs x y 0

/-- The rectifier is the identity on a nonnegative state, along every word. -/
theorem rectifierT_run_of_nonneg {t : ℝ} (ht : 0 ≤ t) (v : List Unit) : rectifierT.run t v = t := by
  induction v with
  | nil => rfl
  | cons e v ih =>
      cases e
      rw [Transducer.run_cons]
      have hs : rectifierT.step t () = t := by
        show rectifierModes.next t () = t
        rw [rectifierModes_next, max_eq_left ht]
      rw [hs]
      exact ih

/-- The chord through a nonnegative value holds that value along every word: there the reference
run reproduces the ideal's (the tangent premise of `DefectReference.accumulation`). -/
theorem halfChord_run_self {i : ℝ} (hi : 0 ≤ i) (v : List Unit) : (halfChord i).run i v = i := by
  induction v with
  | nil => rfl
  | cons e v ih =>
      rw [Transducer.run_cons]
      have hs : (halfChord i).step i e = i := by
        show max i 0 + 1 / 2 * (i - i) = i
        rw [max_eq_left hi]
        ring
      rw [hs]
      exact ih

end VerificationKernel.Mechanics.Recovered.SoundBand
end
