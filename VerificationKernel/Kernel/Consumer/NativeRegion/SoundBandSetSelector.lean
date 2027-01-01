import VerificationKernel.Kernel.Consumer.NativeRegion.SoundBandChainPass

/-! Set-valued selectors, routed expert banks, and jump-identity bounds. -/

section
namespace VerificationKernel.Mechanics.Recovered.SoundBand
open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-! A selector whose reading is a finite set. -/

/-- **A selector whose reading is a set**: the members a state admits, each with its own map, the step
the sum of the admitted members' maps. -/
def setModes {α ι : Type*} [AddCommMonoid α] (admit : α → Finset ι) (F : ι → α → α) :
    ModeSystem α Unit (Finset ι) where
  selector := admit
  step := fun m z _ => ∑ j ∈ m, F j z

/-- **Jump of a set-valued selector:** the difference between the aggregate maps of two admitted sets at `x` equals the sum over entering members minus the sum over leaving members. -/
theorem set_jump_eq {α ι : Type*} [AddCommGroup α] [DecidableEq ι] (admit : α → Finset ι)
    (F : ι → α → α) (i z x : α) :
    (setModes admit F).step ((setModes admit F).selector z) x () -
        (setModes admit F).step ((setModes admit F).selector i) x () =
      ∑ j ∈ admit z \ admit i, F j x - ∑ j ∈ admit i \ admit z, F j x :=
  (Finset.sum_sdiff_sub_sum_sdiff (s₁ := admit i) (s₂ := admit z) (f := fun j => F j x)).symm

/-- **Charge of a set-valued selector about a reference** (`gate_injection_le`): bounded by the sum of magnitudes of entering and leaving member maps at the realized state plus a bound `r` on the ideal set's remainder. -/
theorem set_injection_le {α ι : Type*} [SeminormedAddCommGroup α] [DecidableEq ι]
    (admit : α → Finset ι) (F : ι → α → α) (L : α →+ α) (i z : α) {r : ℝ}
    (hr : ‖∑ j ∈ admit i, (F j z - F j i) - L (z - i)‖ ≤ r) :
    ‖(setModes admit F).next z () - (setModes admit F).next i () - L (z - i)‖ ≤
      (∑ j ∈ admit z \ admit i, ‖F j z‖ + ∑ j ∈ admit i \ admit z, ‖F j z‖) + r := by
  refine gate_injection_le (setModes admit F) L i z () ?_ ?_
  · rw [set_jump_eq]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  · show ‖∑ j ∈ admit i, F j z - ∑ j ∈ admit i, F j i - L (z - i)‖ ≤ r
    rw [← Finset.sum_sub_distrib]
    exact hr

/-- The bank's admission: member `false` is admitted above `0`, member `true` above `1/2`. -/
noncomputable def bankAdmit (z : ℝ) : Finset Bool :=
  (if (0 : ℝ) < z then {false} else ∅) ∪ (if (1 / 2 : ℝ) < z then {true} else ∅)

/-- The bank's members: `false` is the identity, `true` is `x ↦ x / 4 + 1`. -/
noncomputable def bankMap (b : Bool) (x : ℝ) : ℝ := cond b (x / 4 + 1) x

/-- **Concrete set-valued selector charge** (`set_injection_le`): moving from ideal `9/16` (both members active) to realized `7/16` (member `true` leaves), the injection about slope `5/4` attains the leaving member's value `71/64`. -/
theorem bank_charge :
    bankAdmit (9 / 16) = {false, true} ∧ bankAdmit (7 / 16) = {false} ∧
      (setModes bankAdmit bankMap).next (7 / 16) () - (setModes bankAdmit bankMap).next (9 / 16) () -
          AddMonoidHom.mulLeft (5 / 4 : ℝ) (7 / 16 - 9 / 16) = -(71 / 64) ∧
      |(setModes bankAdmit bankMap).next (7 / 16) () - (setModes bankAdmit bankMap).next (9 / 16) () -
          AddMonoidHom.mulLeft (5 / 4 : ℝ) (7 / 16 - 9 / 16)| ≤ 71 / 64 := by
  have a9 : bankAdmit (9 / 16) = {false, true} := by
    unfold bankAdmit
    rw [if_pos (by norm_num), if_pos (by norm_num)]
    rfl
  have a7 : bankAdmit (7 / 16) = {false} := by
    unfold bankAdmit
    rw [if_pos (by norm_num), if_neg (by norm_num)]
    rfl
  have hbound := set_injection_le bankAdmit bankMap (AddMonoidHom.mulLeft (5 / 4 : ℝ)) (9 / 16) (7 / 16)
    (r := 0) (by
      rw [a9]
      show ‖∑ j ∈ ({false, true} : Finset Bool), (bankMap j (7 / 16) - bankMap j (9 / 16)) -
        5 / 4 * (7 / 16 - 9 / 16)‖ ≤ 0
      rw [Finset.sum_pair (by decide)]
      norm_num [bankMap])
  rw [a9, a7] at hbound
  have e1 : ({false} : Finset Bool) \ {false, true} = ∅ := by decide
  have e2 : ({false, true} : Finset Bool) \ {false} = {true} := by decide
  rw [e1, e2, Finset.sum_empty, Finset.sum_singleton, zero_add, add_zero, Real.norm_eq_abs] at hbound
  have hval : (setModes bankAdmit bankMap).next (7 / 16) () - (setModes bankAdmit bankMap).next (9 / 16) () -
      AddMonoidHom.mulLeft (5 / 4 : ℝ) (7 / 16 - 9 / 16) = -(71 / 64) := by
    show (∑ j ∈ bankAdmit (7 / 16), bankMap j (7 / 16)) - (∑ j ∈ bankAdmit (9 / 16), bankMap j (9 / 16)) -
      5 / 4 * (7 / 16 - 9 / 16) = -(71 / 64)
    rw [a9, a7, Finset.sum_singleton, Finset.sum_pair (by decide)]
    norm_num [bankMap]
  refine ⟨a9, a7, hval, hbound.trans_eq ?_⟩
  norm_num [bankMap]

/-- **A router**: a two-way choice between two maps, `A` above the boundary `c` and `B` at or below
it. -/
noncomputable def routerModes (c : ℝ) (A B : ℝ → ℝ) : ModeSystem ℝ Unit Bool where
  selector := fun z => decide (c < z)
  step := fun m z _ => cond m (A z) (B z)

/-- The routed chain's router: above `1/2` the identity, at or below it `x ↦ x / 4 + 1`.  At the
boundary the two maps are `5/8` apart. -/
noncomputable def routedModes : ModeSystem ℝ Unit Bool :=
  routerModes (1 / 2) (fun x => x) (fun x => x / 4 + 1)

/-- THE ROUTED CHAIN's deviation stages about the ideal trajectory `9/16, 9/16, 9/16`: stage `0` holds
the value and the realization adds the contact `-1/8`; stage `1` is the router. -/
noncomputable def routedDev : ℕ → ℝ → ℝ
  | 0, y => y - 1 / 8
  | _, y => routedModes.next (9 / 16 + y) () - 9 / 16

/-- Above its boundary the router is the identity. -/
theorem routed_next_upper {z : ℝ} (hz : 1 / 2 < z) : routedModes.next z () = z := by
  show cond (decide (1 / 2 < z)) z (z / 4 + 1) = z
  rw [decide_eq_true hz, cond_true]

/-- At or below its boundary it is `z / 4 + 1`. -/
theorem routed_next_lower {z : ℝ} (hz : z ≤ 1 / 2) : routedModes.next z () = z / 4 + 1 := by
  show cond (decide (1 / 2 < z)) z (z / 4 + 1) = z / 4 + 1
  rw [decide_eq_false (not_lt.2 hz), cond_false]

/-- **Off the gate the router owes nothing** (`ModeSystem.next_sub_of_selector_eq`): a realized input on the ideal's side of the threshold moves the output purely by the upper map's own input deviation. -/
theorem routed_certified {z : ℝ} (hz : 1 / 2 < z) :
    routedModes.next z () - routedModes.next (9 / 16) () = z - 9 / 16 := by
  have hs : routedModes.selector z = routedModes.selector (9 / 16) := by
    show decide (1 / 2 < z) = decide ((1 / 2 : ℝ) < 9 / 16)
    rw [decide_eq_true hz, decide_eq_true (by norm_num)]
  rw [routedModes.next_sub_of_selector_eq hs ()]
  show cond (decide ((1 / 2 : ℝ) < 9 / 16)) z (z / 4 + 1) -
    cond (decide ((1 / 2 : ℝ) < 9 / 16)) (9 / 16) (9 / 16 / 4 + 1) = z - 9 / 16
  rw [decide_eq_true (by norm_num), cond_true, cond_true]

/-- **The router's charge from its entering band:** for any deviation `y` within `B` about ideal input `9/16`, the injection about the identity reference is at most `37/64 + (3/4) * B` (`gate_injection_le`), computed purely from the band. -/
theorem routed_charge (y B : ℝ) (hy : |y| ≤ B) : |y - routedDev 1 y| ≤ 37 / 64 + 3 / 4 * B := by
  have hB : 0 ≤ B := (abs_nonneg y).trans hy
  have hy' := abs_le.1 hy
  have hi : routedModes.next (9 / 16) () = 9 / 16 := routed_next_upper (by norm_num)
  have hJ : ‖routedModes.step (routedModes.selector (9 / 16 + y)) (9 / 16 + y) () -
      routedModes.step (routedModes.selector (9 / 16)) (9 / 16 + y) ()‖ ≤ 37 / 64 + 3 / 4 * B := by
    show ‖cond (decide ((1 / 2 : ℝ) < 9 / 16 + y)) (9 / 16 + y) ((9 / 16 + y) / 4 + 1) -
      cond (decide ((1 / 2 : ℝ) < 9 / 16)) (9 / 16 + y) ((9 / 16 + y) / 4 + 1)‖ ≤ _
    rw [decide_eq_true (by norm_num : (1 / 2 : ℝ) < 9 / 16), cond_true, Real.norm_eq_abs]
    by_cases h : (1 / 2 : ℝ) < 9 / 16 + y
    · rw [decide_eq_true h, cond_true, sub_self, abs_zero]
      linarith
    · rw [decide_eq_false h, cond_false, abs_le]
      constructor <;> linarith
  have hr : ‖routedModes.step (routedModes.selector (9 / 16)) (9 / 16 + y) () -
      routedModes.step (routedModes.selector (9 / 16)) (9 / 16) () -
        (AddMonoidHom.id ℝ) (9 / 16 + y - 9 / 16)‖ ≤ 0 := by
    show ‖cond (decide ((1 / 2 : ℝ) < 9 / 16)) (9 / 16 + y) ((9 / 16 + y) / 4 + 1) -
      cond (decide ((1 / 2 : ℝ) < 9 / 16)) (9 / 16 : ℝ) (9 / 16 / 4 + 1) - (9 / 16 + y - 9 / 16)‖ ≤ 0
    rw [decide_eq_true (by norm_num), cond_true, cond_true]
    norm_num
  have h := gate_injection_le routedModes (AddMonoidHom.id ℝ) (9 / 16) (9 / 16 + y) () hJ hr
  have e : (AddMonoidHom.id ℝ) (9 / 16 + y - 9 / 16) = y := by
    show 9 / 16 + y - 9 / 16 = y
    ring
  rw [hi, e, add_zero, Real.norm_eq_abs] at h
  show |y - (routedModes.next (9 / 16 + y) () - 9 / 16)| ≤ _
  rw [abs_sub_comm]
  exact h

/-- **The routed chain as a `ChainPass` instance:** stage `0` carries contact `1/8` with no selector, stage `1` is the router at ideal `9/16` with jump charge `37/64 + (3/4) * B`, and stage `2` reads the output deviation. -/
noncomputable def routedPass : ChainPass ℝ Unit Bool where
  C := Finset.univ
  dev := routedDev
  ref := fun _ => AddMonoidHom.id ℝ
  coord := fun _ => AddMonoidHom.id ℝ
  pre := fun _ _ => AddMonoidHom.id ℝ
  ideal := fun _ _ => 9 / 16
  sel := fun k _ => if k = 1 then routedModes.selector else fun _ => true
  row := fun _ _ _ _ => 1
  defect := fun k _ => if k = 0 then 1 / 8 else 0
  gate := fun _ _ B => 37 / 64 + 3 / 4 * B

open Classical in
/-- **The pass on the routed chain, computed:** the entering band `1/8` crosses the router's margin `1/16`, incurring jump charge `43/64` and yielding output band `51/64`. -/
theorem routed_pass :
    routedPass.band 1 () = 1 / 8 ∧ routedPass.band 2 () = 51 / 64 ∧ routedPass.Switch 1 () ∧
      routedPass.charge 0 () = 1 / 8 ∧ routedPass.charge 1 () = 43 / 64 := by
  have ca0 : ∀ B, routedPass.chargeAt 0 () B = 1 / 8 := by
    intro B
    show (1 / 8 : ℝ) + (if NoGateOn (fun _ : ℝ => true) (9 / 16) (Metric.closedBall (9 / 16) B) then 0
      else 37 / 64 + 3 / 4 * B) = 1 / 8
    have hc : NoGateOn (fun _ : ℝ => true) (9 / 16) (Metric.closedBall (9 / 16) B) := fun _ _ => rfl
    rw [if_pos hc, add_zero]
  have ca1 : ∀ B, routedPass.chargeAt 1 () B = 0 +
      if NoGateOn routedModes.selector (9 / 16) (Metric.closedBall (9 / 16) B) then 0
      else 37 / 64 + 3 / 4 * B := fun _ => rfl
  have ba : ∀ k, routedPass.band k () = ∑ j ∈ Finset.range k, |(1 : ℝ)| * routedPass.charge j () := by
    intro k
    show (∑ j ∈ Finset.range k, ∑ l ∈ (Finset.univ : Finset Unit), |(1 : ℝ)| * routedPass.charge j l) = _
    simp
  have g1 : ¬ NoGateOn routedModes.selector (9 / 16) (Metric.closedBall (9 / 16) (1 / 8)) := by
    intro h
    have hq : (9 / 16 + -1 / 8 : ℝ) ∈ Metric.closedBall (9 / 16 : ℝ) (1 / 8) := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      norm_num [abs_of_neg]
    have e := h _ hq
    revert e
    show decide ((1 / 2 : ℝ) < 9 / 16 + -1 / 8) ≠ decide ((1 / 2 : ℝ) < 9 / 16)
    rw [decide_eq_false (by norm_num), decide_eq_true (by norm_num)]
    exact Bool.false_ne_true
  have c0 : routedPass.charge 0 () = 1 / 8 := by rw [ChainPass.charge_eq, ca0]
  have b1 : routedPass.band 1 () = 1 / 8 := by rw [ba 1, Finset.sum_range_one, c0]; norm_num
  have c1 : routedPass.charge 1 () = 43 / 64 := by
    rw [ChainPass.charge_eq, ca1, b1, if_neg g1]; norm_num
  have b2 : routedPass.band 2 () = 51 / 64 := by
    rw [ba 2, Finset.sum_range_succ, Finset.sum_range_one, c0, c1]; norm_num
  refine ⟨b1, b2, ?_, c0, c1⟩
  show ¬ NoGateOn routedModes.selector (9 / 16) (Metric.closedBall (9 / 16) (routedPass.band 1 ()))
  rw [b1]
  exact g1

/-- The routed chain's rows: its reference is the identity (the pass's first premise). -/
theorem routed_rows : ∀ k ≤ 2, ∀ i ∈ routedPass.C, ∀ j < k, ∀ y : ℝ,
    routedPass.pre k i (flow (fun k => routedPass.ref k) k (j + 1) y) =
      ∑ l ∈ routedPass.C, routedPass.row k i j l * routedPass.coord l y := by
  intro k _ i _ j _ y
  have hid : ∀ m j (y : ℝ),
      stageRun (fun _ => ((AddMonoidHom.id ℝ : ℝ →+ ℝ) : ℝ → ℝ)) m j y = y := by
    intro m j y
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  show stageRun (fun _ => ((AddMonoidHom.id ℝ : ℝ →+ ℝ) : ℝ → ℝ)) (j + 1) (k - (j + 1)) y =
    ∑ l ∈ (Finset.univ : Finset Unit), 1 * y
  rw [hid]
  simp

/-- The routed chain's elements are charged within the pass's charges on the band's region (the pass's
second premise): the held value its contact, the router its jump's bound (`routed_charge`). -/
theorem routed_charges : ∀ k < 2, ∀ y : ℝ, (∀ l ∈ routedPass.C, |routedPass.pre k l y| ≤ routedPass.band k l) →
    ∀ i ∈ routedPass.C, |routedPass.coord i (routedPass.ref k y - routedPass.dev k y)| ≤ routedPass.charge k i := by
  obtain ⟨b1, -, -, c0, c1⟩ := routed_pass
  intro k hk y hy i _
  interval_cases k
  · show |y - (y - 1 / 8)| ≤ routedPass.charge 0 ()
    rw [c0]
    norm_num
  · have hy1 : |y| ≤ 1 / 8 := by
      have := hy () (Finset.mem_univ _)
      rw [b1] at this
      exact this
    show |y - routedDev 1 y| ≤ routedPass.charge 1 ()
    rw [c1]
    have := routed_charge y (1 / 8) hy1
    linarith

/-- **Jumping selector certified by the pass** (`ChainPass.sound` on `routedPass`): stage `0`'s contact `1/8` triggers the router switch at margin `1/16`, charging `43/64` (`routed_charge`) and bounding the realized output deviation `35/64` by `51/64`. -/
theorem routed_band :
    flow routedDev 2 0 0 = 35 / 64 ∧ |flow routedDev 2 0 0| ≤ 51 / 64 ∧
      |flow routedDev 1 0 0| ≤ 1 / 8 ∧
      ¬ NoGateOn routedModes.selector (9 / 16) (Metric.closedBall (9 / 16) (1 / 8)) ∧
      routedModes.selector (9 / 16 + flow routedDev 1 0 0) ≠ routedModes.selector (9 / 16) := by
  have h1 : flow routedDev 1 0 0 = -1 / 8 := by
    show flow routedDev (0 + 1) 0 0 = _
    rw [flow_succ_left routedDev (Nat.zero_le 0), flow_self]
    show (0 : ℝ) - 1 / 8 = -1 / 8
    norm_num
  have h2 : flow routedDev 2 0 0 = 35 / 64 := by
    show flow routedDev (1 + 1) 0 0 = _
    rw [flow_succ_left routedDev (Nat.zero_le 1), h1]
    show routedModes.next (9 / 16 + -1 / 8) () - 9 / 16 = 35 / 64
    rw [routed_next_lower (by norm_num)]
    norm_num
  obtain ⟨b1, b2, s1, -, -⟩ := routed_pass
  obtain ⟨hb, -⟩ := routedPass.sound 2 routed_rows routed_charges
  have hsel : routedModes.selector (9 / 16 + -1 / 8) ≠ routedModes.selector (9 / 16) := by
    show decide ((1 / 2 : ℝ) < 9 / 16 + -1 / 8) ≠ decide ((1 / 2 : ℝ) < 9 / 16)
    rw [decide_eq_false (by norm_num), decide_eq_true (by norm_num)]
    exact Bool.false_ne_true
  refine ⟨h2, ?_, ?_, ?_, ?_⟩
  · rw [← b2]
    exact hb 2 le_rfl () (Finset.mem_univ _)
  · rw [← b1]
    exact hb 1 (by norm_num) () (Finset.mem_univ _)
  · rw [← b1]
    exact s1
  · rw [h1]
    exact hsel

end VerificationKernel.Mechanics.Recovered.SoundBand
end
