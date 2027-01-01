import VerificationKernel.Kernel.Consumer.NativeRegion.SoundBandChainPass

/-! Three-stage depth chain construction, exact slopes, and forward point-wise pass bounds. -/

section
namespace VerificationKernel.Mechanics.Recovered.SoundBand
open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-! The fidelity law along one word, inhabited with extent in depth. -/

/-- The depth chain's biases. -/
noncomputable def depthBias : ℕ → ℝ
  | 0 => -3 / 4
  | 1 => -1 / 8
  | _ => 1 / 2

/-- The depth chain's contacts, one per stage, each different. -/
noncomputable def depthContact : ℕ → ℝ
  | 0 => -3 / 16
  | 1 => 1 / 64
  | _ => -1 / 64

/-- The ideal trajectory: `z (k + 1) = max (z k + b k) 0` from `1`. -/
noncomputable def depthIdeal : ℕ → ℝ
  | 0 => 1
  | k + 1 => max (depthIdeal k + depthBias k) 0

/-- The realized trajectory: each stage's rectifier output plus that stage's contact, from `1`. -/
noncomputable def depthReal : ℕ → ℝ
  | 0 => 1
  | k + 1 => max (depthReal k + depthBias k) 0 + depthContact k

/-- The realized deviation stages about the ideal trajectory. -/
noncomputable def depthDev (k : ℕ) (y : ℝ) : ℝ :=
  max (depthIdeal k + y + depthBias k) 0 + depthContact k - depthIdeal (k + 1)

/-- The reference slopes: the certified slope `1` at stages `0` and `2`, `1/2` at the switch. -/
noncomputable def depthSlope : ℕ → ℝ
  | 1 => 1 / 2
  | _ => 1

/-- The reference stages: multiplication by the reference slope. -/
noncomputable def depthRef (k : ℕ) : ℝ →+ ℝ := AddMonoidHom.mulLeft (depthSlope k)

/-- The deviation run from zero is the realized trajectory less the ideal one. -/
theorem depthDev_flow (k : ℕ) : flow depthDev k 0 0 = depthReal k - depthIdeal k := by
  induction k with
  | zero => simp [depthReal, depthIdeal]
  | succ k ih =>
      rw [flow_succ_left depthDev (Nat.zero_le k), ih]
      show max (depthIdeal k + (depthReal k - depthIdeal k) + depthBias k) 0 + depthContact k -
          depthIdeal (k + 1) = depthReal (k + 1) - depthIdeal (k + 1)
      rw [show depthIdeal k + (depthReal k - depthIdeal k) + depthBias k =
        depthReal k + depthBias k by ring]
      rfl

/-- The two trajectories. -/
theorem depth_values :
    depthIdeal 1 = 1 / 4 ∧ depthIdeal 2 = 1 / 8 ∧ depthIdeal 3 = 5 / 8 ∧
      depthReal 1 = 1 / 16 ∧ depthReal 2 = 1 / 64 ∧ depthReal 3 = 1 / 2 := by
  norm_num [depthIdeal, depthReal, depthBias, depthContact, max_def]

/-- The injection of each stage about its reference slope, at the realized deviation. -/
theorem depth_injections :
    depthRef 0 (flow depthDev 0 0 0) - depthDev 0 (flow depthDev 0 0 0) = 3 / 16 ∧
    depthRef 1 (flow depthDev 1 0 0) - depthDev 1 (flow depthDev 1 0 0) = 1 / 64 ∧
    depthRef 2 (flow depthDev 2 0 0) - depthDev 2 (flow depthDev 2 0 0) = 1 / 64 := by
  simp only [depthDev_flow]
  norm_num [depthDev, depthRef, depthSlope, depthIdeal, depthReal, depthBias, depthContact, max_def]

/-- The band entering stage `1` of the depth chain: the law along the one-stage prefix, `3/16`. -/
theorem depth_band_one : |depthReal 1 - depthIdeal 1| ≤ 3 / 16 := by
  obtain ⟨j0, -, -⟩ := depth_injections
  have h := (reference_fan_le depthDev depthRef 1 (fun _ => 1) (fun _ => 0)
    (fun k => |depthContact k|) (fun _ => zero_le_one) (fun k hk y => ?_) (fun k hk => ?_)).2
  · rw [depthDev_flow, Real.norm_eq_abs] at h
    refine h.trans_eq ?_
    norm_num [depthContact]
  · interval_cases k
    show |y| ≤ _
    norm_num
  · interval_cases k
    rw [j0]; norm_num [depthContact]

/-- **The switch's charge on the depth chain from its entering deviation:** whatever deviation `y` enters stage `1`, its injection about the reference slope `1/2` is at most half of `|y|` (`switch_remainder`) plus the stage's contact. -/
theorem depth_switch_charge (y : ℝ) :
    |depthRef 1 y - depthDev 1 y| ≤ 1 / 2 * |y| + |depthContact 1| := by
  have hrem := switch_remainder (depthIdeal 1 + depthBias 1 + y) (depthIdeal 1 + depthBias 1)
  have e : depthRef 1 y - depthDev 1 y =
      -(((max (depthIdeal 1 + depthBias 1 + y) 0 - max (depthIdeal 1 + depthBias 1) 0) -
        1 / 2 * (depthIdeal 1 + depthBias 1 + y - (depthIdeal 1 + depthBias 1))) +
          depthContact 1) := by
    show depthSlope 1 * y - (max (depthIdeal 1 + y + depthBias 1) 0 + depthContact 1 -
      max (depthIdeal 1 + depthBias 1) 0) = _
    rw [show depthIdeal 1 + y + depthBias 1 = depthIdeal 1 + depthBias 1 + y by ring,
      show depthSlope 1 = 1 / 2 from rfl]
    ring
  rw [e, abs_neg]
  refine (abs_add_le _ _).trans (add_le_add (hrem.trans_eq ?_) le_rfl)
  rw [show depthIdeal 1 + depthBias 1 + y - (depthIdeal 1 + depthBias 1) = y by ring]

/-- **The band about the reference on the depth chain** (`reference_fan_le`): with suffix bounds `1/2, 1, 1` and switch charge derived from the entering band `3/16`, the output deviation `-1/8` lies within `7/32`. -/
theorem depth_band :
    |depthReal 3 - depthIdeal 3| ≤ 7 / 32 ∧ depthReal 3 - depthIdeal 3 = -1 / 8 := by
  obtain ⟨i1, i2, i3, r1, r2, r3⟩ := depth_values
  obtain ⟨j0, -, j2⟩ := depth_injections
  refine ⟨?_, by rw [r3, i3]; norm_num⟩
  have h := (reference_fan_le depthDev depthRef 3 (fun k => if k = 0 then 1 / 2 else 1)
    (fun k => if k = 1 then 3 / 32 else 0) (fun k => |depthContact k|)
    (fun k => by split_ifs <;> norm_num) (fun k hk y => ?_) (fun k hk => ?_)).2
  · rw [depthDev_flow, Real.norm_eq_abs] at h
    refine h.trans_eq ?_
    norm_num [Finset.sum_range_succ, depthContact]
  · interval_cases k
    · show |depthRef 2 (depthRef 1 y)| ≤ _
      norm_num [depthRef, depthSlope, abs_mul]
    · show |depthRef 2 y| ≤ _
      norm_num [depthRef, depthSlope]
    · show |y| ≤ _
      norm_num
  · interval_cases k
    · rw [j0]; norm_num [depthContact]
    · have hb := depth_band_one
      rw [← depthDev_flow] at hb
      have hc := depth_switch_charge (flow depthDev 1 0 0)
      rw [Real.norm_eq_abs]
      simp only [↓reduceIte]
      linarith
    · rw [j2]; norm_num [depthContact]

/-- The depth chain's reference rows: a pre-activation read at stage `k` carried back through the reference stages after stage `j` equals the product of their slopes (`1/2` across the stage-`1` switch and `1` elsewhere). -/
noncomputable def depthRow (k j : ℕ) : ℝ := if j = 0 ∧ 2 ≤ k then 1 / 2 else 1

/-- **The depth chain as a `ChainPass` instance:** one rectifier element per stage about `depthIdeal k + depthBias k`, with stage contact as defect, half the entering band as selector charge, and the stage-`3` read as output deviation. -/
noncomputable def depthPass : ChainPass ℝ Unit Bool where
  C := Finset.univ
  dev := depthDev
  ref := depthRef
  coord := fun _ => AddMonoidHom.id ℝ
  pre := fun _ _ => AddMonoidHom.id ℝ
  ideal := fun k _ => depthIdeal k + depthBias k
  sel := fun _ _ => rectifierModes.selector
  row := fun k _ j _ => depthRow k j
  defect := fun k _ => |depthContact k|
  gate := fun _ _ B => B / 2

open Classical in
/-- **The pass on the depth chain, computed:** stage by stage, the entering bands for the three elements and the output are `0`, `3/16`, `13/64`, and `7/32`. -/
theorem depth_pass :
    depthPass.band 0 () = 0 ∧ depthPass.band 1 () = 3 / 16 ∧ depthPass.band 2 () = 13 / 64 ∧
      depthPass.band 3 () = 7 / 32 ∧ ¬ depthPass.Switch 0 () ∧ depthPass.Switch 1 () ∧
      ¬ depthPass.Switch 2 () ∧ depthPass.charge 1 () = 7 / 64 := by
  obtain ⟨i1, i2, -, -, -, -⟩ := depth_values
  have p0 : depthIdeal 0 + depthBias 0 = 1 / 4 := by norm_num [depthIdeal, depthBias]
  have p1 : depthIdeal 1 + depthBias 1 = 1 / 8 := by rw [i1]; norm_num [depthBias]
  have p2 : depthIdeal 2 + depthBias 2 = 5 / 8 := by rw [i2]; norm_num [depthBias]
  have ca : ∀ k B, depthPass.chargeAt k () B = |depthContact k| +
      if NoGateOn rectifierModes.selector (depthIdeal k + depthBias k)
        (Metric.closedBall (depthIdeal k + depthBias k) B) then 0 else B / 2 := fun _ _ => rfl
  have ba : ∀ k, depthPass.band k () = ∑ j ∈ Finset.range k, |depthRow k j| * depthPass.charge j () := by
    intro k
    show (∑ j ∈ Finset.range k, ∑ l ∈ (Finset.univ : Finset Unit), |depthRow k j| * depthPass.charge j l) = _
    simp
  have sw : ∀ k, depthPass.Switch k () ↔ ¬ NoGateOn rectifierModes.selector (depthIdeal k + depthBias k)
      (Metric.closedBall (depthIdeal k + depthBias k) (depthPass.band k ())) := fun _ => Iff.rfl
  have n0 : NoGateOn rectifierModes.selector (1 / 4) (Metric.closedBall (1 / 4) 0) :=
    (rectifier_noGate_iff _ _).2 ⟨fun _ => by norm_num, fun h => absurd h (by norm_num)⟩
  have g1 : ¬ NoGateOn rectifierModes.selector (1 / 8) (Metric.closedBall (1 / 8) (3 / 16)) := by
    rw [rectifier_noGate_iff]
    intro h
    have h' := h.1 (by norm_num)
    norm_num at h'
  have n2 : NoGateOn rectifierModes.selector (5 / 8) (Metric.closedBall (5 / 8) (13 / 64)) :=
    (rectifier_noGate_iff _ _).2 ⟨fun _ => by norm_num, fun h => absurd h (by norm_num)⟩
  have b0 : depthPass.band 0 () = 0 := by rw [ba 0, Finset.sum_range_zero]
  have c0 : depthPass.charge 0 () = 3 / 16 := by
    rw [ChainPass.charge_eq, ca, b0, p0, if_pos n0]; norm_num [depthContact]
  have b1 : depthPass.band 1 () = 3 / 16 := by
    rw [ba 1, Finset.sum_range_one, c0]; norm_num [depthRow]
  have c1 : depthPass.charge 1 () = 7 / 64 := by
    rw [ChainPass.charge_eq, ca, b1, p1, if_neg g1]; norm_num [depthContact]
  have b2 : depthPass.band 2 () = 13 / 64 := by
    rw [ba 2, Finset.sum_range_succ, Finset.sum_range_one, c0, c1]; norm_num [depthRow]
  have c2 : depthPass.charge 2 () = 1 / 64 := by
    rw [ChainPass.charge_eq, ca, b2, p2, if_pos n2]; norm_num [depthContact]
  have b3 : depthPass.band 3 () = 7 / 32 := by
    rw [ba 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, c0, c1, c2]
    norm_num [depthRow]
  refine ⟨b0, b1, b2, b3, ?_, ?_, ?_, c1⟩
  · rw [sw, b0, p0, not_not]; exact n0
  · rw [sw, b1, p1]; exact g1
  · rw [sw, b2, p2, not_not]; exact n2

/-- The depth chain's rows are the rows of its reads through its reference stages (the pass's first
premise). -/
theorem depth_rows : ∀ k ≤ 3, ∀ i ∈ depthPass.C, ∀ j < k, ∀ y : ℝ,
    depthPass.pre k i (flow (fun k => depthPass.ref k) k (j + 1) y) =
      ∑ l ∈ depthPass.C, depthPass.row k i j l * depthPass.coord l y := by
  intro k hk i _ j hj y
  show flow (fun k => (depthRef k : ℝ → ℝ)) k (j + 1) y =
    ∑ l ∈ (Finset.univ : Finset Unit), depthRow k j * y
  rw [Finset.univ_unique, Finset.sum_singleton]
  interval_cases k <;> interval_cases j
  · show y = depthRow 1 0 * y
    norm_num [depthRow]
  · show depthSlope 1 * y = depthRow 2 0 * y
    norm_num [depthRow, depthSlope]
  · show y = depthRow 2 1 * y
    norm_num [depthRow]
  · show depthSlope 2 * (depthSlope 1 * y) = depthRow 3 0 * y
    norm_num [depthRow, depthSlope]
  · show depthSlope 2 * y = depthRow 3 1 * y
    norm_num [depthRow, depthSlope]
  · show y = depthRow 3 2 * y
    norm_num [depthRow]

open Classical in
/-- The depth chain's reference slopes are the slopes its pass derives: the frame's at the certified
first and last elements, the chord's `1/2` at the switch (`rectifierSlope` at the pass's bands). -/
theorem depth_slopes : ∀ k < 3,
    depthSlope k = rectifierSlope (depthIdeal k + depthBias k) (depthPass.band k ()) := by
  obtain ⟨-, -, -, -, s0, s1, s2, -⟩ := depth_pass
  have sw : ∀ k, depthPass.Switch k () ↔ ¬ NoGateOn rectifierModes.selector (depthIdeal k + depthBias k)
      (Metric.closedBall (depthIdeal k + depthBias k) (depthPass.band k ())) := fun _ => Iff.rfl
  rw [sw, not_not] at s0 s2
  rw [sw] at s1
  intro k hk
  unfold rectifierSlope
  interval_cases k
  · rw [if_pos s0, if_pos (by norm_num [depthIdeal, depthBias])]; rfl
  · rw [if_neg s1]; rfl
  · rw [if_pos s2, if_pos]
    · rfl
    · obtain ⟨-, i2, -, -, -, -⟩ := depth_values
      rw [i2]; norm_num [depthBias]

/-- Each element of the depth chain is charged within the pass's charge on the band's region (the
pass's second premise), by the rectifier's own charge at the band (`rectifier_charge`). -/
theorem depth_charges : ∀ k < 3, ∀ y : ℝ, (∀ l ∈ depthPass.C, |depthPass.pre k l y| ≤ depthPass.band k l) →
    ∀ i ∈ depthPass.C, |depthPass.coord i (depthPass.ref k y - depthPass.dev k y)| ≤ depthPass.charge k i := by
  intro k hk y hy i _
  have hy' : |y| ≤ depthPass.band k () := hy () (Finset.mem_univ _)
  rw [ChainPass.charge_eq]
  have hdev : depthDev k y =
      max ((depthIdeal k + depthBias k) + y) 0 + depthContact k - max (depthIdeal k + depthBias k) 0 := by
    show max (depthIdeal k + y + depthBias k) 0 + depthContact k - max (depthIdeal k + depthBias k) 0 = _
    rw [show depthIdeal k + y + depthBias k = depthIdeal k + depthBias k + y by ring]
  have href : depthRef k y = rectifierSlope (depthIdeal k + depthBias k) (depthPass.band k ()) * y := by
    rw [← depth_slopes k hk]; rfl
  show |depthRef k y - depthDev k y| ≤ _
  rw [href, hdev]
  exact rectifier_charge _ _ _ _ hy'

/-- **The gate set derived along the word on the depth chain** (`ChainPass.sound` on `depthPass`): stage `1`'s entering band `3/16` reaches its margin `1/8` (a switch), while stage `2`'s entering band `13/64` stays below its margin `5/8` and is certified. -/
theorem depth_switch :
    depthIdeal 1 + depthBias 1 = 1 / 8 ∧ depthReal 1 + depthBias 1 = -1 / 16 ∧
      |depthReal 1 - depthIdeal 1| ≤ 3 / 16 ∧
      ¬ NoGateOn rectifierModes.selector (depthIdeal 1 + depthBias 1)
        (Metric.closedBall (depthIdeal 1 + depthBias 1) (3 / 16)) ∧
      rectifierModes.selector (depthReal 1 + depthBias 1) ≠
        rectifierModes.selector (depthIdeal 1 + depthBias 1) ∧
      |depthReal 2 - depthIdeal 2| ≤ 13 / 64 ∧
      NoGateOn rectifierModes.selector (depthIdeal 2 + depthBias 2)
        (Metric.closedBall (depthIdeal 2 + depthBias 2) (13 / 64)) := by
  obtain ⟨i1, i2, -, r1, -, -⟩ := depth_values
  obtain ⟨-, b1, b2, -, -, s1, s2, -⟩ := depth_pass
  obtain ⟨hb, -⟩ := depthPass.sound 3 depth_rows depth_charges
  have p1 : depthIdeal 1 + depthBias 1 = 1 / 8 := by rw [i1]; norm_num [depthBias]
  have q1 : depthReal 1 + depthBias 1 = -1 / 16 := by rw [r1]; norm_num [depthBias]
  have band1 : |depthReal 1 - depthIdeal 1| ≤ 3 / 16 := by
    rw [← depthDev_flow, ← b1]
    exact hb 1 (by norm_num) () (Finset.mem_univ _)
  have band2 : |depthReal 2 - depthIdeal 2| ≤ 13 / 64 := by
    rw [← depthDev_flow, ← b2]
    exact hb 2 (by norm_num) () (Finset.mem_univ _)
  refine ⟨p1, q1, band1, ?_, ?_, band2, ?_⟩
  · rw [← b1]; exact s1
  · rw [p1, q1]
    show decide (0 < (-1 / 16 : ℝ)) ≠ decide (0 < (1 / 8 : ℝ))
    rw [decide_eq_false (by norm_num), decide_eq_true (by norm_num)]
    exact Bool.false_ne_true
  · rw [← b2]; exact not_not.1 s2

/-- The sizes of the depth chain's realized injections at each stage: the reference stage minus the realized stage evaluated at the realized deviation. -/
noncomputable def depthInjection (k : ℕ) (_ : Unit) : ℝ :=
  |depthRef k (flow depthDev k 0 0) - depthDev k (flow depthDev k 0 0)|

/-- **The pass at a point, on the depth chain, and what the region form pays over it** (`ChainPass.at_point` on `depthPass`). -/
theorem depth_at_point :
    (∀ k ≤ 3, |depthReal k - depthIdeal k| ≤ depthPass.bandOf depthInjection k ()) ∧
      depthPass.bandOf depthInjection 1 () = 3 / 16 ∧
      depthPass.bandOf depthInjection 2 () = 7 / 64 ∧
      depthPass.bandOf depthInjection 3 () = 1 / 8 ∧
      |depthReal 1 - depthIdeal 1| = 3 / 16 ∧ |depthReal 2 - depthIdeal 2| = 7 / 64 ∧
      |depthReal 3 - depthIdeal 3| = 1 / 8 ∧
      depthPass.band 2 () = 7 / 64 + 3 / 32 ∧ depthPass.band 3 () = 1 / 8 + 3 / 32 := by
  obtain ⟨j0, j1, j2⟩ := depth_injections
  obtain ⟨i1, i2, i3, r1, r2, r3⟩ := depth_values
  obtain ⟨-, -, b2, b3, -, -, -, -⟩ := depth_pass
  have c0 : depthInjection 0 () = 3 / 16 := by
    show |depthRef 0 (flow depthDev 0 0 0) - depthDev 0 (flow depthDev 0 0 0)| = _
    rw [j0]; norm_num
  have c1 : depthInjection 1 () = 1 / 64 := by
    show |depthRef 1 (flow depthDev 1 0 0) - depthDev 1 (flow depthDev 1 0 0)| = _
    rw [j1]; norm_num
  have c2 : depthInjection 2 () = 1 / 64 := by
    show |depthRef 2 (flow depthDev 2 0 0) - depthDev 2 (flow depthDev 2 0 0)| = _
    rw [j2]; norm_num
  have ba : ∀ k, depthPass.bandOf depthInjection k () =
      ∑ j ∈ Finset.range k, |depthRow k j| * depthInjection j () := by
    intro k
    show (∑ j ∈ Finset.range k, ∑ l ∈ (Finset.univ : Finset Unit),
      |depthRow k j| * depthInjection j l) = _
    simp
  have hat := (depthPass.at_point 3 depthInjection depth_rows (fun _ _ _ _ => le_rfl)).2
  refine ⟨fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← depthDev_flow]
    exact hat k hk () (Finset.mem_univ _)
  · rw [ba 1, Finset.sum_range_one, c0]; norm_num [depthRow]
  · rw [ba 2, Finset.sum_range_succ, Finset.sum_range_one, c0, c1]; norm_num [depthRow]
  · rw [ba 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, c0, c1, c2]
    norm_num [depthRow]
  · rw [r1, i1, abs_of_neg (by norm_num)]; norm_num
  · rw [r2, i2, abs_of_neg (by norm_num)]; norm_num
  · rw [r3, i3, abs_of_neg (by norm_num)]; norm_num
  · rw [b2]; norm_num
  · rw [b3]; norm_num

end VerificationKernel.Mechanics.Recovered.SoundBand
end
