import VerificationKernel.Kernel.Consumer.NativeRegion.SoundBandDepthForward

/-! Regional bands, charge uniqueness, and computed reverse bounds for the three-stage depth chain. -/

section
namespace VerificationKernel.Mechanics.Recovered.SoundBand
open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-- A non-minimal band table for the depth chain: zero entering stage `0` and `1/4` at every later stage. -/
noncomputable def depthQuarterBand (k : ℕ) (_ : Unit) : ℝ := if k = 0 then 0 else 1 / 4

/-- The charges that go with it: the first stage's contact, the switch's contact and half of a quarter,
the last stage's contact. -/
noncomputable def depthQuarterCharge (k : ℕ) (_ : Unit) : ℝ :=
  if k = 0 then 3 / 16 else if k = 1 then 9 / 64 else 1 / 64

private lemma depth_preacts :
    depthIdeal 0 + depthBias 0 = 1 / 4 ∧
    depthIdeal 1 + depthBias 1 = 1 / 8 ∧
    depthIdeal 2 + depthBias 2 = 5 / 8 := by
  obtain ⟨i1, i2, -, -, -, -⟩ := depth_values
  exact ⟨by norm_num [depthIdeal, depthBias], by rw [i1]; norm_num [depthBias], by rw [i2]; norm_num [depthBias]⟩

private lemma depth_quarter_gates :
    NoGateOn rectifierModes.selector (1 / 4) (Metric.closedBall (1 / 4) 0) ∧
    ¬ NoGateOn rectifierModes.selector (1 / 8) (Metric.closedBall (1 / 8) (1 / 4)) ∧
    NoGateOn rectifierModes.selector (5 / 8) (Metric.closedBall (5 / 8) (1 / 4)) :=
  ⟨(rectifier_noGate_iff _ _).2 ⟨fun _ => by norm_num, fun h => absurd h (by norm_num)⟩,
   fun h => by have h' := ((rectifier_noGate_iff _ _).1 h).1 (by norm_num); norm_num at h',
   (rectifier_noGate_iff _ _).2 ⟨fun _ => by norm_num, fun h => absurd h (by norm_num)⟩⟩

/-- The depth chain's quarter table dominates its rows against its quarter charges. -/
theorem depth_quarter_dominates : ∀ k ≤ 3, ∀ i ∈ depthPass.C,
    depthPass.bandOf depthQuarterCharge k i ≤ depthQuarterBand k i := by
  intro k hk i _
  show (∑ j ∈ Finset.range k, ∑ l ∈ (Finset.univ : Finset Unit),
    |depthRow k j| * depthQuarterCharge j l) ≤ depthQuarterBand k i
  interval_cases k <;> norm_num [Finset.sum_range_succ, depthRow, depthQuarterCharge, depthQuarterBand]

/-- On the quarter boxes each stage's injection lies within its quarter charge. -/
theorem depth_quarter_charges : ∀ k < 3, ∀ y : ℝ,
    (∀ l ∈ depthPass.C, |depthPass.pre k l y| ≤ depthQuarterBand k l) →
    ∀ i ∈ depthPass.C, |depthPass.coord i (depthPass.ref k y - depthPass.dev k y)| ≤ depthQuarterCharge k i := by
  obtain ⟨p0, p1, p2⟩ := depth_preacts
  obtain ⟨n0, g1, n2⟩ := depth_quarter_gates
  intro k hk y hy i _
  have hy' : |y| ≤ depthQuarterBand k () := hy () (Finset.mem_univ _)
  have hdev : depthDev k y =
      max ((depthIdeal k + depthBias k) + y) 0 + depthContact k - max (depthIdeal k + depthBias k) 0 := by
    show max (depthIdeal k + y + depthBias k) 0 + depthContact k - max (depthIdeal k + depthBias k) 0 = _
    rw [show depthIdeal k + y + depthBias k = depthIdeal k + depthBias k + y by ring]
  show |depthSlope k * y - depthDev k y| ≤ depthQuarterCharge k i
  rw [hdev]
  interval_cases k
  · have hch := rectifier_charge (1 / 4) (depthContact 0) 0 y (by simpa [depthQuarterBand] using hy')
    unfold rectifierSlope at hch
    rw [if_pos n0, if_pos n0, if_pos (by norm_num : (0 : ℝ) < 1 / 4), add_zero] at hch
    rw [p0, show depthSlope 0 = 1 from rfl]
    exact hch.trans (by norm_num [depthContact, depthQuarterCharge])
  · have hch := rectifier_charge (1 / 8) (depthContact 1) (1 / 4) y (by simpa [depthQuarterBand] using hy')
    unfold rectifierSlope at hch
    rw [if_neg g1, if_neg g1] at hch
    rw [p1, show depthSlope 1 = 1 / 2 from rfl]
    exact hch.trans (by norm_num [depthContact, depthQuarterCharge])
  · have hch := rectifier_charge (5 / 8) (depthContact 2) (1 / 4) y (by simpa [depthQuarterBand] using hy')
    unfold rectifierSlope at hch
    rw [if_pos n2, if_pos n2, if_pos (by norm_num : (0 : ℝ) < 5 / 8), add_zero] at hch
    rw [p2, show depthSlope 2 = 1 from rfl]
    exact hch.trans (by norm_num [depthContact, depthQuarterCharge])

/-- **The pass on a region from a dominating quarter table** (`ChainPass.on_region` on `depthPass`). -/
theorem depth_on_region :
    |depthReal 1 - depthIdeal 1| ≤ 1 / 4 ∧ |depthReal 2 - depthIdeal 2| ≤ 1 / 4 ∧
      |depthReal 3 - depthIdeal 3| ≤ 1 / 4 ∧
      rectifierModes.selector (depthReal 2 + depthBias 2) =
        rectifierModes.selector (depthIdeal 2 + depthBias 2) := by
  obtain ⟨-, -, p2⟩ := depth_preacts
  obtain ⟨-, -, n2⟩ := depth_quarter_gates
  obtain ⟨hb, hm⟩ := depthPass.on_region 3 depthQuarterBand depthQuarterCharge depth_rows
    depth_quarter_dominates depth_quarter_charges
  have band : ∀ k, 1 ≤ k → k ≤ 3 → |depthReal k - depthIdeal k| ≤ 1 / 4 := fun k h1 h3 => by
    rw [← depthDev_flow]
    exact (hb k h3 () (Finset.mem_univ _)).trans_eq (if_neg (by omega))
  refine ⟨band 1 le_rfl (by norm_num), band 2 (by norm_num) (by norm_num), band 3 (by norm_num) le_rfl, ?_⟩
  have hsel := hm 2 (by norm_num) () (Finset.mem_univ _) (by
    show NoGateOn rectifierModes.selector (depthIdeal 2 + depthBias 2)
      (Metric.closedBall (depthIdeal 2 + depthBias 2) (if (2 : ℕ) = 0 then (0 : ℝ) else 1 / 4))
    rw [p2, if_neg (by norm_num)]; exact n2)
  rw [show depthReal 2 + depthBias 2 = depthIdeal 2 + depthBias 2 + (depthReal 2 - depthIdeal 2) by ring,
    ← depthDev_flow]
  exact hsel

open Classical in
/-- **A table checked against the pass's equation is the pass's** (`ChainPass.charge_unique` on `depthPass`). -/
theorem depth_charge_unique :
    ∀ k < 3, depthPass.charge k () = if k = 0 then 3 / 16 else if k = 1 then 7 / 64 else 1 / 64 := by
  obtain ⟨p0, p1, p2⟩ := depth_preacts
  obtain ⟨n0, -, -⟩ := depth_quarter_gates
  have g1 : ¬ NoGateOn rectifierModes.selector (1 / 8) (Metric.closedBall (1 / 8) (3 / 16)) := fun h => by
    have h' := ((rectifier_noGate_iff _ _).1 h).1 (by norm_num); norm_num at h'
  have n2 : NoGateOn rectifierModes.selector (5 / 8) (Metric.closedBall (5 / 8) (13 / 64)) :=
    (rectifier_noGate_iff _ _).2 ⟨fun _ => by norm_num, fun h => absurd h (by norm_num)⟩
  have h := depthPass.charge_unique 3
    (fun k _ => if k = 0 then 3 / 16 else if k = 1 then 7 / 64 else 1 / 64) (by
      intro k hk i _
      show (if k = 0 then (3 / 16 : ℝ) else if k = 1 then 7 / 64 else 1 / 64) =
        |depthContact k| + if NoGateOn rectifierModes.selector (depthIdeal k + depthBias k)
          (Metric.closedBall (depthIdeal k + depthBias k)
            (∑ j ∈ Finset.range k, ∑ l ∈ (Finset.univ : Finset Unit), |depthRow k j| *
              (if j = 0 then (3 / 16 : ℝ) else if j = 1 then 7 / 64 else 1 / 64))) then 0 else
            (∑ j ∈ Finset.range k, ∑ l ∈ (Finset.univ : Finset Unit), |depthRow k j| *
              (if j = 0 then (3 / 16 : ℝ) else if j = 1 then 7 / 64 else 1 / 64)) / 2
      interval_cases k
      · rw [p0, Finset.sum_range_zero, if_pos n0]; norm_num [depthContact]
      · rw [p1, show (∑ j ∈ Finset.range 1, ∑ l ∈ (Finset.univ : Finset Unit), |depthRow 1 j| *
            (if j = 0 then (3 / 16 : ℝ) else if j = 1 then 7 / 64 else 1 / 64)) = 3 / 16 by
              norm_num [Finset.sum_range_succ, depthRow], if_neg g1]
        norm_num [depthContact]
      · rw [p2, show (∑ j ∈ Finset.range 2, ∑ l ∈ (Finset.univ : Finset Unit), |depthRow 2 j| *
            (if j = 0 then (3 / 16 : ℝ) else if j = 1 then 7 / 64 else 1 / 64)) = 13 / 64 by
              norm_num [Finset.sum_range_succ, depthRow], if_pos n2]
        norm_num [depthContact])
  exact fun k hk => (h k hk () (Finset.mem_univ _)).symm

open Classical in
/-- **The pass's bands lie under a dominating quarter table** (`ChainPass.least` on `depthPass`). -/
theorem depth_least :
    depthPass.band 1 () ≤ 1 / 4 ∧ depthPass.band 2 () ≤ 1 / 4 ∧ depthPass.band 3 () ≤ 1 / 4 ∧
      depthPass.charge 1 () ≤ 9 / 64 := by
  obtain ⟨p0, p1, p2⟩ := depth_preacts
  obtain ⟨n0, g1, n2⟩ := depth_quarter_gates
  have hc : ∀ k < 3, ∀ i ∈ depthPass.C,
      depthPass.chargeAt k i (depthQuarterBand k i) ≤ depthQuarterCharge k i := by
    intro k hk i _
    show |depthContact k| + (if NoGateOn rectifierModes.selector (depthIdeal k + depthBias k)
      (Metric.closedBall (depthIdeal k + depthBias k) (if k = 0 then (0 : ℝ) else 1 / 4)) then 0
      else (if k = 0 then (0 : ℝ) else 1 / 4) / 2) ≤
        if k = 0 then (3 / 16 : ℝ) else if k = 1 then 9 / 64 else 1 / 64
    interval_cases k
    · rw [p0, if_pos rfl, if_pos n0]; norm_num [depthContact]
    · rw [p1, if_neg (by norm_num : ¬ (1 : ℕ) = 0), if_neg g1]; norm_num [depthContact]
    · rw [p2, if_neg (by norm_num : ¬ (2 : ℕ) = 0), if_pos n2]; norm_num [depthContact]
  obtain ⟨hb, hch⟩ := depthPass.least 3 depthQuarterBand depthQuarterCharge
    (fun _ _ a b hab => by show a / 2 ≤ b / 2; linarith)
    (fun k _ i _ => by show (0 : ℝ) ≤ (if k = 0 then (0 : ℝ) else 1 / 4) / 2; split_ifs <;> norm_num)
    depth_quarter_dominates hc
  refine ⟨(hb 1 (by norm_num) () (Finset.mem_univ _)).trans_eq (by norm_num [depthQuarterBand]),
    (hb 2 (by norm_num) () (Finset.mem_univ _)).trans_eq (by norm_num [depthQuarterBand]),
    (hb 3 le_rfl () (Finset.mem_univ _)).trans_eq (by norm_num [depthQuarterBand]),
    (hch 1 (by norm_num) () (Finset.mem_univ _)).trans_eq (by norm_num [depthQuarterCharge])⟩

/-- The depth chain's ideal stages, as a stage family on the store's values. -/
noncomputable def depthIdealStage (k : ℕ) (x : ℝ) : ℝ := max (x + depthBias k) 0

/-- The depth chain's realized stages: the ideal stage plus the stage's contact. -/
noncomputable def depthRealStage (k : ℕ) (x : ℝ) : ℝ := max (x + depthBias k) 0 + depthContact k

/-- **The fidelity law along the word on the depth chain with the ideal's own tail** (`Transducer.fidelity_along` over `[0, 1, 2]`): the three one-stage gaps contribute `1/8`, `1/64`, and `1/64`, bounding the realized output deviation `1/8` by `5/32`. -/
theorem depth_along :
    dist ((stageTransducer depthIdealStage).obs ((stageTransducer depthIdealStage).run 1 [0, 1, 2]))
        ((stageTransducer depthRealStage).obs ((stageTransducer depthRealStage).run 1 [0, 1, 2])) ≤
      5 / 32 ∧
    dist ((stageTransducer depthIdealStage).obs ((stageTransducer depthIdealStage).run 1 [0, 1, 2]))
        ((stageTransducer depthRealStage).obs ((stageTransducer depthRealStage).run 1 [0, 1, 2])) =
      1 / 8 := by
  have h := (stageTransducer depthIdealStage).fidelity_along (stageTransducer depthRealStage) id 1
    [0, 1, 2] (fun k => if k = 0 then 1 / 8 else 1 / 64) rfl (fun k hk => ?_)
  · refine ⟨h.trans_eq ?_, ?_⟩
    · norm_num [Finset.sum_range_succ]
    · norm_num [stageTransducer, Transducer.run, depthIdealStage, depthRealStage, depthBias,
        depthContact, max_def, Real.dist_eq]
  · simp only [List.length_cons, List.length_nil] at hk
    interval_cases k <;>
      norm_num [stageTransducer, Transducer.run, depthIdealStage, depthRealStage, depthBias,
        depthContact, max_def, Real.dist_eq]

/-- **The exact law along the word on the depth chain** (`Transducer.exact_along`): the realized output minus the ideal equals the sum of the three exact steps `-1/8`, `1/64`, and `-1/64`, where the last two cancel. -/
theorem depth_exact :
    (stageTransducer depthRealStage).obs ((stageTransducer depthRealStage).run 1 [0, 1, 2]) -
        (stageTransducer depthIdealStage).obs ((stageTransducer depthIdealStage).run 1 [0, 1, 2]) =
      ∑ k ∈ Finset.range 3, (if k = 0 then -1 / 8 else if k = 1 then 1 / 64 else -1 / 64 : ℝ) ∧
    ∑ k ∈ Finset.range 3, (if k = 0 then -1 / 8 else if k = 1 then 1 / 64 else -1 / 64 : ℝ) =
      -1 / 8 := by
  have h := (stageTransducer depthIdealStage).exact_along (stageTransducer depthRealStage) id 1
    [0, 1, 2] (fun k => if k = 0 then -1 / 8 else if k = 1 then 1 / 64 else -1 / 64) rfl
    (fun k hk => ?_)
  · exact ⟨h, by norm_num [Finset.sum_range_succ]⟩
  · simp only [List.length_cons, List.length_nil] at hk
    interval_cases k <;>
      norm_num [stageTransducer, Transducer.run, depthIdealStage, depthRealStage, depthBias,
        depthContact, max_def]

private lemma depth_stage01_vals :
    depthDev 0 0 = -3 / 16 ∧ depthDev 1 0 = 1 / 64 ∧ depthDev 1 (-3 / 16) = -7 / 64 ∧
    (depthRef 0 : ℝ → ℝ) 0 = 0 ∧ (depthRef 1 : ℝ → ℝ) 0 = 0 ∧ (depthRef 1 : ℝ → ℝ) (-3 / 16) = -3 / 32 :=
  ⟨by norm_num [depthDev, depthIdeal, depthBias, depthContact, max_def],
   by norm_num [depthDev, depthIdeal, depthBias, depthContact, max_def],
   by norm_num [depthDev, depthIdeal, depthBias, depthContact, max_def],
   map_zero _, map_zero _, by show depthSlope 1 * (-3 / 16) = -3 / 32; norm_num [depthSlope]⟩

/-- **The root's dividends on the depth chain** (`step_eq_dividends`). -/
theorem depth_dividends :
    depthDev 1 (flow depthDev 1 0 0) - depthRef 1 (flow depthDev 1 0 0) =
        Deciding.interaction (fun S => switchRun depthDev (fun k => depthRef k) S 2 0) {1} +
          Deciding.interaction (fun S => switchRun depthDev (fun k => depthRef k) S 2 0) {1, 0} ∧
      Deciding.interaction (fun S => switchRun depthDev (fun k => depthRef k) S 2 0) {1, 0} =
        -1 / 32 ∧
      depthDev 1 (flow depthDev 1 0 0) - depthRef 1 (flow depthDev 1 0 0) = -1 / 64 := by
  obtain ⟨d00, d10, d11, r0, -, r1⟩ := depth_stage01_vals
  have h := step_eq_dividends depthDev (fun k => (depthRef k : ℝ → ℝ)) id (n := 2) (k := 1) (by norm_num) 0
  have e : ∀ y : ℝ, flow (fun k => (depthRef k : ℝ → ℝ)) 2 (1 + 1) y = y := flow_self _ 2
  rw [e, e, show (Finset.range 1).powerset = {∅, {0}} by decide,
    Finset.sum_pair (Finset.singleton_ne_empty 0).symm] at h
  have h1 : flow depthDev 1 0 0 = -3 / 16 := by
    show flow depthDev (0 + 1) 0 0 = _; rw [flow_succ_left depthDev (Nat.zero_le 0), flow_self, d00]
  have joint : Deciding.interaction (fun S => switchRun depthDev (fun k => depthRef k) S 2 0) {1, 0} = -1 / 32 := by
    rw [Deciding.interaction_pair _ (by norm_num : (1 : ℕ) ≠ 0)]
    change depthDev 1 (depthDev 0 0) - depthDev 1 ((depthRef 0 : ℝ → ℝ) 0) -
      (depthRef 1 : ℝ → ℝ) (depthDev 0 0) + (depthRef 1 : ℝ → ℝ) ((depthRef 0 : ℝ → ℝ) 0) = -1 / 32
    simp [d00, d10, d11, r0, r1]; norm_num
  exact ⟨by simpa using h, joint, by rw [h1, d11, r1]; norm_num⟩

/-- **The same dividends, shared the other way** (`step_eq_dividends_first`). -/
theorem depth_dividends_first :
    depthDev 1 (depthDev 0 0) - depthDev 1 (depthRef 0 0) =
        Deciding.interaction (fun S => switchRun depthDev (fun k => depthRef k) S 2 0) {0} +
          Deciding.interaction (fun S => switchRun depthDev (fun k => depthRef k) S 2 0) {0, 1} ∧
      Deciding.interaction (fun S => switchRun depthDev (fun k => depthRef k) S 2 0) {0, 1} =
        -1 / 32 ∧
      depthDev 1 (depthDev 0 0) - depthDev 1 (depthRef 0 0) = -1 / 8 ∧
      depthDev 1 (depthRef 0 0) - depthRef 1 (depthRef 0 0) = 1 / 64 := by
  obtain ⟨d00, d10, d11, r0, r10, r1⟩ := depth_stage01_vals
  have h := step_eq_dividends_first depthDev (fun k => (depthRef k : ℝ → ℝ)) id (n := 2) (k := 0) (by norm_num) 0
  have e : ∀ y : ℝ, flow depthDev 2 (0 + 1) y = depthDev 1 y := fun y => by
    show flow depthDev (1 + 1) 1 y = _; rw [flow_succ_left depthDev (le_refl 1), flow_self]
  rw [e, e, flow_self, show (Finset.Ico (0 + 1) 2).powerset = {∅, {1}} by decide,
    Finset.sum_pair (Finset.singleton_ne_empty 1).symm] at h
  have joint : Deciding.interaction (fun S => switchRun depthDev (fun k => depthRef k) S 2 0) {0, 1} = -1 / 32 := by
    rw [Deciding.interaction_pair _ (by norm_num : (0 : ℕ) ≠ 1)]
    change depthDev 1 (depthDev 0 0) - (depthRef 1 : ℝ → ℝ) (depthDev 0 0) -
      depthDev 1 ((depthRef 0 : ℝ → ℝ) 0) + (depthRef 1 : ℝ → ℝ) ((depthRef 0 : ℝ → ℝ) 0) = -1 / 32
    simp [d00, d10, d11, r0, r1]; norm_num
  exact ⟨by simpa using h, joint, by rw [d00, d11, r0, d10]; norm_num, by rw [r0, d10, r10]; norm_num⟩

/-- **Obstruction for value-only event systems on the depth chain:** stage `0`'s reference chord reproduces stage `0` at the ideal start `1`, yet lies `11/16` away at the reachable state `1/16`, blocking a uniform event-system bound quantified over all reachable states. -/
theorem depth_uniform_gap :
    |(depthIdeal 1 + depthSlope 0 * (depthReal 1 - depthIdeal 0)) - depthIdealStage 0 (depthReal 1)| =
        11 / 16 ∧
      |(depthIdeal 1 + depthSlope 0 * (depthIdeal 0 - depthIdeal 0)) - depthIdealStage 0 (depthIdeal 0)| =
        0 := by
  obtain ⟨i1, i2, i3, r1, r2, r3⟩ := depth_values
  rw [i1, r1]
  norm_num [depthSlope, depthIdeal, depthIdealStage, depthBias, max_def]

/-- The depth chain as a graph: node `n` is the deviation at the output of stage `n`. -/
noncomputable def depthNode (n : ℕ) : ℝ := if n < 3 then depthReal (n + 1) - depthIdeal (n + 1) else 0

/-- Its reference coefficients: node `1` reads node `0` at the switch's slope `1/2`, node `2` reads
node `1` at the certified slope `1`. -/
noncomputable def depthEdge (n k : ℕ) : ℝ :=
  if n = 1 ∧ k = 0 then 1 / 2 else if n = 2 ∧ k = 1 then 1 else 0

/-- What each node adds beyond its reference rows. -/
noncomputable def depthInj (n : ℕ) : ℝ := depthNode n - ∑ k ∈ Finset.range n, depthEdge n k * depthNode k

/-- The injection bounds: each stage's contact, plus half the entering band at the switch. -/
noncomputable def depthInjBound (n : ℕ) : ℝ :=
  if n = 0 then 3 / 16 else if n = 1 then 7 / 64 else if n = 2 then 1 / 64 else 0

/-- The envelope those bounds build along the graph. -/
noncomputable def depthEnv (n : ℕ) : ℝ :=
  if n = 0 then 3 / 16 else if n = 1 then 13 / 64 else if n = 2 then 7 / 32 else 0

private lemma depth_env_and_inj :
    (∀ n, depthEnv n = depthInjBound n + ∑ k ∈ Finset.range n, |depthEdge n k| * depthEnv k) ∧
    (∀ n, |depthInj n| ≤ depthInjBound n) := by
  obtain ⟨i1, i2, i3, r1, r2, r3⟩ := depth_values
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rcases Nat.lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [depthEnv, depthInjBound, depthEdge, Finset.sum_range_succ] <;> norm_num
    · rw [Finset.sum_eq_zero fun k _ => by simp [depthEdge, show n ≠ 1 by omega, show n ≠ 2 by omega]]
      simp [depthEnv, depthInjBound, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]
  · rcases Nat.lt_or_ge n 3 with hn | hn
    · interval_cases n <;>
        simp [depthInj, depthInjBound, depthNode, depthEdge, Finset.sum_range_succ, i1, i2, i3, r1, r2, r3] <;>
        norm_num [abs_of_neg, abs_of_pos]
    · have h0 : depthInj n = 0 := by
        unfold depthInj
        rw [show depthNode n = 0 from if_neg (by omega),
          Finset.sum_eq_zero fun k _ => by simp [depthEdge, show n ≠ 1 by omega, show n ≠ 2 by omega], sub_zero]
      rw [h0, abs_zero]
      simp [depthInjBound, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]

/-- **The reverse identity at the exact adjoint on the depth chain**. -/
theorem depth_reverse :
    depthReal 3 - depthIdeal 3 =
        ∑ n ∈ Finset.range 3, (if n = 0 then 1 / 2 else 1) * depthInj n ∧
      |depthReal 3 - depthIdeal 3| ≤ 7 / 32 := by
  obtain ⟨henv, hinj⟩ := depth_env_and_inj
  have read : ∑ j ∈ Finset.range 3, (if j = 2 then (1 : ℝ) else 0) * depthNode j = depthReal 3 - depthIdeal 3 := by
    simp [Finset.sum_range_succ, depthNode]
  have resid : ∀ j ∈ Finset.range 3, ((if j = 2 then (1 : ℝ) else 0) +
      ∑ n ∈ (Finset.range 3).filter (fun n => j < n), (if n = 0 then 1 / 2 else 1) * depthEdge n j -
        (if j = 0 then 1 / 2 else 1)) = 0 := fun j hj => by
    rw [Finset.mem_range] at hj; interval_cases j <;> simp [depthEdge]
  have ident := reverse_identity_graph 3 depthNode depthInj (fun j => if j = 2 then 1 else 0)
    (fun n => if n = 0 then 1 / 2 else 1) depthEdge (fun n _ => by unfold depthInj; ring)
  have bound := reverse_bound_graph 3 depthNode depthInj (fun j => if j = 2 then 1 else 0)
    (fun n => if n = 0 then 1 / 2 else 1) depthInjBound depthEnv depthEdge (fun n k => |depthEdge n k|)
    (fun n => by unfold depthInj; ring) henv hinj (fun _ _ _ => le_rfl)
  have z1 : ∑ j ∈ Finset.range 3, ((if j = 2 then (1 : ℝ) else 0) +
      ∑ n ∈ (Finset.range 3).filter (fun n => j < n), (if n = 0 then 1 / 2 else 1) * depthEdge n j -
        (if j = 0 then 1 / 2 else 1)) * depthNode j = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [resid j hj, zero_mul]
  have z2 : ∑ j ∈ Finset.range 3, |(if j = 2 then (1 : ℝ) else 0) +
      ∑ n ∈ (Finset.range 3).filter (fun n => j < n), (if n = 0 then 1 / 2 else 1) * depthEdge n j -
        (if j = 0 then 1 / 2 else 1)| * depthEnv j = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [resid j hj, abs_zero, zero_mul]
  rw [read, z1, add_zero] at ident
  rw [read, z2, add_zero] at bound
  exact ⟨ident, bound.trans_eq (by norm_num [Finset.sum_range_succ, depthInjBound])⟩

/-- Covectors on the depth chain that are NOT the exact adjoint: `9/16` at stage `0` instead of `1/2`. -/
noncomputable def depthCovector (n : ℕ) : ℝ := if n = 0 then 9 / 16 else 1

/-- **The reverse identity and bound on the depth chain with approximate covectors**. -/
theorem depth_reverse_computed :
    depthReal 3 - depthIdeal 3 =
        ∑ n ∈ Finset.range 3, depthCovector n * depthInj n + -(1 / 16) * depthNode 0 ∧
      -(1 / 16) * depthNode 0 = 3 / 256 ∧
      |depthReal 3 - depthIdeal 3| ≤ 31 / 128 ∧ (7 / 32 : ℝ) < 31 / 128 := by
  obtain ⟨i1, -, -, r1, -, -⟩ := depth_values
  obtain ⟨henv, hinj⟩ := depth_env_and_inj
  have read : ∑ j ∈ Finset.range 3, (if j = 2 then (1 : ℝ) else 0) * depthNode j = depthReal 3 - depthIdeal 3 := by
    simp [Finset.sum_range_succ, depthNode]
  have resid : ∀ j ∈ Finset.range 3, ((if j = 2 then (1 : ℝ) else 0) +
      ∑ n ∈ (Finset.range 3).filter (fun n => j < n), depthCovector n * depthEdge n j -
        depthCovector j) = if j = 0 then -(1 / 16) else 0 := fun j hj => by
    rw [Finset.mem_range] at hj; interval_cases j <;> simp [depthEdge, depthCovector, Finset.filter]; norm_num
  have ident := reverse_identity_graph 3 depthNode depthInj (fun j => if j = 2 then 1 else 0)
    depthCovector depthEdge (fun n _ => by unfold depthInj; ring)
  have bound := reverse_bound_graph 3 depthNode depthInj (fun j => if j = 2 then 1 else 0)
    depthCovector depthInjBound depthEnv depthEdge (fun n k => |depthEdge n k|)
    (fun n => by unfold depthInj; ring) henv hinj (fun _ _ _ => le_rfl)
  have z1 : ∑ j ∈ Finset.range 3, ((if j = 2 then (1 : ℝ) else 0) +
      ∑ n ∈ (Finset.range 3).filter (fun n => j < n), depthCovector n * depthEdge n j -
        depthCovector j) * depthNode j = -(1 / 16) * depthNode 0 := by
    rw [Finset.sum_congr rfl fun j hj => by rw [resid j hj]]; simp
  have z2 : ∑ j ∈ Finset.range 3, |(if j = 2 then (1 : ℝ) else 0) +
      ∑ n ∈ (Finset.range 3).filter (fun n => j < n), depthCovector n * depthEdge n j -
        depthCovector j| * depthEnv j = 1 / 16 * depthEnv 0 := by
    rw [Finset.sum_congr rfl fun j hj => by rw [resid j hj]]; simp [Finset.sum_range_succ, abs_of_pos]
  rw [read, z1] at ident; rw [read, z2] at bound
  exact ⟨ident, by simp [depthNode, r1, i1]; norm_num,
    bound.trans_eq (by norm_num [Finset.sum_range_succ, depthInjBound, depthCovector, depthEnv]), by norm_num⟩

end VerificationKernel.Mechanics.Recovered.SoundBand
end
