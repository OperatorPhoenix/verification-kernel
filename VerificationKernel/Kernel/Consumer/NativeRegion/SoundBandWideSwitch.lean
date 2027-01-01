import VerificationKernel.Kernel.Consumer.NativeRegion.SoundBandChainPass

/-! Two-element wide rectifier chains, wide chains with mode switches, and jumping selectors. -/

section
namespace VerificationKernel.Mechanics.Recovered.SoundBand
open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-! The wide chain: two stages of two rectifier elements each, where each stage's charge sums over its elements. -/

/-- The wide chain's deviation stages about its ideal trajectory. -/
noncomputable def wideDev : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, y => (max (1 + y.1) 0 + 1 / 8 - 1, max (1 + y.2) 0 + 1 / 4 - 1)
  | _, y => (max (1 + y.1 + 1 / 4 * (1 + y.2)) 0 + 1 / 16 - 5 / 4,
      max (1 / 2 - (1 + y.1)) 0 + 1 / 32)

/-- Its reference stages: the frame's slopes at the ideal trajectory. -/
noncomputable def wideRef : ℕ → ℝ × ℝ →+ ℝ × ℝ
  | 0 => AddMonoidHom.id _
  | _ =>
    { toFun := fun y => (y.1 + 1 / 4 * y.2, 0)
      map_zero' := by simp
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_
        · show a.1 + b.1 + 1 / 4 * (a.2 + b.2) = a.1 + 1 / 4 * a.2 + (b.1 + 1 / 4 * b.2)
          ring
        · show (0 : ℝ) = 0 + 0
          ring }

/-- The read's rows: element `false` is the first, `true` the second. -/
noncomputable def wideRow : ℕ → Bool → ℝ
  | 0, b => cond b (1 / 4) 1
  | _, _ => 1

/-- The elementwise contact bounds. -/
noncomputable def wideDefect : ℕ → Bool → ℝ
  | 0, b => cond b (1 / 4) (1 / 8)
  | _, b => cond b (1 / 32) (1 / 16)

/-- The two elements of a stage. -/
noncomputable def wideCoord (b : Bool) : ℝ × ℝ →+ ℝ :=
  cond b (AddMonoidHom.snd ℝ ℝ) (AddMonoidHom.fst ℝ ℝ)

/-- The read: the sum of the two outputs. -/
noncomputable def wideRead : ℝ × ℝ →+ ℝ := AddMonoidHom.fst ℝ ℝ + AddMonoidHom.snd ℝ ℝ

/-- The wide chain's realized deviations after each stage. -/
theorem wide_flow : flow wideDev 1 0 0 = (1 / 8, 1 / 4) ∧ flow wideDev 2 0 0 = (1 / 4, 1 / 32) := by
  have h1 : flow wideDev 1 0 0 = (1 / 8, 1 / 4) := by
    show flow wideDev (0 + 1) 0 0 = _
    rw [flow_succ_left wideDev (Nat.zero_le 0), flow_self]
    refine Prod.ext ?_ ?_ <;> norm_num [wideDev]
  refine ⟨h1, ?_⟩
  show flow wideDev (1 + 1) 0 0 = _
  rw [flow_succ_left wideDev (Nat.zero_le 1), h1]
  refine Prod.ext ?_ ?_ <;> norm_num [wideDev, max_def]

/-- **Attained elementwise band on the wide chain** (`reference_read_fan`): the realized deviation read `9/32` attains the exact elementwise weighted contact sum `9/32`, strictly tighter than the stage-max bound `7/16`. -/
theorem wide_band :
    wideRead (flow wideDev 2 0 0) = 9 / 32 ∧
      |wideRead (flow wideDev 2 0 0)| ≤
        ∑ k ∈ Finset.range 2, ∑ b : Bool, |wideRow k b| * wideDefect k b ∧
      ∑ k ∈ Finset.range 2, ∑ b : Bool, |wideRow k b| * wideDefect k b = 9 / 32 ∧
      ∑ k ∈ Finset.range 2, ∑ b : Bool, |wideRow k b| * wideDefect k b <
        ∑ k ∈ Finset.range 2,
          max (wideDefect k false) (wideDefect k true) * ∑ b : Bool, |wideRow k b| := by
  obtain ⟨h1, h2⟩ := wide_flow
  have hband := (reference_read_fan Finset.univ wideDev wideRef 2 wideRead wideCoord wideRow
    wideDefect (fun k hk y => ?_) (fun k hk b _ => ?_)).2
  · refine ⟨?_, hband, ?_, ?_⟩
    · rw [h2]
      show (1 / 4 : ℝ) + 1 / 32 = 9 / 32
      norm_num
    · norm_num [Finset.sum_range_succ, wideRow, wideDefect]
    · norm_num [Finset.sum_range_succ, wideRow, wideDefect]
  · interval_cases k
    · show wideRead (flow (fun k => wideRef k) (1 + 1) 1 y) = _
      rw [flow_succ_left _ (le_refl 1), flow_self]
      show y.1 + 1 / 4 * y.2 + 0 = _
      simp [wideRow, wideCoord]
      ring
    · rw [flow_self]
      show y.1 + y.2 = _
      simp [wideRow, wideCoord]
      ring
  · interval_cases k
    · rw [flow_self]
      cases b <;> norm_num [wideCoord, wideRef, wideDev, wideDefect]
    · rw [h1]
      cases b <;> norm_num [wideCoord, wideRef, wideDev, wideDefect, max_def]

/-- A computed row for the wide chain's stage `0`: `(1, 5/16)`, where the read's own row through the
reference is `(1, 1/4)` (`wideRow`): a backward pass with an error of `1/16` in one coordinate. -/
noncomputable def wideRowComputed : ℕ → Bool → ℝ
  | 0, b => cond b (5 / 16) 1
  | _, _ => 1

/-- The covectors with that row: the read at the output, the computed row after stage `0`. -/
noncomputable def wideCovector : ℕ → ℝ × ℝ →+ ℝ
  | 1 => AddMonoidHom.fst ℝ ℝ + (AddMonoidHom.mulLeft (5 / 16 : ℝ)).comp (AddMonoidHom.snd ℝ ℝ)
  | _ => wideRead

/-- **Wide-chain read band with an approximate computed row** (`reverse_read_fan`): the read `9/32` splits into the computed rows' reading `19/64` plus the adjoint residual `-1/64`, bounded by `5/16` versus the exact row's `9/32`. -/
theorem wide_reverse_band :
    wideRead (flow wideDev 2 0 0) =
        -∑ k ∈ Finset.range 2, ∑ b : Bool, wideRowComputed k b *
            wideCoord b (wideRef k (flow wideDev k 0 0) - wideDev k (flow wideDev k 0 0)) +
          ∑ k ∈ Finset.range 2, (wideCovector (k + 1) (wideRef k (flow wideDev k 0 0)) -
            wideCovector k (flow wideDev k 0 0)) ∧
      ∑ k ∈ Finset.range 2, (wideCovector (k + 1) (wideRef k (flow wideDev k 0 0)) -
          wideCovector k (flow wideDev k 0 0)) = -(1 / 64) ∧
      |wideRead (flow wideDev 2 0 0)| ≤ 5 / 16 ∧ (9 / 32 : ℝ) < 5 / 16 := by
  obtain ⟨h1, -⟩ := wide_flow
  have h0 : flow wideDev 0 0 0 = 0 := flow_self wideDev 0 0
  have res : ∑ k ∈ Finset.range 2, (wideCovector (k + 1) (wideRef k (flow wideDev k 0 0)) -
      wideCovector k (flow wideDev k 0 0)) = -(1 / 64) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
    simp [wideCovector, wideRef, wideRead]
    norm_num
  have resabs : ∑ k ∈ Finset.range 2, |wideCovector (k + 1) (wideRef k (flow wideDev k 0 0)) -
      wideCovector k (flow wideDev k 0 0)| = 1 / 64 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
    simp [wideCovector, wideRef, wideRead]
    norm_num [abs_of_neg]
  have fan := reverse_read_fan Finset.univ wideDev wideRef 2 wideRead wideCovector wideCoord
    wideRowComputed wideDefect (fun _ => rfl) (fun k hk y => ?_) (fun k hk b _ => ?_)
  · refine ⟨fan.1, res, ?_, by norm_num⟩
    have hb := fan.2
    rw [resabs] at hb
    refine hb.trans_eq ?_
    norm_num [Finset.sum_range_succ, wideRowComputed, wideDefect]
  · interval_cases k
    · show y.1 + 5 / 16 * y.2 = _
      simp [wideRowComputed, wideCoord]
      ring
    · show y.1 + y.2 = _
      simp [wideRowComputed, wideCoord]
      ring
  · interval_cases k
    · rw [flow_self]
      cases b <;> norm_num [wideCoord, wideRef, wideDev, wideDefect]
    · rw [h1]
      cases b <;> norm_num [wideCoord, wideRef, wideDev, wideDefect, max_def]

/-! The wide chain with a switch: two stages of two rectifier elements where element `true` of stage `1` switches, certified through the pass. -/

/-- The wide switch chain's contacts. -/
noncomputable def wsContact : ℕ → Bool → ℝ
  | 0, b => cond b (1 / 4) (-1 / 8)
  | _, b => cond b (1 / 32) (1 / 16)

/-- Its ideal pre-activations: `1, 1` at stage `0`, `5/4, -1/16` at stage `1`; at the output the ideal
values of its two reads, the sum `5/4` and the second output `0`. -/
noncomputable def wsIdeal : ℕ → Bool → ℝ
  | 0, _ => 1
  | 1, b => cond b (-1 / 16) (5 / 4)
  | _, b => cond b 0 (5 / 4)

/-- The first element of stage `1` reads `y₁ + y₂ / 4`. -/
noncomputable def wsRead1 : ℝ × ℝ →+ ℝ where
  toFun := fun y => y.1 + 1 / 4 * y.2
  map_zero' := by simp
  map_add' := fun a b => by
    show a.1 + b.1 + 1 / 4 * (a.2 + b.2) = a.1 + 1 / 4 * a.2 + (b.1 + 1 / 4 * b.2)
    ring

/-- The pre-activation deviations, read from the deviation entering each stage; at stage `2` the reads
are the sum of the two outputs and the second output. -/
noncomputable def wsPre : ℕ → Bool → ℝ × ℝ →+ ℝ
  | 0, b => wideCoord b
  | 1, b => cond b (-AddMonoidHom.fst ℝ ℝ) wsRead1
  | _, b => cond b (AddMonoidHom.snd ℝ ℝ) wideRead

/-- The realized deviation stages: two rectifier elements, each with its contact. -/
noncomputable def wsDev (k : ℕ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (max (wsIdeal k false + wsPre k false y) 0 + wsContact k false - max (wsIdeal k false) 0,
    max (wsIdeal k true + wsPre k true y) 0 + wsContact k true - max (wsIdeal k true) 0)

/-- The reference stages: the identity at stage `0`; at stage `1` the first element's frame slope `1` and
the switch's chord slope `1/2`. -/
noncomputable def wsRef : ℕ → ℝ × ℝ →+ ℝ × ℝ
  | 0 => AddMonoidHom.id _
  | _ =>
    { toFun := fun y => (y.1 + 1 / 4 * y.2, 1 / 2 * -y.1)
      map_zero' := by simp
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_
        · show a.1 + b.1 + 1 / 4 * (a.2 + b.2) = a.1 + 1 / 4 * a.2 + (b.1 + 1 / 4 * b.2)
          ring
        · show 1 / 2 * -(a.1 + b.1) = 1 / 2 * -a.1 + 1 / 2 * -b.1
          ring }

/-- The rows of the reads through the reference stages. -/
noncomputable def wsRow : ℕ → Bool → ℕ → Bool → ℝ
  | 1, false, _, l => cond l (1 / 4) 1
  | 1, true, _, l => cond l 0 (-1)
  | _, false, 0, l => cond l (1 / 4) (1 / 2)
  | _, true, 0, l => cond l 0 (-1 / 2)
  | _, false, _, _ => 1
  | _, true, _, l => cond l 1 0

/-- **The wide switch chain as a `ChainPass` instance.** -/
noncomputable def wsPass : ChainPass (ℝ × ℝ) Bool Bool where
  C := Finset.univ
  dev := wsDev
  ref := wsRef
  coord := wideCoord
  pre := wsPre
  ideal := wsIdeal
  sel := fun _ _ => rectifierModes.selector
  row := wsRow
  defect := fun k b => |wsContact k b|
  gate := fun _ _ B => B / 2

open Classical in
/-- **The pass on the wide switch chain, computed**. -/
theorem ws_pass :
    wsPass.band 0 false = 0 ∧ wsPass.band 0 true = 0 ∧ wsPass.band 1 false = 3 / 16 ∧
      wsPass.band 1 true = 1 / 8 ∧ wsPass.band 2 false = 9 / 32 ∧ wsPass.band 2 true = 5 / 32 ∧
      ¬ wsPass.Switch 0 false ∧ ¬ wsPass.Switch 0 true ∧ ¬ wsPass.Switch 1 false ∧ wsPass.Switch 1 true ∧
      ¬ wsPass.Switch 2 false := by
  have ca : ∀ k b B, wsPass.chargeAt k b B = |wsContact k b| +
      if NoGateOn rectifierModes.selector (wsIdeal k b) (Metric.closedBall (wsIdeal k b) B) then 0 else B / 2 := fun _ _ _ => rfl
  have ba : ∀ k b, wsPass.band k b = ∑ j ∈ Finset.range k,
      (|wsRow k b j true| * wsPass.charge j true + |wsRow k b j false| * wsPass.charge j false) := fun k b => by
    show (∑ j ∈ Finset.range k, ∑ l ∈ (Finset.univ : Finset Bool), |wsRow k b j l| * wsPass.charge j l) = _
    simp only [Fintype.sum_bool]
  have sw : ∀ k b, wsPass.Switch k b ↔ ¬ NoGateOn rectifierModes.selector (wsIdeal k b)
      (Metric.closedBall (wsIdeal k b) (wsPass.band k b)) := fun _ _ => Iff.rfl
  have n1 : NoGateOn rectifierModes.selector 1 (Metric.closedBall 1 0) :=
    (rectifier_noGate_iff _ _).2 ⟨fun _ => by norm_num, fun h => absurd h (by norm_num)⟩
  have nf : NoGateOn rectifierModes.selector (5 / 4) (Metric.closedBall (5 / 4) (3 / 16)) :=
    (rectifier_noGate_iff _ _).2 ⟨fun _ => by norm_num, fun h => absurd h (by norm_num)⟩
  have gt : ¬ NoGateOn rectifierModes.selector (-1 / 16) (Metric.closedBall (-1 / 16) (1 / 8)) := fun h => by
    have h' := ((rectifier_noGate_iff _ _).1 h).2 (by norm_num); norm_num at h'
  have b0 : ∀ b, wsPass.band 0 b = 0 := fun b => by rw [ba 0 b, Finset.sum_range_zero]
  have c0f : wsPass.charge 0 false = 1 / 8 := by
    rw [ChainPass.charge_eq, ca, b0, show wsIdeal 0 false = 1 from rfl, if_pos n1]; norm_num [wsContact]
  have c0t : wsPass.charge 0 true = 1 / 4 := by
    rw [ChainPass.charge_eq, ca, b0, show wsIdeal 0 true = 1 from rfl, if_pos n1]; norm_num [wsContact]
  have b1f : wsPass.band 1 false = 3 / 16 := by rw [ba 1 false, Finset.sum_range_one, c0f, c0t]; norm_num [wsRow]
  have b1t : wsPass.band 1 true = 1 / 8 := by rw [ba 1 true, Finset.sum_range_one, c0f, c0t]; norm_num [wsRow]
  have c1f : wsPass.charge 1 false = 1 / 16 := by
    rw [ChainPass.charge_eq, ca, b1f, show wsIdeal 1 false = 5 / 4 from rfl, if_pos nf]; norm_num [wsContact]
  have c1t : wsPass.charge 1 true = 3 / 32 := by
    rw [ChainPass.charge_eq, ca, b1t, show wsIdeal 1 true = -1 / 16 from rfl, if_neg gt]; norm_num [wsContact]
  have b2f : wsPass.band 2 false = 9 / 32 := by
    rw [ba 2 false, Finset.sum_range_succ, Finset.sum_range_one, c0f, c0t, c1f, c1t]; norm_num [wsRow]
  have b2t : wsPass.band 2 true = 5 / 32 := by
    rw [ba 2 true, Finset.sum_range_succ, Finset.sum_range_one, c0f, c0t, c1f, c1t]; norm_num [wsRow]
  have no : NoGateOn rectifierModes.selector (5 / 4) (Metric.closedBall (5 / 4) (9 / 32)) :=
    (rectifier_noGate_iff _ _).2 ⟨fun _ => by norm_num, fun h => absurd h (by norm_num)⟩
  exact ⟨b0 false, b0 true, b1f, b1t, b2f, b2t,
    by rw [sw, b0, show wsIdeal 0 false = 1 from rfl, not_not]; exact n1,
    by rw [sw, b0, show wsIdeal 0 true = 1 from rfl, not_not]; exact n1,
    by rw [sw, b1f, show wsIdeal 1 false = 5 / 4 from rfl, not_not]; exact nf,
    by rw [sw, b1t, show wsIdeal 1 true = -1 / 16 from rfl]; exact gt,
    by rw [sw, b2f, show wsIdeal 2 false = 5 / 4 from rfl, not_not]; exact no⟩

/-- The wide switch chain's rows are the rows of its reads (the pass's first premise). -/
theorem ws_rows : ∀ k ≤ 2, ∀ i ∈ wsPass.C, ∀ j < k, ∀ y : ℝ × ℝ,
    wsPass.pre k i (flow (fun k => wsPass.ref k) k (j + 1) y) =
      ∑ l ∈ wsPass.C, wsPass.row k i j l * wsPass.coord l y := fun k hk i _ j hj y => by
  show wsPre k i (flow (fun k => (wsRef k : ℝ × ℝ → ℝ × ℝ)) k (j + 1) y) =
    ∑ l ∈ (Finset.univ : Finset Bool), wsRow k i j l * wideCoord l y
  rw [Fintype.sum_bool]
  interval_cases k <;> interval_cases j <;> cases i
  · show y.1 + 1 / 4 * y.2 = 1 / 4 * y.2 + 1 * y.1; ring
  · show -y.1 = 0 * y.2 + -1 * y.1; ring
  · show (y.1 + 1 / 4 * y.2) + 1 / 2 * -y.1 = 1 / 4 * y.2 + 1 / 2 * y.1; ring
  · show 1 / 2 * -y.1 = 0 * y.2 + -1 / 2 * y.1; ring
  · show y.1 + y.2 = 1 * y.2 + 1 * y.1; ring
  · show y.2 = 1 * y.2 + 0 * y.1; ring

open Classical in
/-- The wide switch chain's reference slopes are the slopes its pass derives (`rectifierSlope`). -/
theorem ws_ref : ∀ k < 2, ∀ i (y : ℝ × ℝ),
    wideCoord i (wsRef k y) = rectifierSlope (wsIdeal k i) (wsPass.band k i) * wsPre k i y := by
  obtain ⟨-, -, -, -, -, -, s0f, s0t, s1f, s1t, -⟩ := ws_pass
  have sw : ∀ k b, wsPass.Switch k b ↔ ¬ NoGateOn rectifierModes.selector (wsIdeal k b)
      (Metric.closedBall (wsIdeal k b) (wsPass.band k b)) := fun _ _ => Iff.rfl
  rw [sw, not_not] at s0f s0t s1f; rw [sw] at s1t
  intro k hk i y; unfold rectifierSlope
  interval_cases k <;> cases i
  · rw [if_pos s0f, if_pos (by norm_num [wsIdeal])]; show y.1 = 1 * y.1; ring
  · rw [if_pos s0t, if_pos (by norm_num [wsIdeal])]; show y.2 = 1 * y.2; ring
  · rw [if_pos s1f, if_pos (by norm_num [wsIdeal])]; show y.1 + 1 / 4 * y.2 = 1 * (y.1 + 1 / 4 * y.2); ring
  · rw [if_neg s1t]; rfl

/-- Each element of the wide switch chain is charged within the pass's charge on the band's region (the
pass's second premise), by the rectifier's own charge at its band (`rectifier_charge`). -/
theorem ws_charges : ∀ k < 2, ∀ y : ℝ × ℝ, (∀ l ∈ wsPass.C, |wsPass.pre k l y| ≤ wsPass.band k l) →
    ∀ i ∈ wsPass.C, |wsPass.coord i (wsPass.ref k y - wsPass.dev k y)| ≤ wsPass.charge k i := by
  intro k hk y hy i _
  have hp : |wsPre k i y| ≤ wsPass.band k i := hy i (Finset.mem_univ _)
  rw [ChainPass.charge_eq]
  have hdev : wideCoord i (wsDev k y) =
      max (wsIdeal k i + wsPre k i y) 0 + wsContact k i - max (wsIdeal k i) 0 := by
    cases i <;> rfl
  show |wideCoord i (wsRef k y - wsDev k y)| ≤ _
  rw [map_sub, ws_ref k hk i y, hdev]
  exact rectifier_charge _ _ _ _ hp

/-- **Multi-coordinate chain with a switch certified by the pass** (`ChainPass.sound` on `wsPass`): stage `1` element `true` switches while element `false` is certified, bounding both output reads `3/32` by `9/32` and `5/32` and certifying the output sign decision against ideal `5/4`. -/
theorem wide_switch :
    wsPass.Switch 1 true ∧ ¬ wsPass.Switch 1 false ∧
      rectifierModes.selector (wsIdeal 1 true + wsPre 1 true (flow wsDev 1 0 0)) ≠
        rectifierModes.selector (wsIdeal 1 true) ∧
      rectifierModes.selector (wsIdeal 1 false + wsPre 1 false (flow wsDev 1 0 0)) =
        rectifierModes.selector (wsIdeal 1 false) ∧
      wsPre 1 false (flow wsDev 1 0 0) = -1 / 16 ∧
      wideRead (flow wsDev 2 0 0) = 3 / 32 ∧ |wideRead (flow wsDev 2 0 0)| ≤ 9 / 32 ∧
      |(flow wsDev 2 0 0).2| ≤ 5 / 32 ∧
      rectifierModes.selector (5 / 4 + wideRead (flow wsDev 2 0 0)) = rectifierModes.selector (5 / 4) := by
  obtain ⟨-, -, -, -, b2f, b2t, -, -, s1f, s1t, s2f⟩ := ws_pass
  obtain ⟨hb, hm⟩ := wsPass.sound 2 ws_rows ws_charges
  have h1 : flow wsDev 1 0 0 = (-1 / 8, 1 / 4) := by
    show flow wsDev (0 + 1) 0 0 = _
    rw [flow_succ_left wsDev (Nat.zero_le 0), flow_self]
    refine Prod.ext ?_ ?_ <;> norm_num [wsDev, wsIdeal, wsPre, wsContact, wideCoord, max_def]
  have h2 : flow wsDev 2 0 0 = (0, 3 / 32) := by
    show flow wsDev (1 + 1) 0 0 = _
    rw [flow_succ_left wsDev (Nat.zero_le 1), h1]
    refine Prod.ext ?_ ?_
    · show max (5 / 4 + (-1 / 8 + 1 / 4 * (1 / 4))) 0 + 1 / 16 - max (5 / 4) 0 = (0 : ℝ)
      norm_num [max_def]
    · show max (-1 / 16 + -(-1 / 8)) 0 + 1 / 32 - max (-1 / 16) 0 = (3 / 32 : ℝ)
      norm_num [max_def]
  refine ⟨s1t, s1f, ?_, hm 1 (by norm_num) false (Finset.mem_univ _) s1f, ?_, ?_, ?_, ?_,
    hm 2 le_rfl false (Finset.mem_univ _) s2f⟩
  · rw [h1]
    show decide (0 < (-1 / 16 : ℝ) + -(-1 / 8)) ≠ decide (0 < (-1 / 16 : ℝ))
    rw [decide_eq_true (by norm_num), decide_eq_false (by norm_num)]
    exact Bool.false_ne_true.symm
  · rw [h1]
    show (-1 / 8 : ℝ) + 1 / 4 * (1 / 4) = -1 / 16
    norm_num
  · rw [h2]
    show (0 : ℝ) + 3 / 32 = 3 / 32
    norm_num
  · rw [← b2f]
    exact hb 2 le_rfl false (Finset.mem_univ _)
  · rw [← b2t]
    exact hb 2 le_rfl true (Finset.mem_univ _)


end VerificationKernel.Mechanics.Recovered.SoundBand
end
