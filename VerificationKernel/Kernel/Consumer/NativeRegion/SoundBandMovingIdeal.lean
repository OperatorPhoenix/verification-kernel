import VerificationKernel.Kernel.Consumer.NativeRegion.SoundBandRectifierModes

/-! One-coordinate rounded rectifier stores, gap reads, and moving-ideal decaying stores. -/

section
namespace VerificationKernel.Mechanics.Recovered.SoundBand
open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-! Inhabitants of the fidelity-law structures in one coordinate via a rounded rectifier store. -/

/-- The rectifier followed by a rounding map `ρ`, as a two-mode system: its selector reads the sign
of its own pre-activation, as the ideal's does. -/
noncomputable def roundedModes (ρ : ℝ → ℝ) : ModeSystem ℝ Unit Bool where
  selector := fun z => decide (0 < z)
  step := fun m z _ => ρ (cond m z 0)

/-- Its step is the rounded rectifier. -/
theorem roundedModes_next (ρ : ℝ → ℝ) (z : ℝ) : (roundedModes ρ).next z () = ρ (max z 0) := by
  show ρ (cond (decide (0 < z)) z 0) = ρ (max z 0)
  by_cases h : 0 < z
  · rw [decide_eq_true h, max_eq_left h.le, cond_true]
  · rw [decide_eq_false h, max_eq_right (not_lt.1 h), cond_false]

/-- The rounded rectifier as a transducer observed by its value. -/
noncomputable abbrev roundedT (ρ : ℝ → ℝ) : Transducer ℝ Unit Unit ℝ :=
  (roundedModes ρ).toTransducer (fun _ _ => ()) id

/-- **A rounded rectifier store is a weighted chain:** if the rounding preserves `[0, 1]` and moves values by at most `δ`, then it forms a bounded-defect simulation of the rectifier with defect `δ` per event and unit sensitivity (`rectifierT_run_lip`). -/
noncomputable def roundedStore (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 0 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 0 ≤ ρ y ∧ ρ y ≤ 1) :
    WeightedChain rectifierT (roundedT ρ) where
  Inv := fun t => 0 ≤ t ∧ t ≤ 1
  embed := id
  Dom := fun _ => True
  disp := fun x y => |x - y|
  defect := fun _ => δ
  inv_step := fun t e ht => by
    cases e
    show 0 ≤ (roundedModes ρ).next t () ∧ (roundedModes ρ).next t () ≤ 1
    rw [roundedModes_next, max_eq_left ht.1]
    exact (hρ t ht.1 ht.2).2
  obs_embed := fun _ _ => rfl
  dom_ideal := fun _ _ _ => trivial
  dom_real := fun _ _ _ => trivial
  defect_step := fun t e ht => by
    cases e
    show |rectifierModes.next t () - (roundedModes ρ).next t ()| ≤ δ
    rw [rectifierModes_next, roundedModes_next, max_eq_left ht.1, abs_sub_comm]
    exact (hρ t ht.1 ht.2).1
  lip := fun v x y _ _ => by
    show dist (rectifierT.run x v) (rectifierT.run y v) ≤ |x - y|
    rw [Real.dist_eq]
    exact rectifierT_run_lip v x y

/-- **The rounded store as a mode-fidelity simulation**: both selectors read the sign of the
observed value, so the store is an instance of the unified object. -/
noncomputable def roundedFidelity (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 0 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 0 ≤ ρ y ∧ ρ y ≤ 1) :
    ModeFidelity rectifierModes (roundedModes ρ) (fun _ _ => ()) (fun _ _ => ()) id id :=
  (roundedStore ρ δ hρ).toModeFidelity (fun z => decide (0 < z)) (fun _ => rfl) (fun _ => rfl)

/-- **A rounded store preserves its sign while its band stays below its margin** (`WeightedChain.chain_mode_agreement` with `rectifier_noGate_iff`): from a positive state `t ∈ [0, 1]`, any word whose accumulated band stays below `t` preserves the ideal mode. -/
theorem rounded_store_mode (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 0 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 0 ≤ ρ y ∧ ρ y ≤ 1) (w : List Unit) {t : ℝ}
    (ht : 0 ≤ t ∧ t ≤ 1) (hpos : 0 < t) (hband : (w.map fun _ => δ).sum < t) :
    (roundedModes ρ).selector ((roundedModes ρ).run t w) =
      rectifierModes.selector (rectifierModes.run t w) := by
  have hrun : rectifierModes.run t w = t :=
    (rectifierModes.toTransducer_run (fun _ _ => ()) id t w).symm.trans
      (rectifierT_run_of_nonneg ht.1 w)
  refine (roundedStore ρ δ hρ).chain_mode_agreement (fun z => decide (0 < z)) (fun _ => rfl)
    (fun _ => rfl) w ht ?_
  show NoGateOn rectifierModes.selector (rectifierModes.run t w)
    (Metric.closedBall (rectifierModes.run t w) ((w.map fun _ => δ).sum))
  rw [hrun]
  exact (rectifier_noGate_iff t _).2 ⟨fun _ => hband, fun hle => absurd hpos (not_lt.2 hle)⟩

/-- Flushing to zero below a quarter: a rounding of the unit interval with contact `1/4`. -/
noncomputable def flushQuarter (y : ℝ) : ℝ := if y < 1 / 4 then 0 else y

theorem flushQuarter_contact (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    |flushQuarter y - y| ≤ 1 / 4 ∧ 0 ≤ flushQuarter y ∧ flushQuarter y ≤ 1 := by
  unfold flushQuarter
  split_ifs with h
  · refine ⟨?_, le_rfl, zero_le_one⟩
    rw [zero_sub, abs_neg, abs_of_nonneg h0]
    exact h.le
  · refine ⟨?_, h0, h1⟩
    rw [sub_self, abs_zero]
    norm_num

/-- The store certified: from `1`, one event's band `1/4` is below the margin `1`, and the flushed
store reads the ideal's mode. -/
example : (roundedModes flushQuarter).selector ((roundedModes flushQuarter).run 1 [()]) =
    rectifierModes.selector (rectifierModes.run 1 [()]) :=
  rounded_store_mode flushQuarter (1 / 4) flushQuarter_contact [()] ⟨zero_le_one, le_rfl⟩ one_pos
    (by norm_num)

/-- The unified object inhabited: the store flushed to zero below a quarter is a `ModeFidelity`. -/
noncomputable example :
    ModeFidelity rectifierModes (roundedModes flushQuarter) (fun _ _ => ()) (fun _ _ => ()) id id :=
  roundedFidelity flushQuarter (1 / 4) flushQuarter_contact

/-- The mode law (i) on the rectifier: on the active frame the element is the map of the active mode
(`ModeSystem.next_eq_of_selector_const`, its premise discharged on the method's own selector). -/
example (z : ℝ) (hz : 0 < z) : rectifierModes.next z () = rectifierModes.step true z () :=
  rectifierModes.next_eq_of_selector_const (R := {x : ℝ | 0 < x}) (m := true)
    (fun _ hs => decide_eq_true hs) hz ()

/-- **A realized switch where the band reaches the margin:** starting from `1/8`, the ideal store remains active while the quarter-flushed store reads inactive after one event, exactly where the band `1/4` reaches the margin `1/8`. -/
theorem flushed_store_switch :
    (roundedModes flushQuarter).selector ((roundedModes flushQuarter).run (1 / 8) [()]) ≠
      rectifierModes.selector (rectifierModes.run (1 / 8) [()]) ∧
    ¬ NoGateOn rectifierModes.selector (1 / 8) (Metric.closedBall (1 / 8) (1 / 4)) := by
  constructor
  · show decide (0 < (roundedModes flushQuarter).next (1 / 8) ()) ≠
      decide (0 < rectifierModes.next (1 / 8) ())
    have hf : flushQuarter (1 / 8) = 0 := by
      unfold flushQuarter
      rw [if_pos (by norm_num)]
    rw [roundedModes_next, rectifierModes_next, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 8), hf,
      decide_eq_false (lt_irrefl _), decide_eq_true (by norm_num : (0 : ℝ) < 1 / 8)]
    exact Bool.false_ne_true
  · rw [rectifier_noGate_iff]
    intro h
    have h' := h.1 (by norm_num)
    norm_num at h'

/-- **Non-degenerate `DefectReference` inhabitant:** on a rounded store, the chord of slope `1/2` through `1/2` is a reference with nonzero remainder `1/4` (`rectifierChord`), discharging the tangent premise because both chord and rectifier fix `1/2`. -/
theorem rounded_store_reference (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 0 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 0 ≤ ρ y ∧ ρ y ≤ 1) (w : List Unit) :
    dist (rectifierT.obs (rectifierT.run (1 / 2) w)) ((roundedT ρ).obs ((roundedT ρ).run (1 / 2) w)) ≤
      fan (fun _ => δ) (fun v => (1 / 2 : ℝ) ^ v.length) w +
        fan (fun _ => 1 / 2 * (1 / 2 : ℝ)) (fun v => (1 / 2 : ℝ) ^ v.length) w := by
  have hI : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
  exact (rectifierChord (roundedStore ρ δ hρ).toDefectSimulation (1 / 2) (1 / 2) (fun _ _ => rfl)
    (fun t h => by
      have h' : (0 : ℝ) ≤ t ∧ t ≤ 1 := h
      show |t - 1 / 2| ≤ 1 / 2
      rw [abs_le]
      constructor <;> linarith [h'.1, h'.2])).accumulation w hI
    (by
      show (halfChord (1 / 2)).run (1 / 2) w = rectifierT.run (1 / 2) w
      rw [halfChord_run_self (by norm_num), rectifierT_run_of_nonneg (by norm_num)])

/-- The mixed-run chain inhabited on the rounded store (its premises are `roundedStore`'s). -/
theorem rounded_store_mixed_chain (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 0 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 0 ≤ ρ y ∧ ρ y ≤ 1)
    (w : List Unit) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    dist (rectifierT.obs (rectifierT.run t w)) ((roundedT ρ).obs ((roundedT ρ).run t w)) ≤
      (roundedStore ρ δ hρ).toDefectSimulation.band w :=
  ((roundedStore ρ δ hρ).toDefectSimulation.mixed_chain w ht).1.trans
    ((roundedStore ρ δ hρ).toDefectSimulation.mixed_chain w ht).2

/-- The store's sign decision as a gap read: member `true` scores the store's value and member
`false` scores zero, so the first maximum is `true` exactly where the value is positive. -/
noncomputable def storeGapRead : GapRead ℝ Bool where
  score := fun p b => cond b p 0
  roster := Finset.univ
  gap_lip := fun p q a b => by
    rw [Real.dist_eq]
    cases a <;> cases b
    · simp
    · show |(0 - p) - (0 - q)| ≤ |p - q|
      rw [show (0 - p) - (0 - q) = -(p - q) by ring, abs_neg]
    · show |(p - 0) - (q - 0)| ≤ |p - q|
      rw [sub_zero, sub_zero]
    · simp

/-- **Decision theorem on the flushed store:** starting from `1`, one event's band `1/4` is cleared by the ideal gap `1`, so the flushed store's sign decision matches the ideal. -/
example : firstMax (storeGapRead.score ((roundedT flushQuarter).obs ((roundedT flushQuarter).run 1 [()])))
    storeGapRead.roster = some true := by
  have hrun : rectifierT.run 1 [()] = 1 := rectifierT_run_of_nonneg zero_le_one _
  have hideal : firstMax (storeGapRead.score (rectifierT.obs (rectifierT.run 1 [()])))
      storeGapRead.roster = some true := by
    rw [hrun, firstMax_eq_some_iff_beats]
    refine ⟨Finset.mem_univ _, fun b _ => ?_, fun b _ hb => ?_⟩
    · cases b
      · exact zero_le_one
      · exact le_rfl
    · cases b
      · exact zero_lt_one
      · exact absurd hb (lt_irrefl _)
  refine (roundedStore flushQuarter (1 / 4) flushQuarter_contact).chain_decision_of_gaps storeGapRead
    [()] (t := 1) ⟨zero_le_one, le_rfl⟩ hideal ?_
  show ClearsGap (storeGapRead.score (rectifierT.obs (rectifierT.run 1 [()]))) storeGapRead.roster
    true (([()] : List Unit).map fun _ => (1 / 4 : ℝ)).sum
  rw [hrun]
  intro b _ hb
  cases b
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    show (([()] : List Unit).map fun _ => (1 / 4 : ℝ)).sum < (1 : ℝ) - 0
    norm_num
  · exact absurd rfl hb

/-! A store whose ideal moves. -/

/-- The decaying element followed by a rounding map `ρ`, as a two-mode system: its selector reads the
sign of its own pre-activation `x / 2 - 1 / 8`. -/
noncomputable def decayModes (ρ : ℝ → ℝ) : ModeSystem ℝ Unit Bool where
  selector := fun z => decide (0 < z / 2 - 1 / 8)
  step := fun m z _ => ρ (cond m (z / 2 - 1 / 8) 0)

/-- Its step is the rounded decaying element. -/
theorem decayModes_next (ρ : ℝ → ℝ) (z : ℝ) :
    (decayModes ρ).next z () = ρ (max (z / 2 - 1 / 8) 0) := by
  show ρ (cond (decide (0 < z / 2 - 1 / 8)) (z / 2 - 1 / 8) 0) = ρ (max (z / 2 - 1 / 8) 0)
  by_cases h : 0 < z / 2 - 1 / 8
  · rw [decide_eq_true h, max_eq_left h.le, cond_true]
  · rw [decide_eq_false h, max_eq_right (not_lt.1 h), cond_false]

/-- The rounded decaying element as a transducer observed by its value. -/
noncomputable abbrev decayT (ρ : ℝ → ℝ) : Transducer ℝ Unit Unit ℝ :=
  (decayModes ρ).toTransducer (fun _ _ => ()) id

/-- The ideal decaying element halves a displacement at every event. -/
theorem decayT_run_lip (v : List Unit) (x y : ℝ) :
    |(decayT id).run x v - (decayT id).run y v| ≤ (1 / 2) ^ v.length * |x - y| := by
  induction v generalizing x y with
  | nil => simp
  | cons e v ih =>
      cases e
      rw [Transducer.run_cons, Transducer.run_cons, List.length_cons, pow_succ]
      refine (ih _ _).trans ?_
      have hs : |(decayT id).step x () - (decayT id).step y ()| ≤ 1 / 2 * |x - y| := by
        show |(decayModes id).next x () - (decayModes id).next y ()| ≤ 1 / 2 * |x - y|
        rw [decayModes_next, decayModes_next]
        show |max (x / 2 - 1 / 8) 0 - max (y / 2 - 1 / 8) 0| ≤ _
        refine (abs_max_sub_max_le_abs _ _ 0).trans (le_of_eq ?_)
        rw [show x / 2 - 1 / 8 - (y / 2 - 1 / 8) = 1 / 2 * (x - y) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) ^ v.length * |(decayT id).step x () - (decayT id).step y ()|
          ≤ (1 / 2) ^ v.length * (1 / 2 * |x - y|) :=
            mul_le_mul_of_nonneg_left hs (pow_nonneg (by norm_num) _)
        _ = (1 / 2) ^ v.length * (1 / 2) * |x - y| := by ring

/-- **A rounded decaying store is a bounded-defect simulation with non-unit sensitivity:** if the rounding preserves `[0, 1]` with contact `δ`, the realization simulates the halving store with defect `δ` per event and tail sensitivity `(1/2) ^ length` (`decayT_run_lip`). -/
noncomputable def decayStore (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 0 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 0 ≤ ρ y ∧ ρ y ≤ 1) :
    DefectSimulation (decayT id) (decayT ρ) where
  Inv := fun t => 0 ≤ t ∧ t ≤ 1
  embed := id
  Dom := fun _ => True
  disp := fun x y => |x - y|
  defect := fun _ => δ
  sens := fun v => (1 / 2) ^ v.length
  inv_step := fun t e ht => by
    cases e
    show 0 ≤ (decayModes ρ).next t () ∧ (decayModes ρ).next t () ≤ 1
    rw [decayModes_next]
    exact (hρ _ (le_max_right _ _) (max_le (by linarith [ht.2]) zero_le_one)).2
  obs_embed := fun _ _ => rfl
  dom_ideal := fun _ _ _ => trivial
  dom_real := fun _ _ _ => trivial
  defect_step := fun t e ht => by
    cases e
    show |(decayModes id).next t () - (decayModes ρ).next t ()| ≤ δ
    rw [decayModes_next, decayModes_next, abs_sub_comm]
    exact (hρ _ (le_max_right _ _) (max_le (by linarith [ht.2]) zero_le_one)).1
  sens_nonneg := fun _ => pow_nonneg (by norm_num) _
  sens_lip := fun v x y _ _ => by
    show dist ((decayT id).run x v) ((decayT id).run y v) ≤ (1 / 2) ^ v.length * |x - y|
    rw [Real.dist_eq]
    exact decayT_run_lip v x y

/-- Its band is the geometric fan: `δ` per event, each halved once for every event after it. -/
theorem decay_store_band (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 0 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 0 ≤ ρ y ∧ ρ y ≤ 1) (w : List Unit) :
    (decayStore ρ δ hρ).band w = 2 * δ * (1 - (1 / 2) ^ w.length) := by
  induction w with
  | nil => simp
  | cons e v ih =>
      rw [DefectSimulation.band_cons, ih, List.length_cons, pow_succ]
      show δ * (1 / 2) ^ v.length + 2 * δ * (1 - (1 / 2) ^ v.length) = _
      ring

/-- **Fidelity law on a moving-ideal store** (`DefectSimulation.accumulation`): along any word of length `n` from `[0, 1]`, the rounded decaying store stays within `2 * δ * (1 - (1/2) ^ n) < 2 * δ` of the ideal. -/
theorem decay_store_accumulation (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 0 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 0 ≤ ρ y ∧ ρ y ≤ 1) (w : List Unit) {t : ℝ}
    (ht : 0 ≤ t ∧ t ≤ 1) :
    dist ((decayT id).obs ((decayT id).run t w)) ((decayT ρ).obs ((decayT ρ).run t w)) ≤
      2 * δ * (1 - (1 / 2) ^ w.length) := by
  rw [← decay_store_band ρ δ hρ w]
  exact (decayStore ρ δ hρ).accumulation w t ht

/-- The rounded decaying store as a mode-fidelity simulation: both selectors read the sign of the
pre-activation from the observed value. -/
noncomputable def decayFidelity (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 0 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 0 ≤ ρ y ∧ ρ y ≤ 1) :
    ModeFidelity (decayModes id) (decayModes ρ) (fun _ _ => ()) (fun _ _ => ()) id id where
  toDefectSimulation := decayStore ρ δ hρ
  read := fun z => decide (0 < z / 2 - 1 / 8)
  read_ideal := fun _ => rfl
  read_real := fun _ => rfl

/-- Rounding down by a sixteenth, floored at zero: a rounding of the unit interval with contact `1/16`
that moves every value above `1/16`. -/
noncomputable def erodeSixteenth (y : ℝ) : ℝ := max (y - 1 / 16) 0

theorem erodeSixteenth_contact (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    |erodeSixteenth y - y| ≤ 1 / 16 ∧ 0 ≤ erodeSixteenth y ∧ erodeSixteenth y ≤ 1 := by
  unfold erodeSixteenth
  refine ⟨?_, le_max_right _ _, max_le (by linarith) zero_le_one⟩
  rcases le_total (y - 1 / 16) 0 with h | h
  · rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg h0]
    linarith
  · rw [max_eq_left h, show y - 1 / 16 - y = -(1 / 16) by ring, abs_neg, abs_of_pos (by norm_num)]

/-- **The mode-trace theorem on a store whose ideal moves and changes mode** (`ModeFidelity.modeTrace_eq`). -/
theorem decay_store_mode_trace :
    (decayModes erodeSixteenth).modeTrace 1 [(), ()] = (decayModes id).modeTrace 1 [(), ()] ∧
      (decayModes id).modeTrace 1 [(), ()] = [true, true, false] ∧
      (decayModes id).run 1 [(), ()] = 1 / 16 ∧ (decayModes erodeSixteenth).run 1 [(), ()] = 0 := by
  have r1 : (decayModes id).run 1 [()] = 3 / 8 := by
    simp only [ModeSystem.run_cons, ModeSystem.run_nil, decayModes_next]; norm_num [max_def]
  have r2 : (decayModes id).run 1 [(), ()] = 1 / 16 := by
    simp only [ModeSystem.run_cons, ModeSystem.run_nil, decayModes_next]; norm_num [max_def]
  have nogate : ∀ k ≤ 2, NoGateOn (fun z : ℝ => decide (0 < z / 2 - 1 / 8))
      ((decayModes id).run 1 ([(), ()].take k))
      (Metric.closedBall ((decayModes id).run 1 ([(), ()].take k))
        ((decayStore erodeSixteenth (1 / 16) erodeSixteenth_contact).band ([(), ()].take k))) := fun k hk q hq => by
    rw [decay_store_band, Metric.mem_closedBall, Real.dist_eq, abs_le] at hq
    show decide (0 < q / 2 - 1 / 8) = decide (0 < (decayModes id).run 1 ([(), ()].take k) / 2 - 1 / 8)
    interval_cases k
    · simp only [List.take_zero, ModeSystem.run_nil, List.length_nil, pow_zero] at hq ⊢
      rw [decide_eq_true (by linarith [hq.1]), decide_eq_true (by norm_num)]
    · change decide (0 < q / 2 - 1 / 8) = decide (0 < (decayModes id).run 1 [()] / 2 - 1 / 8)
      rw [r1]; simp only [show ([(), ()] : List Unit).take 1 = [()] from rfl, r1, List.length_cons, List.length_nil] at hq
      rw [decide_eq_true (by norm_num at hq; linarith [hq.1]), decide_eq_true (by norm_num)]
    · change decide (0 < q / 2 - 1 / 8) = decide (0 < (decayModes id).run 1 [(), ()] / 2 - 1 / 8)
      rw [r2]; simp only [show ([(), ()] : List Unit).take 2 = [(), ()] from rfl, r2, List.length_cons, List.length_nil] at hq
      rw [decide_eq_false (by norm_num at hq; linarith [hq.2]), decide_eq_false (by norm_num)]
  exact ⟨(decayFidelity erodeSixteenth (1 / 16) erodeSixteenth_contact).modeTrace_eq [(), ()] ⟨zero_le_one, le_rfl⟩ nogate,
    by simp only [ModeSystem.modeTrace_cons, ModeSystem.modeTrace_nil, decayModes_next]; norm_num [decayModes, max_def],
    r2, by simp only [ModeSystem.run_cons, ModeSystem.run_nil, decayModes_next]; norm_num [erodeSixteenth, max_def]⟩

/-- **The switch term's identity is the secant recurrence about a reference** (D2). -/
theorem deviation_recurrence_reference {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℕ → V → V)
    (z zh e : ℕ → V) (S J : ℕ → V →ₗ[ℝ] V) (hz : ∀ n, z (n + 1) = f n (z n))
    (hh : ∀ n, zh (n + 1) = f n (zh n) + e n)
    (hs : ∀ n, GeneralLawSecant.IsSecant (f n) (z n) (zh n) (S n)) (n : ℕ) :
    zh (n + 1) - z (n + 1) = J n (zh n - z n) + (e n + (S n - J n) (zh n - z n)) := by
  rw [GeneralLawSecant.deviation_recurrence f z zh e S hz hh hs n, LinearMap.sub_apply]
  abel

/-- **Unrolled reference deviation fan** (`reference_deviation_fan`): from a common start, the deviation equals the sum over stages of the dialect defect plus the mode term carried forward by the reference suffix. -/
theorem deviation_reference_fan {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℕ → V → V)
    (z zh e : ℕ → V) (S J : ℕ → V →ₗ[ℝ] V) (hz : ∀ n, z (n + 1) = f n (z n))
    (hh : ∀ n, zh (n + 1) = f n (zh n) + e n)
    (hs : ∀ n, GeneralLawSecant.IsSecant (f n) (z n) (zh n) (S n)) (h0 : zh 0 = z 0) (n : ℕ) :
    zh n - z n = ∑ k ∈ Finset.range n,
      flow (fun k => J k) n (k + 1) (e k + (S k - J k) (zh k - z k)) := by
  set F : ℕ → V → V := fun k y => J k y + (e k + (S k - J k) (zh k - z k)) with hFdef
  have hF : ∀ k, flow F k 0 0 = zh k - z k := by
    intro k
    induction k with
    | zero => rw [flow_self, h0, sub_self]
    | succ k ih =>
        rw [flow_succ_left F (Nat.zero_le k), ih,
          deviation_recurrence_reference f z zh e S J hz hh hs k]
  have z0 : ∀ m, flow (fun k => ((J k).toAddMonoidHom : V → V)) n m 0 = 0 := fun m => by
    have e0 := flow_map_sub (fun k => (J k).toAddMonoidHom) n m (0 : V) 0
    simp only [sub_self] at e0
    exact e0
  have h := reference_deviation_fan F (fun k => (J k).toAddMonoidHom) n
  rw [hF n] at h
  rw [h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinj : ((J k).toAddMonoidHom : V → V) (zh k - z k) - F k (zh k - z k) =
      0 - (e k + (S k - J k) (zh k - z k)) := by
    simp only [hFdef, LinearMap.toAddMonoidHom_coe]
    abel
  rw [hF k, hinj, flow_map_sub, z0, zero_sub, neg_neg]
  try rfl

/-- D2 inhabited: the identity stage on `ℝ` with a unit defect per stage, the identity secant and
the zero reference. -/
example (n : ℕ) := deviation_reference_fan (V := ℝ) (fun _ => id) (fun _ => 0) (fun k => (k : ℝ))
  (fun _ => 1) (fun _ => LinearMap.id) (fun _ => 0) (fun _ => rfl) (fun k => by simp)
  (fun k => by simp [GeneralLawSecant.IsSecant]) (by simp) n

/-- **The rectifier's secant is a transport secant witness:** `relu_secant` defines an `IsSecant` linear map for the rectifier at `(i, z)` with norm bound `1` and distance at most `1/2` from the reference slope `1/2`. -/
theorem relu_isSecant (i z : ℝ) : ∃ S : ℝ →ₗ[ℝ] ℝ,
    GeneralLawSecant.IsSecant (fun x : ℝ => max x 0) i z S ∧ (∀ u, |S u| ≤ |u|) ∧
      ∀ u, |(S - (1 / 2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) u| ≤ 1 / 2 * |u| := by
  obtain ⟨s, hs0, hs1, hs⟩ := relu_secant z i
  refine ⟨s • LinearMap.id, ?_, fun u => ?_, fun u => ?_⟩
  · show max z 0 - max i 0 = (s • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (z - i)
    rw [hs]
    simp
  · show |(s • LinearMap.id : ℝ →ₗ[ℝ] ℝ) u| ≤ |u|
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
    rw [abs_mul, abs_of_nonneg hs0]
    exact mul_le_of_le_one_left (abs_nonneg u) hs1
  · show |((s • LinearMap.id : ℝ →ₗ[ℝ] ℝ) - (1 / 2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) u| ≤ 1 / 2 * |u|
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
    rw [← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg u)
    rw [abs_le]
    constructor <;> linarith

/-- **The switch term on a rectifier chain:** for ideal and realized pre-activations through one rectifier per stage with stage defect `e n`, the deviation equals the fan about slope `1/2` of the defect plus a mode term bounded by half the deviation (`deviation_reference_fan` at `relu_isSecant`). -/
theorem rectifier_deviation_fan (z zh e : ℕ → ℝ) (hz : ∀ n, z (n + 1) = max (z n) 0)
    (hh : ∀ n, zh (n + 1) = max (zh n) 0 + e n) (h0 : zh 0 = z 0) (n : ℕ) :
    ∃ ν : ℕ → ℝ, (∀ k, |ν k| ≤ 1 / 2 * |zh k - z k|) ∧
      zh n - z n = ∑ k ∈ Finset.range n,
        flow (fun _ => (((1 / 2 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) : ℝ → ℝ)) n (k + 1) (e k + ν k) := by
  choose S hS using fun k => relu_isSecant (z k) (zh k)
  refine ⟨fun k => (S k - (1 / 2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (zh k - z k), fun k => (hS k).2.2 _, ?_⟩
  exact deviation_reference_fan (fun _ x => max x 0) z zh e S (fun _ => (1 / 2 : ℝ) • LinearMap.id)
    hz hh (fun k => (hS k).1) h0 n

/-- The rectifier chain inhabited: the ideal sequence at rest at `0`, the realized one receiving a
unit defect at every stage. -/
example (n : ℕ) := rectifier_deviation_fan (fun _ => 0) (fun k => (k : ℝ)) (fun _ => 1)
  (fun _ => (max_self (0 : ℝ)).symm)
  (fun k => by
    show ((k + 1 : ℕ) : ℝ) = max (k : ℝ) 0 + 1
    rw [max_eq_left (Nat.cast_nonneg k)]
    exact Nat.cast_succ k)
  Nat.cast_zero n

/-- **Secant witnesses compose with their operator bounds** (`GeneralLawSecant.compose`): a witness for `f` at `(x, y)` with bound `a` and one for `g` at `(f x, f y)` with bound `b ≥ 0` yield a witness for `g ∘ f` with bound `b * a`. -/
theorem secant_compose_bound {V W U : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    {f : V → W} {g : W → U} {x y : V} {S : V →ₗ[ℝ] W} {T : W →ₗ[ℝ] U} {a b : ℝ}
    (hf : GeneralLawSecant.IsSecant f x y S) (hg : GeneralLawSecant.IsSecant g (f x) (f y) T)
    (ha : ∀ u, ‖S u‖ ≤ a * ‖u‖) (hb : ∀ u, ‖T u‖ ≤ b * ‖u‖) (hb0 : 0 ≤ b) :
    GeneralLawSecant.IsSecant (g ∘ f) x y (T.comp S) ∧ ∀ u, ‖T.comp S u‖ ≤ b * a * ‖u‖ :=
  ⟨GeneralLawSecant.compose hf hg, fun u => (hb (S u)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha u) hb0)⟩

/-- **Sensitivity from secant witnesses:** in normed state and observation spaces, if every ideal tail admits a secant witness with operator bound `sens v`, then observations after `v` differ by at most `sens v * dist x y` (`DefectSimulation.sens_lip`). -/
theorem sens_lip_of_secants {V Q E O : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup Q] [NormedSpace ℝ Q] (I : Transducer V E O Q) (Dom : V → Prop)
    (sens : List E → ℝ)
    (wit : ∀ v x y, Dom x → Dom y → ∃ T : V →ₗ[ℝ] Q,
      GeneralLawSecant.IsSecant (fun z => I.obs (I.run z v)) x y T ∧ ∀ u, ‖T u‖ ≤ sens v * ‖u‖) :
    ∀ v x y, Dom x → Dom y → dist (I.obs (I.run x v)) (I.obs (I.run y v)) ≤ sens v * dist x y := by
  intro v x y hx hy
  obtain ⟨T, hT, hb⟩ := wit v x y hx hy
  have hT' : I.obs (I.run y v) - I.obs (I.run x v) = T (y - x) := hT
  rw [dist_comm, dist_eq_norm, hT', dist_comm, dist_eq_norm]
  exact hb _

/-- D3 inhabited: the identity stages on `ℝ`, every tail witnessed by the identity with bound `1`. -/
example (v : List ℕ) (x y : ℝ) :
    dist ((stageTransducer fun _ (z : ℝ) => z).obs ((stageTransducer fun _ (z : ℝ) => z).run x v))
      ((stageTransducer fun _ (z : ℝ) => z).obs ((stageTransducer fun _ (z : ℝ) => z).run y v)) ≤
      1 * dist x y := by
  have hrun : ∀ (z : ℝ) (u : List ℕ), (stageTransducer fun _ (z : ℝ) => z).run z u = z := by
    intro z u
    induction u generalizing z with
    | nil => rfl
    | cons k u ih => exact ih z
  refine sens_lip_of_secants _ (fun _ => True) (fun _ => 1)
    (fun v x y _ _ => ⟨LinearMap.id, ?_, fun u => by simp⟩) v x y trivial trivial
  show (stageTransducer fun _ (z : ℝ) => z).run y v - (stageTransducer fun _ (z : ℝ) => z).run x v =
    y - x
  rw [hrun, hrun]

/-- **Rank premise on the rectifier:** since every state's successor stays in the same mode, no rank strictly rises along all mode steps on a nonempty region, while every rank vacuously rises along steps between distinct modes. -/
theorem rectifier_rank_premise (R : Set ℝ) (ρ : Bool → ℕ) :
    (∀ m m', m ≠ m' → rectifierModes.ModeStep R m m' → ρ m < ρ m') ∧
      (R.Nonempty → ¬ ∀ m m', rectifierModes.ModeStep R m m' → ρ m < ρ m') := by
  have keep : ∀ z : ℝ,
      rectifierModes.selector (rectifierModes.next z ()) = rectifierModes.selector z := by
    intro z
    rw [rectifierModes_next]
    show decide (0 < max z 0) = decide (0 < z)
    by_cases hz : 0 < z
    · rw [max_eq_left hz.le]
    · rw [max_eq_right (not_lt.1 hz)]
      simp [hz]
  have same : ∀ m m', rectifierModes.ModeStep R m m' → m = m' := by
    rintro m m' ⟨s, -, hs, e, he⟩
    cases e
    rw [keep, hs] at he
    exact he
  refine ⟨fun m m' hne h => absurd (same m m' h) hne, ?_⟩
  rintro ⟨z, hz⟩ h
  have hlt := h _ _ (rectifierModes.modeStep_of hz ())
  rw [keep] at hlt
  exact lt_irrefl _ hlt

end VerificationKernel.Mechanics.Recovered.SoundBand
end
