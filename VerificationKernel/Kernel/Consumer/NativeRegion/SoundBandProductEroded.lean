import VerificationKernel.Kernel.Consumer.NativeRegion.SoundBandProductCore

/-! Eroded unit-interval rounding, option-mode decision fidelity, and active store reference traces. -/

section
namespace VerificationKernel.Mechanics.Recovered.SoundBand
open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-- Rounding down by an eighth, floored at zero: a rounding of the unit interval with contact `1/8` that moves every value above `1/8`. -/
noncomputable def erodeEighth (y : ℝ) : ℝ := max (y - 1 / 8) 0

theorem erodeEighth_contact (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    |erodeEighth y - y| ≤ 1 / 8 ∧ 0 ≤ erodeEighth y ∧ erodeEighth y ≤ 1 := by
  unfold erodeEighth
  refine ⟨?_, le_max_right _ _, max_le (by linarith) zero_le_one⟩
  rcases le_total (y - 1 / 8) 0 with h | h
  · rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg h0]
    linarith
  · rw [max_eq_left h, show y - 1 / 8 - y = -(1 / 8) by ring, abs_neg, abs_of_pos (by norm_num)]

/-- **Mode fidelity when the realization errs at every event** (`ModeFidelity.modeTrace_eq`): on the store eroded by `1/8` from `1` over three events, the band stays below the margin `1` at every prefix, so the realized mode trace equals the ideal even as the runs separate by `3/8`. -/
theorem eroded_store_mode_trace :
    (roundedModes erodeEighth).modeTrace 1 [(), (), ()] = rectifierModes.modeTrace 1 [(), (), ()] ∧
      (roundedModes erodeEighth).run 1 [(), (), ()] = 5 / 8 ∧ rectifierModes.run 1 [(), (), ()] = 1 := by
  have h1 : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨zero_le_one, le_rfl⟩
  have nogate : ∀ k ≤ 3, NoGateOn (fun z : ℝ => decide (0 < z)) (rectifierModes.run 1 ([(), (), ()].take k))
      (Metric.closedBall (rectifierModes.run 1 ([(), (), ()].take k))
        ((roundedStore erodeEighth (1 / 8) erodeEighth_contact).toDefectSimulation.band
          ([(), (), ()].take k))) := by
    intro k hk
    rw [flushed_run_one, WeightedChain.band_eq_sum]
    show NoGateOn rectifierModes.selector 1 (Metric.closedBall 1 _)
    rw [rectifier_noGate_iff]
    refine ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩
    interval_cases k <;> norm_num [roundedStore]
  refine ⟨(roundedFidelity erodeEighth (1 / 8) erodeEighth_contact).modeTrace_eq [(), (), ()] h1
      (fun k hk => nogate k hk), ?_, flushed_run_one _⟩
  simp only [ModeSystem.run_cons, ModeSystem.run_nil, roundedModes_next]
  norm_num [erodeEighth, max_def]

/-- On the eroded store from `1`, at every prefix of three events the accumulated band (`1/8` per event) stays strictly below the margin `1`, yielding no gate (`rectifier_noGate_iff`). -/
theorem eroded_prefix_nogate (k : ℕ) (hk : k ≤ 3) :
    NoGateOn (fun z : ℝ => decide (0 < z)) (rectifierModes.run 1 ([(), (), ()].take k))
      (Metric.closedBall (rectifierModes.run 1 ([(), (), ()].take k))
        ((roundedStore erodeEighth (1 / 8) erodeEighth_contact).toDefectSimulation.band
          ([(), (), ()].take k))) := by
  rw [flushed_run_one, WeightedChain.band_eq_sum]
  show NoGateOn rectifierModes.selector 1 (Metric.closedBall 1 _)
  rw [rectifier_noGate_iff]
  refine ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩
  interval_cases k <;> norm_num [roundedStore]

/-- **Frozen-mode run and certified read-back on the eroded store** (`ModeFidelity.frozen_accumulation`, `ModeFidelity.certified_of_noGate`): from `1` over three events, both runs match their active frozen-mode runs, attain the full band `3/8`, and preserve the ideal mode at the read-back `5/8`. -/
theorem eroded_store_frozen :
    (rectifierModes.run 1 [(), (), ()] = rectifierModes.modeRun true 1 [(), (), ()] ∧
        (roundedModes erodeEighth).run 1 [(), (), ()] =
          (roundedModes erodeEighth).modeRun true 1 [(), (), ()] ∧
        dist (rectifierModes.modeRun true 1 [(), (), ()])
            ((roundedModes erodeEighth).modeRun true 1 [(), (), ()]) ≤
          (roundedStore erodeEighth (1 / 8) erodeEighth_contact).toDefectSimulation.band
            [(), (), ()]) ∧
      rectifierModes.selector ((roundedModes erodeEighth).run 1 [(), (), ()]) =
        rectifierModes.selector (rectifierModes.run 1 [(), (), ()]) ∧
      (roundedModes erodeEighth).run 1 [(), (), ()] = 5 / 8 ∧ rectifierModes.run 1 [(), (), ()] = 1 ∧
      (roundedStore erodeEighth (1 / 8) erodeEighth_contact).toDefectSimulation.band [(), (), ()] =
        3 / 8 := by
  have h1 : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨(roundedFidelity erodeEighth (1 / 8) erodeEighth_contact).frozen_accumulation [(), (), ()] h1
      (m := true) (fun k _ => by
        show rectifierModes.selector (rectifierModes.run 1 _) = true
        rw [flushed_run_one]
        exact decide_eq_true one_pos)
      (fun k hk => eroded_prefix_nogate k hk.le),
    (roundedFidelity erodeEighth (1 / 8) erodeEighth_contact).certified_of_noGate [(), (), ()] h1
      (eroded_prefix_nogate 3 le_rfl), eroded_store_mode_trace.2.1, flushed_run_one _, ?_⟩
  rw [WeightedChain.band_eq_sum]
  norm_num [roundedStore]

/-- The eroded store's realized value after one event from `7/8`: `3/4`. -/
theorem eroded_from_seven_eighths :
    (roundedT erodeEighth).obs ((roundedT erodeEighth).run (7 / 8) [()]) = 3 / 4 := by
  rw [Transducer.run_cons, Transducer.run_nil]
  show erodeEighth (cond (decide ((0 : ℝ) < 7 / 8)) (7 / 8) 0) = 3 / 4
  rw [decide_eq_true (by norm_num : (0 : ℝ) < 7 / 8), cond_true]
  norm_num [erodeEighth, max_def]

/-- **Composed residual on the eroded store split at a producer's output** (`accumulation_from_triangle`): with producer output `15/16` (`ρp = 1/16`) and bridge start `7/8` (`εb = 1/16`), one event ends within `sens * (1/16 + 1/16) + band = 1/4` of the ideal. -/
theorem eroded_store_triangle :
    dist (rectifierT.obs (rectifierT.run 1 [()]))
        ((roundedT erodeEighth).obs ((roundedT erodeEighth).run (7 / 8) [()])) ≤
      (roundedStore erodeEighth (1 / 8) erodeEighth_contact).toDefectSimulation.sens [()] * (1 / 16 + 1 / 16) +
        (roundedStore erodeEighth (1 / 8) erodeEighth_contact).toDefectSimulation.band [()] :=
  (roundedStore erodeEighth (1 / 8) erodeEighth_contact).toDefectSimulation.accumulation_from_triangle [()]
    (s := 1) (y := 15 / 16) (t := 7 / 8) ⟨by norm_num, by norm_num⟩ trivial trivial
    (by show |(1 : ℝ) - 7 / 8| ≤ |(1 : ℝ) - 15 / 16| + |(15 / 16 : ℝ) - 7 / 8|; exact abs_sub_le _ _ _)
    (by show |(1 : ℝ) - 15 / 16| ≤ 1 / 16; norm_num [abs_of_pos])
    (by show |(15 / 16 : ℝ) - 7 / 8| ≤ 1 / 16; norm_num [abs_of_pos])

/-- **The bound is attained there**: the two runs end `1/4` apart, which is the whole start-term bound, the start's
displacement `1/8` (both legs, each times the sensitivity `1`) plus the event's defect `1/8`. -/
theorem eroded_store_from_attained :
    dist (rectifierT.obs (rectifierT.run 1 [()]))
        ((roundedT erodeEighth).obs ((roundedT erodeEighth).run (7 / 8) [()])) =
      (roundedStore erodeEighth (1 / 8) erodeEighth_contact).toDefectSimulation.sens [()] * (1 / 16 + 1 / 16) +
        (roundedStore erodeEighth (1 / 8) erodeEighth_contact).toDefectSimulation.band [()] := by
  have hi : rectifierT.obs (rectifierT.run 1 [()]) = 1 := rectifierT_run_of_nonneg zero_le_one _
  rw [hi, eroded_from_seven_eighths, Real.dist_eq]
  show |(1 : ℝ) - 3 / 4| = 1 * (1 / 16 + 1 / 16) + ((1 / 8 : ℝ) * 1 + 0)
  norm_num [abs_of_pos]

/-- **Decision theorem (gap form) on the eroded store from a displaced start** (`decision_agreement_of_gaps_from`): from realized start `7/8` against ideal `1` (`ε = 1/8`), the ideal gap `1` clears `sens * ε + band = 1/4`, preserving the sign decision at `3/4`. -/
theorem eroded_store_gap_decision_from :
    firstMax (storeGapRead.score ((roundedT erodeEighth).obs ((roundedT erodeEighth).run (7 / 8) [()])))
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
  refine (roundedStore erodeEighth (1 / 8) erodeEighth_contact).toDefectSimulation.decision_agreement_of_gaps_from
    storeGapRead [()] (s := 1) (t := 7 / 8) ⟨by norm_num, by norm_num⟩ trivial trivial
    (ε := 1 / 8) (by show |(1 : ℝ) - 7 / 8| ≤ 1 / 8; norm_num [abs_of_pos]) hideal ?_
  rw [hrun]
  intro b _ hb
  cases b
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    show (1 : ℝ) * (1 / 8) + ((1 / 8 : ℝ) * 1 + 0) < 1 - 0
    norm_num
  · exact absurd rfl hb

/-- The rectifier whose mode is the store's sign decision (`firstMax` of `storeGapRead`'s scores). -/
noncomputable def decisionModes : ModeSystem ℝ Unit (Option Bool) where
  selector := fun z => firstMax (storeGapRead.score z) storeGapRead.roster
  step := fun _ z e => rectifierModes.next z e

/-- The rounded rectifier whose mode is the same decision. -/
noncomputable def roundedDecisionModes (ρ : ℝ → ℝ) : ModeSystem ℝ Unit (Option Bool) where
  selector := fun z => firstMax (storeGapRead.score z) storeGapRead.roster
  step := fun _ z e => (roundedModes ρ).next z e

/-- The rounded store with the decision as its mode: a mode-fidelity simulation (the store's weighted
chain) whose read is the first maximum. -/
noncomputable def decisionFidelity (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 0 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 0 ≤ ρ y ∧ ρ y ≤ 1) :
    ModeFidelity decisionModes (roundedDecisionModes ρ) (fun _ _ => ()) (fun _ _ => ()) id id :=
  WeightedChain.toModeFidelity (roundedStore ρ δ hρ :)
    (fun p => firstMax (storeGapRead.score p) storeGapRead.roster) (fun _ => rfl) (fun _ => rfl)

/-- **The fidelity law as the mode law at the output selector, on the store** (`output_decision`):
from `1` the flushed store's decision and its output mode are the ideal's. -/
theorem flushed_output_decision :
    firstMax (storeGapRead.score ((roundedDecisionModes flushQuarter).run 1 [()]))
        storeGapRead.roster = some true ∧
      (roundedDecisionModes flushQuarter).selector ((roundedDecisionModes flushQuarter).run 1 [()]) =
        some true := by
  have hrun : decisionModes.run 1 [()] = 1 := by
    show rectifierModes.next 1 () = 1
    rw [rectifierModes_next, max_eq_left zero_le_one]
  have hideal : firstMax (storeGapRead.score (id (decisionModes.run (id 1) [()])))
      storeGapRead.roster = some true := by
    show firstMax (storeGapRead.score (decisionModes.run 1 [()])) storeGapRead.roster = some true
    rw [hrun, firstMax_eq_some_iff_beats]
    refine ⟨Finset.mem_univ _, fun b _ => ?_, fun b _ hb => ?_⟩
    · cases b
      · exact zero_le_one
      · exact le_rfl
    · cases b
      · exact zero_lt_one
      · exact absurd hb (lt_irrefl _)
  refine (decisionFidelity flushQuarter (1 / 4) flushQuarter_contact).output_decision storeGapRead
    (fun _ => rfl) [()] (t := 1) ⟨zero_le_one, le_rfl⟩ hideal ?_
  intro b _ hb
  cases b
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    show (1 / 4 : ℝ) * 1 + 0 < storeGapRead.score (decisionModes.run 1 [()]) true -
      storeGapRead.score (decisionModes.run 1 [()]) false
    rw [hrun]
    show (1 / 4 : ℝ) * 1 + 0 < 1 - 0
    norm_num
  · exact absurd rfl hb

/-- **Output decision on the eroded store** (`ModeFidelity.output_decision`): from `1` over three events, the ideal gap `1` clears the band `3/8`, so the realized value `5/8` preserves both the output decision and the output mode. -/
theorem eroded_output_decision :
    firstMax (storeGapRead.score ((roundedDecisionModes erodeEighth).run 1 [(), (), ()]))
        storeGapRead.roster = some true ∧
      (roundedDecisionModes erodeEighth).selector
          ((roundedDecisionModes erodeEighth).run 1 [(), (), ()]) = some true ∧
      (roundedDecisionModes erodeEighth).run 1 [(), (), ()] = 5 / 8 ∧
      decisionModes.run 1 [(), (), ()] = 1 := by
  have hnext : ∀ z : ℝ, decisionModes.next z () = max z 0 := fun z => rectifierModes_next z
  have hrun : decisionModes.run 1 [(), (), ()] = 1 := by
    simp only [ModeSystem.run_cons, ModeSystem.run_nil, hnext]
    norm_num
  have hrnext : ∀ z : ℝ, (roundedDecisionModes erodeEighth).next z () = erodeEighth (max z 0) :=
    fun z => roundedModes_next erodeEighth z
  have hreal : (roundedDecisionModes erodeEighth).run 1 [(), (), ()] = 5 / 8 := by
    simp only [ModeSystem.run_cons, ModeSystem.run_nil, hrnext]
    norm_num [erodeEighth, max_def]
  have hideal : firstMax (storeGapRead.score (id (decisionModes.run (id 1) [(), (), ()])))
      storeGapRead.roster = some true := by
    show firstMax (storeGapRead.score (decisionModes.run 1 [(), (), ()])) storeGapRead.roster =
      some true
    rw [hrun, firstMax_eq_some_iff_beats]
    refine ⟨Finset.mem_univ _, fun b _ => ?_, fun b _ hb => ?_⟩
    · cases b
      · exact zero_le_one
      · exact le_rfl
    · cases b
      · exact zero_lt_one
      · exact absurd hb (lt_irrefl _)
  have h := (decisionFidelity erodeEighth (1 / 8) erodeEighth_contact).output_decision storeGapRead
    (fun _ => rfl) [(), (), ()] (t := 1) ⟨zero_le_one, le_rfl⟩ hideal (by
      intro b _ hb
      cases b
      · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        show (1 / 8 : ℝ) * 1 + ((1 / 8) * 1 + ((1 / 8) * 1 + 0)) <
          storeGapRead.score (decisionModes.run 1 [(), (), ()]) true -
            storeGapRead.score (decisionModes.run 1 [(), (), ()]) false
        rw [hrun]
        show (1 / 8 : ℝ) * 1 + ((1 / 8) * 1 + ((1 / 8) * 1 + 0)) < 1 - 0
        norm_num
      · exact absurd rfl hb)
  exact ⟨h.1, h.2, hreal, hrun⟩

/-- A store whose states keep the active sign: the rounding keeps `[1/2, 1]`. -/
noncomputable def activeStore (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 1 / 2 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 1 / 2 ≤ ρ y ∧ ρ y ≤ 1) :
    WeightedChain rectifierT (roundedT ρ) where
  Inv := fun t => 1 / 2 ≤ t ∧ t ≤ 1
  embed := id
  Dom := fun _ => True
  disp := fun x y => |x - y|
  defect := fun _ => δ
  inv_step := fun t e ht => by
    cases e
    show 1 / 2 ≤ (roundedModes ρ).next t () ∧ (roundedModes ρ).next t () ≤ 1
    rw [roundedModes_next, max_eq_left (by linarith [ht.1])]
    exact (hρ t ht.1 ht.2).2
  obs_embed := fun _ _ => rfl
  dom_ideal := fun _ _ _ => trivial
  dom_real := fun _ _ _ => trivial
  defect_step := fun t e ht => by
    cases e
    show |rectifierModes.next t () - (roundedModes ρ).next t ()| ≤ δ
    rw [rectifierModes_next, roundedModes_next, max_eq_left (by linarith [ht.1]), abs_sub_comm]
    exact (hρ t ht.1 ht.2).1
  lip := fun v x y _ _ => by
    show dist (rectifierT.run x v) (rectifierT.run y v) ≤ |x - y|
    rw [Real.dist_eq]
    exact rectifierT_run_lip v x y

/-- The active mode's map, a transducer on the rectifier's states. -/
noncomputable def activeT : Transducer ℝ Unit Unit ℝ where
  step := fun x _ => x
  out := fun _ _ => ()
  obs := id

/-- It holds its state along every word. -/
theorem activeT_run (x : ℝ) (v : List Unit) : activeT.run x v = x := by
  induction v with
  | nil => rfl
  | cons e v ih => exact ih

/-- **Mode-induced reference on a sign-preserving store** (`DefectReference.ofModes` via `remainder_zero_of_mode`): with no gate, the active mode's map serves as a reference with zero remainder. -/
noncomputable def activeReference (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 1 / 2 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 1 / 2 ≤ ρ y ∧ ρ y ≤ 1) :
    DefectReference (activeStore ρ δ hρ).toDefectSimulation activeT :=
  DefectReference.ofModes (A := rectifierModes) (activeStore ρ δ hρ).toDefectSimulation activeT
    (fun _ => True) (fun _ => 1) ∅ (fun _ => 0) (fun _ => true) (fun _ => rfl)
    (fun x y z => abs_sub_le x y z) (fun x => by show |x - x| ≤ 0; simp)
    (fun _ _ _ _ => rfl)
    (fun t _ ht _ => decide_eq_true (by have h : (1 : ℝ) / 2 ≤ t := ht.1; show (0 : ℝ) < t; linarith))
    (fun _ _ _ he => absurd he (Set.notMem_empty _))
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ => zero_le_one)
    (fun v x y _ _ => by
      show dist (activeT.run x v) (activeT.run y v) ≤ 1 * |x - y|
      rw [activeT_run, activeT_run, one_mul, Real.dist_eq])

/-- **Reference-form accumulation on a sign-preserving store** (`ofModes_band_of_no_gate`, `DefectReference.accumulation`): with no gate along the word, the mode-term band reduces to the dialect fan alone, which bounds the realized-to-ideal deviation. -/
theorem active_store_reference (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 1 / 2 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 1 / 2 ≤ ρ y ∧ ρ y ≤ 1) (w : List Unit) {t : ℝ}
    (ht : 1 / 2 ≤ t ∧ t ≤ 1) :
    (activeReference ρ δ hρ).toDefectSimulation.band w = fan (fun _ => δ) (fun _ => 1) w ∧
      dist (rectifierT.obs (rectifierT.run t w)) ((roundedT ρ).obs ((roundedT ρ).run t w)) ≤
        fan (fun _ => δ) (fun _ => 1) w + fan (gateCharge ∅ fun _ => 0) (fun _ => 1) w :=
  ⟨DefectReference.ofModes_band_of_no_gate (activeReference ρ δ hρ) rfl w
      (fun _ _ => Set.notMem_empty _),
    (activeReference ρ δ hρ).accumulation w ht (by
      show activeT.run t w = rectifierT.run t w
      rw [activeT_run, rectifierT_run_of_nonneg (by linarith [ht.1])])⟩

/-- **Composition of two rectifier secant witnesses** (`secant_compose_bound` on `relu_isSecant`): the two-kink clamp `x ↦ max (1 - max x 0) 0` admits a secant witness of operator norm at most `1` at every pair of inputs. -/
theorem rectifier_secants_compose (i z : ℝ) : ∃ T : ℝ →ₗ[ℝ] ℝ,
    GeneralLawSecant.IsSecant ((fun x : ℝ => max (1 - x) 0) ∘ fun x : ℝ => max x 0) i z T ∧
      ∀ u, ‖T u‖ ≤ 1 * 1 * ‖u‖ := by
  obtain ⟨S, hS, hSb, -⟩ := relu_isSecant i z
  obtain ⟨T, hT, hTb, -⟩ := relu_isSecant (1 - max i 0) (1 - max z 0)
  have hT' : GeneralLawSecant.IsSecant (fun x : ℝ => max (1 - x) 0) (max i 0) (max z 0) (-T) := by
    show max (1 - max z 0) 0 - max (1 - max i 0) 0 = (-T) (max z 0 - max i 0)
    have h : max (1 - max z 0) 0 - max (1 - max i 0) 0 = T (1 - max z 0 - (1 - max i 0)) := hT
    rw [h, LinearMap.neg_apply, ← map_neg]
    congr 1
    ring
  exact ⟨(-T).comp S, secant_compose_bound hS hT' (fun u => by rw [one_mul]; exact hSb u)
    (fun u => by rw [one_mul, LinearMap.neg_apply, norm_neg]; exact hTb u) zero_le_one⟩

/-- **Per-rival decision theorem on the flushed store** (`rival_chain_decision` via `firstMax_stable_of_rival_gaps`): rival `false`'s difference chain has band `1/4`, cleared by the ideal gap `1`. -/
theorem flushed_rival_decision :
    firstMax (fun b : Bool =>
      cond b ((roundedT flushQuarter).obs ((roundedT flushQuarter).run 1 [()])) 0) Finset.univ =
        some true := by
  have hrun : rectifierT.run 1 [()] = 1 := rectifierT_run_of_nonneg zero_le_one _
  refine rival_chain_decision (fun _ => roundedStore flushQuarter (1 / 4) flushQuarter_contact) [()] 1
    (fun _ => ⟨zero_le_one, le_rfl⟩) (σ := fun b : Bool => cond b 1 0) (a := true)
    (fun b _ hb => ?_) (fun b _ hb => ?_) ?_ ?_
  · cases b
    · show rectifierT.run 1 [()] = 1 - 0
      rw [hrun, sub_zero]
    · exact absurd rfl hb
  · cases b
    · show _ = _ - 0
      rw [sub_zero]
      rfl
    · exact absurd rfl hb
  · rw [firstMax_eq_some_iff_beats]
    refine ⟨Finset.mem_univ _, fun b _ => ?_, fun b _ hb => ?_⟩
    · cases b
      · exact zero_le_one
      · exact le_rfl
    · cases b
      · exact zero_lt_one
      · exact absurd hb (lt_irrefl _)
  · intro b _ hb
    cases b
    · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      show (([()] : List Unit).map fun _ => (1 / 4 : ℝ)).sum < 1 - 0
      norm_num
    · exact absurd rfl hb

/-- **Sharpness of the store's decision margin** (`firstMax_gap_robust_iff`): every score vector within `1/4` on each difference preserves the decision, while some vector within the full margin `1` changes it. -/
theorem store_decision_sharp :
    (∀ τ : Bool → ℝ, (∀ b ∈ Finset.univ, |((fun b : Bool => cond b (1 : ℝ) 0) true -
        (fun b : Bool => cond b (1 : ℝ) 0) b) - (τ true - τ b)| ≤ 1 / 4) →
      firstMax τ Finset.univ = some true) ∧
    ¬ (∀ τ : Bool → ℝ, (∀ b ∈ Finset.univ, |((fun b : Bool => cond b (1 : ℝ) 0) true -
        (fun b : Bool => cond b (1 : ℝ) 0) b) - (τ true - τ b)| ≤ 1) →
      firstMax τ Finset.univ = some true) := by
  have hσ : firstMax (fun b : Bool => cond b (1 : ℝ) 0) Finset.univ = some true := by
    rw [firstMax_eq_some_iff_beats]
    refine ⟨Finset.mem_univ _, fun b _ => ?_, fun b _ hb => ?_⟩
    · cases b
      · exact zero_le_one
      · exact le_rfl
    · cases b
      · exact zero_lt_one
      · exact absurd hb (lt_irrefl _)
  refine ⟨(firstMax_gap_robust_iff hσ).2 fun b _ hb => ?_, fun h => ?_⟩
  · cases b
    · exact ⟨fun _ => by norm_num, fun h => absurd h (by decide)⟩
    · exact absurd rfl hb
  · have h' := (firstMax_gap_robust_iff hσ).1 h false (Finset.mem_univ _) (by decide)
    have h'' := h'.1 (by decide)
    norm_num at h''

/-- **Decision-region selector on the store** (`decision_region_next`): viewing the rectifier as a mode system whose mode is the sign decision, on the positive region `0 < z` the step equals the active mode's identity map. -/
theorem store_decision_region {z : ℝ} (hz : 0 < z) :
    (ModeSystem.mk (fun p : ℝ => firstMax (storeGapRead.score p) storeGapRead.roster)
      (fun m p (_ : Unit) => if m = some true then p else 0)).next z () = z := by
  rw [decision_region_next storeGapRead.score storeGapRead.roster
    (fun m p (_ : Unit) => if m = some true then p else 0) (a := true) (Finset.mem_univ _)
    (fun b _ => by cases b; exacts [hz.le, le_rfl])
    (fun b _ hb => by cases b; exacts [hz, absurd hb (lt_irrefl _)]) (), if_pos rfl]

end VerificationKernel.Mechanics.Recovered.SoundBand
end
