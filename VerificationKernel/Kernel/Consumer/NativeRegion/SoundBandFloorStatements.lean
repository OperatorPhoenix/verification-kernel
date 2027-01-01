import VerificationKernel.Kernel.Consumer.NativeRegion.SoundBandDepthRegion
import VerificationKernel.Kernel.Consumer.NativeRegion.SoundBandProductEroded

/-! Kernel floor statements on depth stages and three-member band decision certificates. -/

section
namespace VerificationKernel.Mechanics.Recovered.SoundBand
open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-! Kernel floor statements on depth stages and three-member band decisions. -/

/-- The depth chain's ideal stages: `z ↦ max (z + b k) 0`. -/
noncomputable def depthIStage (k : ℕ) (z : ℝ) : ℝ := max (z + depthBias k) 0
/-- The depth chain's realized stages: the ideal stage plus the stage's contact. -/
noncomputable def depthRStage (k : ℕ) (z : ℝ) : ℝ := max (z + depthBias k) 0 + depthContact k

theorem depth_ideal_flow (k : ℕ) : flow depthIStage k 0 1 = depthIdeal k := by
  induction k with
  | zero => rw [flow_self]; rfl
  | succ k ih => rw [flow_succ_left depthIStage (Nat.zero_le k), ih]; rfl

theorem depth_real_flow (k : ℕ) : flow depthRStage k 0 1 = depthReal k := by
  induction k with
  | zero => rw [flow_self]; rfl
  | succ k ih => rw [flow_succ_left depthRStage (Nat.zero_le k), ih]; rfl

/-- **The tie on the depth chain** (`devFrom_flow`): the depth chain's deviation stages are the realized stages about the ideal run from `1`, so the deviation run equals the realized run minus the ideal run at every prefix. -/
theorem depth_devFrom : devFrom depthIStage depthRStage 1 = depthDev := by
  funext k y
  show max (flow depthIStage k 0 1 + y + depthBias k) 0 + depthContact k - flow depthIStage (k + 1) 0 1 = depthDev k y
  rw [depth_ideal_flow, depth_ideal_flow]
  rfl

theorem depthDev_flow_of_tie (k : ℕ) : flow depthDev k 0 0 = depthReal k - depthIdeal k := by
  rw [← depth_devFrom, devFrom_flow, add_zero, depth_real_flow, depth_ideal_flow]

/-- **The envelope on the depth chain** (`ChainPass.on_region_band_of_envelope`). -/
theorem depth_envelope :
    |depthReal 0 - depthIdeal 0| ≤ 0 ∧ |depthReal 1 - depthIdeal 1| ≤ 1 / 4 ∧ |depthReal 2 - depthIdeal 2| ≤ 1 / 4 ∧
      |depthReal 3 - depthIdeal 3| ≤ 1 / 4 := by
  have h := depthPass.on_region_band_of_envelope 3 depthQuarterBand depthQuarterCharge depth_rows
    depth_quarter_dominates depth_quarter_charges
  have e : ∀ k ≤ 3, |depthReal k - depthIdeal k| ≤ depthQuarterBand k () := fun k hk => by
    rw [← depthDev_flow]; exact h k hk () (Finset.mem_univ _)
  exact ⟨(e 0 (by norm_num)).trans_eq (by norm_num [depthQuarterBand]),
    (e 1 (by norm_num)).trans_eq (by norm_num [depthQuarterBand]),
    (e 2 (by norm_num)).trans_eq (by norm_num [depthQuarterBand]),
    (e 3 le_rfl).trans_eq (by norm_num [depthQuarterBand])⟩

/-- **The product about the realized centre on the product chain** (`product_about_centre`). -/
theorem product_realized_centre :
    |(2 + (flow prodDev 1 0 0).1) * (3 + (flow prodDev 1 0 0).2) - 2 * 3 -
        ((3 + (flow prodDev 1 0 0).2) * ((2 + (flow prodDev 1 0 0).1) - 2) +
          (2 + (flow prodDev 1 0 0).1) * ((3 + (flow prodDev 1 0 0).2) - 3))| ≤
      0 * |(2 + (flow prodDev 1 0 0).1) - 2| + (1 / 8) * |(3 + (flow prodDev 1 0 0).2) - 3| ∧
    0 * |(2 + (flow prodDev 1 0 0).1) - 2| + (1 / 8) * |(3 + (flow prodDev 1 0 0).2) - 3| = prodCharge 1 false := by
  have h1 : flow prodDev 1 0 0 = (1 / 8, -1 / 8) := by
    show flow prodDev (0 + 1) 0 0 = _
    rw [flow_succ_left prodDev (Nat.zero_le 0), flow_self]
    exact Prod.ext (by norm_num [prodDev]) (by norm_num [prodDev])
  exact ⟨product_about_centre _ _ _ _ _ _ 0 (1 / 8) (by rw [sub_self, abs_zero]) (by rw [h1]; norm_num),
    by rw [h1]; norm_num [prodCharge]⟩

private lemma flushed_runs :
    rectifierT.run 1 [()] = 1 ∧
    (roundedT flushQuarter).obs ((roundedT flushQuarter).run (7 / 8) [()]) = 7 / 8 :=
  ⟨rectifierT_run_of_nonneg zero_le_one _, by
    rw [Transducer.run_cons, Transducer.run_nil]
    show flushQuarter (cond (decide ((0 : ℝ) < 7 / 8)) (7 / 8) 0) = 7 / 8
    rw [decide_eq_true (by norm_num)]; unfold flushQuarter; norm_num⟩

/-- **The floor's decision clause on the flushed store** (`floor_decision`). -/
theorem flushed_floor_decision :
    firstMax (storeDecisionRead.score (rectifierT.obs (rectifierT.run 1 [()]))) storeDecisionRead.roster = some true ∧
      firstMax (storeDecisionRead.score ((roundedT flushQuarter).obs ((roundedT flushQuarter).run (7 / 8) [()])))
        storeDecisionRead.roster = some true := by
  obtain ⟨hrun, hflush⟩ := flushed_runs
  have h := floor_decision (σ := storeDecisionRead.score (rectifierT.obs (rectifierT.run 1 [()])))
    (τ := storeDecisionRead.score ((roundedT flushQuarter).obs ((roundedT flushQuarter).run (7 / 8) [()])))
    (L := storeDecisionRead.roster) (a := true) (Finset.mem_univ _) (fun _ => 1) (fun _ => 1 / 8) ∅
    (fun b _ hb => by
      cases b
      · change (1 : ℝ) ≤ rectifierT.run 1 [()] - 0; rw [hrun]; norm_num
      · exact absurd rfl hb)
    (fun _ _ _ => by norm_num) (fun b _ hb => absurd hb (by cases b <;> decide))
    (fun b _ hb => by
      cases b
      · change |(rectifierT.run 1 [()] - 0) - ((roundedT flushQuarter).obs ((roundedT flushQuarter).run (7 / 8) [()]) - 0)| ≤ 1 / 8
        rw [hrun, hflush]; norm_num [abs_of_pos]
      · exact absurd rfl hb)
    (fun _ _ _ _ => ⟨fun _ => by norm_num, fun _ => by norm_num⟩)
  exact ⟨h.1, h.2.2 rfl⟩

/-- **Three members on the flushed store**: member `0` scores the store's value, member `1` `15/16`, member `2` `0`. -/
noncomputable def storeThreeRead : DecisionRead ℝ (Fin 3) where
  score := fun p => ![p, 15 / 16, 0]
  roster := Finset.univ
  score_lip := fun p q b => by rw [Real.dist_eq]; fin_cases b <;> simp

/-- **The floor's band branch on the flushed store** (`floor_decision` with `U = {1}`). -/
theorem three_member_band_decision :
    firstMax (storeThreeRead.score (rectifierT.obs (rectifierT.run 1 [()]))) storeThreeRead.roster = some 0 ∧
      (∃ w, firstMax (storeThreeRead.score ((roundedT flushQuarter).obs ((roundedT flushQuarter).run (7 / 8) [()])))
          storeThreeRead.roster = some w ∧ (w = 0 ∨ w ∈ ({1} : Finset (Fin 3)))) ∧
      firstMax (storeThreeRead.score ((roundedT flushQuarter).obs ((roundedT flushQuarter).run (7 / 8) [()])))
          storeThreeRead.roster = some 1 ∧
      storeThreeRead.score (rectifierT.obs (rectifierT.run 1 [()])) 0 -
          storeThreeRead.score (rectifierT.obs (rectifierT.run 1 [()])) 1 < 3 / 8 := by
  obtain ⟨hrun, hflush⟩ := flushed_runs
  set p := rectifierT.obs (rectifierT.run 1 [()]) with hp
  set q := (roundedT flushQuarter).obs ((roundedT flushQuarter).run (7 / 8) [()]) with hq
  have hp1 : p = 1 := by rw [hp, hrun]; rfl
  have hacc : dist p q ≤ 3 / 8 := by
    have h := (roundedStore flushQuarter (1 / 4) flushQuarter_contact).toDefectSimulation.accumulation_from [()]
      (s := 1) (t := 7 / 8) ⟨by norm_num, by norm_num⟩ trivial trivial (ε := 1 / 8)
      (by show |(1 : ℝ) - 7 / 8| ≤ 1 / 8; norm_num [abs_of_pos])
    exact h.trans (le_of_eq (by show 1 * (1 / 8 : ℝ) + ((1 / 4 : ℝ) * 1 + 0) = 3 / 8; norm_num))
  have h := floor_decision (σ := storeThreeRead.score p) (τ := storeThreeRead.score q) (L := storeThreeRead.roster)
    (a := 0) (Finset.mem_univ _) (fun b => storeThreeRead.score p 0 - storeThreeRead.score p b) (fun _ => 3 / 8) {1}
    (fun _ _ _ => le_rfl) (fun b _ hb => absurd hb (Fin.not_lt_zero b))
    (fun b _ hb => by
      fin_cases b
      · exact absurd hb (lt_irrefl _)
      · simp [storeThreeRead, hp1]; norm_num
      · simp [storeThreeRead, hp1])
    (fun b _ hb => by
      fin_cases b
      · exact absurd rfl hb
      · simpa [storeThreeRead, Real.dist_eq] using hacc
      · simpa [storeThreeRead, Real.dist_eq] using hacc)
    (fun b _ hb hbU => by
      fin_cases b
      · exact absurd rfl hb
      · exact absurd (Finset.mem_singleton_self _) hbU
      · exact ⟨fun h => absurd h (Fin.not_lt_zero _), fun _ => by simp [storeThreeRead, hp1]; norm_num⟩)
  have hreal : firstMax (storeThreeRead.score q) storeThreeRead.roster = some 1 := by
    rw [firstMax_eq_some_iff_beats]
    refine ⟨Finset.mem_univ _, fun b _ => ?_, fun b _ hb => ?_⟩
    · fin_cases b <;> simp [storeThreeRead, hflush] <;> norm_num
    · fin_cases b
      · simp [storeThreeRead, hflush]; norm_num
      · exact absurd hb (lt_irrefl _)
      · exact absurd hb (by decide)
  exact ⟨h.1, h.2.1, hreal, by simp [storeThreeRead, hp1]; norm_num⟩

/-- **Concrete sigmoid-about-centre certificate** (`sigmoid_about_centre`): at the binary32 centre `255783/524288` inside `[8785185346085363, 8792080820663755] / 2^54`, the exact sigmoid deviation from the centre to the far endpoint `L` is bounded by the `9623/100000` curvature charge, which lies strictly below the float64 constant `0.0963`. -/
theorem box_gate_sigmoid_about_centre :
    (8785185346085363 / 18014398509481984 : ℝ) ≤ 255783 / 524288 ∧ (255783 / 524288 : ℝ) ≤ 8792080820663755 / 18014398509481984 ∧
    |Real.sigmoid (8785185346085363 / 18014398509481984) - Real.sigmoid (255783 / 524288) -
        sigmoidSlope (255783 / 524288) * (8785185346085363 / 18014398509481984 - 255783 / 524288)| ≤
      9623 / 100000 * max (8792080820663755 / 18014398509481984 - 255783 / 524288) (255783 / 524288 - 8785185346085363 / 18014398509481984) *
        |(8785185346085363 / 18014398509481984 : ℝ) - 255783 / 524288| ∧
    (9623 / 100000 : ℝ) ≤ 1734786576463115 / 18014398509481984 := by
  have hc : (255783 / 524288 : ℝ) ∈ Set.Icc (8785185346085363 / 18014398509481984) (8792080820663755 / 18014398509481984) :=
    ⟨by norm_num, by norm_num⟩
  have hLU : (8785185346085363 / 18014398509481984 : ℝ) ≤ 8792080820663755 / 18014398509481984 := by norm_num
  exact ⟨hc.1, hc.2, sigmoid_about_centre (z := 8785185346085363 / 18014398509481984) (i := 255783 / 524288)
    hc ⟨le_rfl, hLU⟩ hc, by norm_num⟩

end VerificationKernel.Mechanics.Recovered.SoundBand

end
