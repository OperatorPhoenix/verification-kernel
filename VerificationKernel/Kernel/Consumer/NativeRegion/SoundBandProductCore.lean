import VerificationKernel.Kernel.Consumer.NativeRegion.SoundBandWideSwitch

/-! Bilinear product chain regional bounds, decision reads, and flushed rectifier store traces. -/

section
namespace VerificationKernel.Mechanics.Recovered.SoundBand
open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-! The product chain: a chain with a bilinear stage and no selector, certified through `ChainPass.on_region`. -/

/-- The product chain's deviation stages about its ideal trajectory. -/
noncomputable def prodDev : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, y => (y.1 + 1 / 8, y.2 - 1 / 8)
  | _, y => ((2 + y.1) * (3 + y.2) - 2 * 3, 0)

/-- Its reference stages: the identity, then the ideal product's first-order map at `(2, 3)`. -/
noncomputable def prodRef : ℕ → ℝ × ℝ →+ ℝ × ℝ
  | 0 => AddMonoidHom.id _
  | _ =>
    { toFun := fun y => (3 * y.1 + 2 * y.2, 0)
      map_zero' := by simp
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_
        · show 3 * (a.1 + b.1) + 2 * (a.2 + b.2) = 3 * a.1 + 2 * a.2 + (3 * b.1 + 2 * b.2)
          ring
        · show (0 : ℝ) = 0 + 0
          ring }

/-- The rows of the two coordinate reads through the reference stages: `(3, 2)` for the product's read
of the two held values, the coordinate itself across an identity. -/
noncomputable def prodRow : ℕ → Bool → ℕ → Bool → ℝ
  | 2, false, 0, l => cond l 2 3
  | 2, true, 0, _ => 0
  | _, i, _, l => if i = l then 1 else 0

/-- Its bands: `0` entering the first stage, `1/8` on each factor entering the product, `41/64` on the
product's output. -/
noncomputable def prodBand : ℕ → Bool → ℝ
  | 0, _ => 0
  | 1, _ => 1 / 8
  | _, b => cond b 0 (41 / 64)

/-- Its charges: the contacts `1/8` at the first stage; at the product the product of the two entering
bands, `1/64`. -/
noncomputable def prodCharge : ℕ → Bool → ℝ
  | 0, _ => 1 / 8
  | _, b => cond b 0 (1 / 64)

/-- **The product chain as a chain for the pass**: two coordinates, no selector (the mode type is
`Unit`), and no charge rule of its own: its bands and charges are `prodBand` and `prodCharge`. -/
noncomputable def prodPass : ChainPass (ℝ × ℝ) Bool Unit where
  C := Finset.univ
  dev := prodDev
  ref := prodRef
  coord := wideCoord
  pre := fun _ b => wideCoord b
  ideal := fun _ _ => 0
  sel := fun _ _ _ => ()
  row := prodRow
  defect := fun _ _ => 0
  gate := fun _ _ _ => 0

/-- **A bilinear stage read through the pass on a region** (`ChainPass.on_region` on `prodPass`). -/
theorem product_on_region :
    flow prodDev 2 0 0 = (7 / 64, 0) ∧ |(flow prodDev 2 0 0).1| ≤ 41 / 64 ∧
      |(flow prodDev 1 0 0).1| ≤ 1 / 8 ∧ |(flow prodDev 1 0 0).2| ≤ 1 / 8 ∧
      prodCharge 1 false = prodBand 1 false * prodBand 1 true ∧
      |(prodRef 1 (flow prodDev 1 0 0) - prodDev 1 (flow prodDev 1 0 0)).1| = prodCharge 1 false := by
  have h1 : flow prodDev 1 0 0 = (1 / 8, -1 / 8) := by
    show flow prodDev (0 + 1) 0 0 = _
    rw [flow_succ_left prodDev (Nat.zero_le 0), flow_self]
    exact Prod.ext (by norm_num [prodDev]) (by norm_num [prodDev])
  have h2 : flow prodDev 2 0 0 = (7 / 64, 0) := by
    show flow prodDev (1 + 1) 0 0 = _
    rw [flow_succ_left prodDev (Nat.zero_le 1), h1]
    exact Prod.ext (by norm_num [prodDev]) (by norm_num [prodDev])
  have hrow : ∀ k ≤ 2, ∀ i ∈ prodPass.C, ∀ j < k, ∀ y : ℝ × ℝ,
      prodPass.pre k i (flow (fun k => prodPass.ref k) k (j + 1) y) =
        ∑ l ∈ prodPass.C, prodPass.row k i j l * prodPass.coord l y := fun k hk i _ j hj y => by
    show wideCoord i (flow (fun k => (prodRef k : ℝ × ℝ → ℝ × ℝ)) k (j + 1) y) =
      ∑ l ∈ (Finset.univ : Finset Bool), prodRow k i j l * wideCoord l y
    rw [Fintype.sum_bool]
    interval_cases k <;> interval_cases j <;> cases i
    · show y.1 = 0 * y.2 + 1 * y.1; ring
    · show y.2 = 1 * y.2 + 0 * y.1; ring
    · show 3 * y.1 + 2 * y.2 = 2 * y.2 + 3 * y.1; ring
    · show (0 : ℝ) = 0 * y.2 + 0 * y.1; ring
    · show y.1 = 0 * y.2 + 1 * y.1; ring
    · show y.2 = 1 * y.2 + 0 * y.1; ring
  have hB : ∀ k ≤ 2, ∀ i ∈ prodPass.C, prodPass.bandOf prodCharge k i ≤ prodBand k i := fun k hk i _ => by
    show (∑ j ∈ Finset.range k, ∑ l ∈ (Finset.univ : Finset Bool), |prodRow k i j l| * prodCharge j l) ≤ prodBand k i
    interval_cases k <;> cases i <;>
      norm_num [Finset.sum_range_succ, Fintype.sum_bool, prodRow, prodCharge, prodBand]
  have hcharge : ∀ k < 2, ∀ y : ℝ × ℝ, (∀ l ∈ prodPass.C, |prodPass.pre k l y| ≤ prodBand k l) →
      ∀ i ∈ prodPass.C, |prodPass.coord i (prodPass.ref k y - prodPass.dev k y)| ≤ prodCharge k i := fun k hk y hy i _ => by
    have hy1 : |y.1| ≤ prodBand k false := hy false (Finset.mem_univ _)
    have hy2 : |y.2| ≤ prodBand k true := hy true (Finset.mem_univ _)
    interval_cases k <;> cases i
    · show |y.1 - (y.1 + 1 / 8)| ≤ 1 / 8; rw [show y.1 - (y.1 + 1 / 8) = -(1 / 8) by ring]; norm_num
    · show |y.2 - (y.2 - 1 / 8)| ≤ 1 / 8; rw [show y.2 - (y.2 - 1 / 8) = 1 / 8 by ring]; norm_num
    · show |3 * y.1 + 2 * y.2 - ((2 + y.1) * (3 + y.2) - 2 * 3)| ≤ 1 / 64
      exact (product_charge 2 3 y.1 y.2 (1 / 8) (1 / 8) hy1 hy2).trans (by norm_num)
    · show |(0 : ℝ) - 0| ≤ 0; norm_num
  obtain ⟨hb, -⟩ := prodPass.on_region 2 prodBand prodCharge hrow hB hcharge
  refine ⟨h2, hb 2 le_rfl false (Finset.mem_univ _), hb 1 (by norm_num) false (Finset.mem_univ _),
    hb 1 (by norm_num) true (Finset.mem_univ _), by norm_num [prodCharge, prodBand], ?_⟩
  rw [h1]
  show |3 * (1 / 8 : ℝ) + 2 * (-1 / 8) - ((2 + 1 / 8) * (3 + -1 / 8) - 2 * 3)| = 1 / 64
  norm_num [abs_of_pos]

/-- The positive scalings: admitted moves of the rectifier's active half-line. -/
def positiveScalings : Set (ℝ → ℝ) := {p | ∃ c : ℝ, 0 < c ∧ p = fun x => c * x}

/-- **The gate law on the rectifier** (`ModeSystem.one_mode_iff_no_gate`, `next_eq_of_no_gate`): the positive half-line is preserved and connected by positive scalings, none of which is a sign gate, so the rectifier operates in one mode there as the identity. -/
theorem rectifier_scaling_frame :
    (∀ t ∈ {x : ℝ | 0 < x}, rectifierModes.selector t = rectifierModes.selector 1) ∧
      ∀ t ∈ {x : ℝ | 0 < x}, rectifierModes.next t () = t := by
  have closed : ∀ p ∈ positiveScalings, ∀ s ∈ {x : ℝ | 0 < x}, p s ∈ {x : ℝ | 0 < x} := by
    rintro p ⟨c, hc, rfl⟩ s hs
    exact mul_pos hc hs
  have connected : ∀ t ∈ {x : ℝ | 0 < x},
      Relation.ReflTransGen (ModeSystem.Move {x : ℝ | 0 < x} positiveScalings) 1 t := by
    intro t ht
    exact Relation.ReflTransGen.single
      ⟨(one_pos : (0 : ℝ) < 1), fun x => t * x, ⟨t, ht, rfl⟩, mul_one t⟩
  have nogate : ∀ p ∈ positiveScalings, ¬ rectifierModes.IsGate {x : ℝ | 0 < x} p := by
    rintro p ⟨c, hc, rfl⟩ ⟨s, -, hne⟩
    exact hne (by
      show decide (0 < c * s) = decide (0 < s)
      exact decide_eq_decide.2 (mul_pos_iff_of_pos_left hc))
  refine ⟨(rectifierModes.one_mode_iff_no_gate closed connected).2 nogate, fun t ht => ?_⟩
  rw [rectifierModes.next_eq_of_no_gate connected nogate ht ()]
  show cond (decide ((0 : ℝ) < 1)) t 0 = t
  rw [decide_eq_true (one_pos : (0 : ℝ) < 1), cond_true]

/-- The translations of the line. -/
def lineTranslations : Set (ℝ → ℝ) := {p | ∃ c : ℝ, p = fun x => x + c}

/-- **Converse of the gate law on the rectifier** (`one_mode_iff_no_gate`): since the real line is connected by translations and the sign read is nonconstant, some translation is a gate of the rectifier. -/
theorem rectifier_translation_gate :
    ∃ p ∈ lineTranslations, rectifierModes.IsGate Set.univ p := by
  have closed : ∀ p ∈ lineTranslations, ∀ s ∈ (Set.univ : Set ℝ), p s ∈ (Set.univ : Set ℝ) :=
    fun _ _ _ _ => Set.mem_univ _
  have connected : ∀ t ∈ (Set.univ : Set ℝ),
      Relation.ReflTransGen (ModeSystem.Move Set.univ lineTranslations) 0 t := fun t _ =>
    Relation.ReflTransGen.single ⟨Set.mem_univ _, fun x => x + t, ⟨t, rfl⟩, zero_add t⟩
  have notconst :
      ¬ ∀ t ∈ (Set.univ : Set ℝ), rectifierModes.selector t = rectifierModes.selector 0 := by
    intro h
    have h1 := h 1 (Set.mem_univ _)
    have e1 : rectifierModes.selector 1 = true := decide_eq_true one_pos
    have e0 : rectifierModes.selector 0 = false := decide_eq_false (lt_irrefl 0)
    rw [e1, e0] at h1
    exact Bool.true_eq_false_eq_False h1
  by_contra hno
  exact notconst ((rectifierModes.one_mode_iff_no_gate closed connected).2
    fun p hp hg => hno ⟨p, hp, hg⟩)

/-- **The frozen-mode run on the active half-line** (`ModeSystem.run_eq_modeRun`): from a positive
state every applied state is positive, so the rectifier's run is the active mode's run. -/
theorem rectifier_active_run {s : ℝ} (hs : 0 < s) (w : List Unit) :
    rectifierModes.Applies {x : ℝ | 0 < x} s w ∧
      rectifierModes.run s w = rectifierModes.modeRun true s w := by
  have happ : ∀ (w : List Unit) (s : ℝ), 0 < s → rectifierModes.Applies {x : ℝ | 0 < x} s w := by
    intro w
    induction w with
    | nil => intro _ _; trivial
    | cons e w ih =>
        intro s hs
        refine ⟨hs, ih _ ?_⟩
        cases e
        rw [rectifierModes_next, max_eq_left hs.le]
        exact hs
  exact ⟨happ w s hs, rectifierModes.run_eq_modeRun (m := true) (fun x hx => decide_eq_true hx) w s
    (happ w s hs)⟩

/-- **The frame order of the flushed store** (`modeTrace_isModePath`, `modeReach_run`, `modeReach_rank`). -/
theorem flushed_store_frames :
    (roundedModes flushQuarter).modeTrace (1 / 8) [()] = [true, false] ∧
      (roundedModes flushQuarter).IsModePath (Set.Icc 0 1) [true, false] ∧
      (roundedModes flushQuarter).ModeReach (Set.Icc 0 1) true false ∧
      ¬ (roundedModes flushQuarter).ModeReach (Set.Icc 0 1) false true ∧
      ∀ m m', (roundedModes flushQuarter).ModeReach (Set.Icc 0 1) m m' →
        (roundedModes flushQuarter).ModeReach (Set.Icc 0 1) m' m → m = m' := by
  have s0 : (roundedModes flushQuarter).selector (1 / 8) = true := decide_eq_true (by norm_num)
  have s1 : (roundedModes flushQuarter).selector ((roundedModes flushQuarter).next (1 / 8) ()) = false := by
    rw [roundedModes_next, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    unfold flushQuarter; rw [if_pos (by norm_num)]; exact decide_eq_false (lt_irrefl 0)
  have tr : (roundedModes flushQuarter).modeTrace (1 / 8) [()] = [true, false] := by
    rw [ModeSystem.modeTrace_cons, ModeSystem.modeTrace_nil, s0, s1]
  have happ : (roundedModes flushQuarter).Applies (Set.Icc 0 1) (1 / 8) [()] :=
    ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  have rise : ∀ m m', m ≠ m' → (roundedModes flushQuarter).ModeStep (Set.Icc 0 1) m m' →
      (fun b : Bool => cond b 0 1) m < (fun b : Bool => cond b 0 1) m' := by
    rintro m m' hne ⟨s, -, hs, e, he⟩
    cases m <;> cases m'
    · exact absurd rfl hne
    · exfalso; cases e
      rw [roundedModes_next, max_eq_right (not_lt.1 (of_decide_eq_false hs))] at he
      have h0 : flushQuarter 0 = 0 := by unfold flushQuarter; rw [if_pos (by norm_num)]
      rw [h0] at he; exact absurd (of_decide_eq_true he) (lt_irrefl 0)
    · exact Nat.zero_lt_one
    · exact absurd rfl hne
  refine ⟨tr, ?_, ?_, fun h => ?_, fun m m' h₁ h₂ =>
    (roundedModes flushQuarter).modeReach_antisymm_of_rank _ _ rise h₁ h₂⟩
  · have h := (roundedModes flushQuarter).modeTrace_isModePath (Set.Icc 0 1) [()] (1 / 8) happ; rwa [tr] at h
  · have h := (roundedModes flushQuarter).modeReach_run (Set.Icc 0 1) [()] (1 / 8) happ
    rwa [s0, ModeSystem.run_cons, ModeSystem.run_nil, s1] at h
  · rcases (roundedModes flushQuarter).modeReach_rank _ _ rise h with heq | hlt
    · exact Bool.false_ne_true heq
    · exact absurd hlt (by decide)

/-- **Modes met by the flushed store** (`modesMet_reachable`, `modesMet_finite`): from `1/8` under one event the store reaches the inactive mode, which is mode-reachable from the start, and the set of modes met is finite. -/
theorem flushed_store_modes_met :
    false ∈ (roundedModes flushQuarter).modesMet (Set.Icc 0 1) {[()]} ∧
      (∃ s ∈ Set.Icc (0 : ℝ) 1, (roundedModes flushQuarter).ModeReach (Set.Icc 0 1)
        ((roundedModes flushQuarter).selector s) false) ∧
      ((roundedModes flushQuarter).modesMet (Set.Icc 0 1) {[()]}).Finite := by
  have tr := flushed_store_frames.1
  have hmem : false ∈ (roundedModes flushQuarter).modesMet (Set.Icc 0 1) {[()]} :=
    ⟨1 / 8, ⟨by norm_num, by norm_num⟩, [()], rfl, ⟨⟨by norm_num, by norm_num⟩, trivial⟩,
      by rw [tr]; simp⟩
  exact ⟨hmem, (roundedModes flushQuarter).modesMet_reachable _ _ hmem,
    (roundedModes flushQuarter).modesMet_finite _ _⟩

/-- The store's sign decision as a score read: member `true` scores the value, member `false` zero. -/
noncomputable def storeDecisionRead : DecisionRead ℝ Bool where
  score := fun p b => cond b p 0
  roster := Finset.univ
  score_lip := fun p q b => by
    rw [Real.dist_eq]
    cases b
    · simp
    · exact le_rfl

/-- **The decision theorem's score form on the store** (`decision_agreement`, `decision_agreement_from`). -/
theorem flushed_store_decision :
    firstMax (storeDecisionRead.score
        ((roundedT flushQuarter).obs ((roundedT flushQuarter).run 1 [()]))) storeDecisionRead.roster =
        some true ∧
      firstMax (storeDecisionRead.score
        ((roundedT flushQuarter).obs ((roundedT flushQuarter).run (7 / 8) [()])))
        storeDecisionRead.roster = some true := by
  have hrun : rectifierT.run 1 [()] = 1 := rectifierT_run_of_nonneg zero_le_one _
  have hideal : firstMax (storeDecisionRead.score (rectifierT.obs (rectifierT.run 1 [()])))
      storeDecisionRead.roster = some true := by
    rw [hrun, firstMax_eq_some_iff_beats]
    refine ⟨Finset.mem_univ _, fun b _ => by cases b; exacts [zero_le_one, le_rfl],
      fun b _ hb => by cases b; exacts [zero_lt_one, absurd hb (lt_irrefl _)]⟩
  refine ⟨(roundedStore flushQuarter (1 / 4) flushQuarter_contact).toDefectSimulation.decision_agreement
    storeDecisionRead [()] (t := 1) ⟨zero_le_one, le_rfl⟩ hideal
    (clearsBand_of_margin fun b _ hb => by
      cases b
      · show 2 * _ < storeDecisionRead.score (rectifierT.obs (rectifierT.run 1 [()])) true -
          storeDecisionRead.score (rectifierT.obs (rectifierT.run 1 [()])) false
        rw [hrun]; show 2 * ((1 / 4 : ℝ) * 1 + 0) < 1 - 0; norm_num
      · exact absurd rfl hb),
    (roundedStore flushQuarter (1 / 4) flushQuarter_contact).toDefectSimulation.decision_agreement_from
    storeDecisionRead [()] (s := 1) (t := 7 / 8) ⟨by norm_num, by norm_num⟩ trivial trivial
    (ε := 1 / 8) (by show |(1 : ℝ) - 7 / 8| ≤ 1 / 8; norm_num [abs_of_pos]) hideal
    (clearsBand_of_margin fun b _ hb => by
      cases b
      · rw [hrun]; show 2 * (1 * (1 / 8 : ℝ) + ((1 / 4 : ℝ) * 1 + 0)) < 1 - 0; norm_num
      · exact absurd rfl hb)⟩

/-- The rectifier in half units: the state holds twice the value, and the observation reads it
back. -/
noncomputable def halfUnitT : Transducer ℝ Unit Unit ℝ where
  step := fun u _ => max u 0
  out := fun _ _ => ()
  obs := fun u => u / 2

/-- **An exact dialect in half units:** the rectifier represented in half units is a zero-defect simulation of the rectifier via the halving read-back, commuting exactly by positive homogeneity. -/
noncomputable def halfUnitStore : DefectSimulation rectifierT halfUnitT where
  Inv := fun _ => True
  embed := fun u => u / 2
  Dom := fun _ => True
  disp := fun x y => |x - y|
  defect := fun _ => 0
  sens := fun _ => 1
  inv_step := fun _ _ _ => trivial
  obs_embed := fun _ _ => rfl
  dom_ideal := fun _ _ _ => trivial
  dom_real := fun _ _ _ => trivial
  defect_step := fun u e _ => by
    cases e
    show |rectifierModes.next (u / 2) () - max u 0 / 2| ≤ 0
    have hm : max (u / 2) 0 = max u 0 / 2 := by
      rcases le_total 0 u with h | h
      · rw [max_eq_left h, max_eq_left (by linarith)]
      · rw [max_eq_right h, max_eq_right (by linarith), zero_div]
    rw [rectifierModes_next, hm, sub_self, abs_zero]
  sens_nonneg := fun _ => zero_le_one
  sens_lip := fun v x y _ _ => by
    rw [one_mul, Real.dist_eq]
    exact rectifierT_run_lip v x y

/-- **Zero-defect exactness of the half-unit dialect** (`dist_eq_zero_of_zero_defect` via `band_eq_zero`): along every word and from every state, the half-unit rectifier observes the exact same value as the rectifier from the read-back state. -/
theorem exact_store (w : List Unit) (u : ℝ) :
    dist (rectifierT.obs (rectifierT.run (u / 2) w)) (halfUnitT.obs (halfUnitT.run u w)) = 0 :=
  halfUnitStore.dist_eq_zero_of_zero_defect (fun _ => rfl) w u trivial

/-- **The ideal as its own reference on a store** (`DefectReference.ideal`, `ideal_band`): its band is
the fidelity law's, and the reference form of the law is the law there, the remainder fan zero. -/
theorem store_ideal_reference (ρ : ℝ → ℝ) (δ : ℝ)
    (hρ : ∀ y, 0 ≤ y → y ≤ 1 → |ρ y - y| ≤ δ ∧ 0 ≤ ρ y ∧ ρ y ≤ 1) (w : List Unit) {t : ℝ}
    (ht : 0 ≤ t ∧ t ≤ 1) :
    (DefectReference.ideal (roundedStore ρ δ hρ).toDefectSimulation (fun x y z => abs_sub_le x y z)
        (fun x => by show |x - x| ≤ 0; simp)).toDefectSimulation.band w =
          (roundedStore ρ δ hρ).toDefectSimulation.band w ∧
      dist (rectifierT.obs (rectifierT.run t w)) ((roundedT ρ).obs ((roundedT ρ).run t w)) ≤
        fan (fun _ => δ) (fun _ => 1) w + fan (fun _ => 0) (fun _ => 1) w :=
  ⟨DefectReference.ideal_band _ _ _ w,
    (DefectReference.ideal (roundedStore ρ δ hρ).toDefectSimulation (fun x y z => abs_sub_le x y z)
      (fun x => by show |x - x| ≤ 0; simp)).accumulation w ht rfl⟩

/-- The rectifier holds `1` along every word. -/
theorem flushed_run_one (u : List Unit) : rectifierModes.run 1 u = 1 :=
  (rectifierModes.toTransducer_run (fun _ _ => ()) id 1 u).symm.trans
    (rectifierT_run_of_nonneg zero_le_one u)

/-- On the flushed store from `1`, at every prefix of three events the band (a quarter per event) is
below the margin `1`: no gate (`rectifier_noGate_iff`). -/
theorem flushed_prefix_nogate (k : ℕ) (hk : k ≤ 3) :
    NoGateOn (fun z : ℝ => decide (0 < z)) (rectifierModes.run 1 ([(), (), ()].take k))
      (Metric.closedBall (rectifierModes.run 1 ([(), (), ()].take k))
        ((roundedStore flushQuarter (1 / 4) flushQuarter_contact).toDefectSimulation.band
          ([(), (), ()].take k))) := by
  rw [flushed_run_one, WeightedChain.band_eq_sum]
  show NoGateOn rectifierModes.selector 1 (Metric.closedBall 1 _)
  rw [rectifier_noGate_iff]
  refine ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩
  interval_cases k <;> norm_num [roundedStore]

/-- **Mode fidelity along a gate-free word** (`ModeFidelity.modeTrace_eq`, `frozen_accumulation`, `certified_of_noGate`): on the flushed store from `1` over three events, the realized mode trace matches the ideal, both runs agree with their active frozen-mode runs within the band, and the read-back is certified. -/
theorem flushed_store_mode_trace :
    (roundedModes flushQuarter).modeTrace 1 [(), (), ()] = rectifierModes.modeTrace 1 [(), (), ()] ∧
      (rectifierModes.run 1 [(), (), ()] = rectifierModes.modeRun true 1 [(), (), ()] ∧
        (roundedModes flushQuarter).run 1 [(), (), ()] =
          (roundedModes flushQuarter).modeRun true 1 [(), (), ()] ∧
        dist (rectifierModes.modeRun true 1 [(), (), ()])
            ((roundedModes flushQuarter).modeRun true 1 [(), (), ()]) ≤
          (roundedStore flushQuarter (1 / 4) flushQuarter_contact).toDefectSimulation.band
            [(), (), ()]) ∧
      rectifierModes.selector ((roundedModes flushQuarter).run 1 [(), (), ()]) =
        rectifierModes.selector (rectifierModes.run 1 [(), (), ()]) := by
  have h1 : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨(roundedFidelity flushQuarter (1 / 4) flushQuarter_contact).modeTrace_eq [(), (), ()] h1
      (fun k hk => flushed_prefix_nogate k hk),
    (roundedFidelity flushQuarter (1 / 4) flushQuarter_contact).frozen_accumulation [(), (), ()] h1
      (m := true) (fun k _ => by
        show rectifierModes.selector (rectifierModes.run 1 _) = true
        rw [flushed_run_one]
        exact decide_eq_true one_pos)
      (fun k hk => flushed_prefix_nogate k hk.le),
    (roundedFidelity flushQuarter (1 / 4) flushQuarter_contact).certified_of_noGate [(), (), ()] h1
      (flushed_prefix_nogate 3 le_rfl)⟩

end VerificationKernel.Mechanics.Recovered.SoundBand
end
