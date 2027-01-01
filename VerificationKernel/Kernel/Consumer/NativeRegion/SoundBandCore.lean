import VerificationKernel.Kernel.Consumer.NativeRegion.RoundingImageElemOps
import VerificationKernel.Kernel.Consumer.NativeRegion.CoherentSpatialSupport

/-! Sound-band defect fans, weighted chains, rectifier modes, and switch-remainder bounds. -/

section

/-! The sound band. -/
namespace VerificationKernel.Mechanics.Recovered.SoundBand

open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-- The contact bound along the realized ordered sum: the premise's bound at each actual
partial sum. -/
def contactBound (R h : ℝ → ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, x :: xs => h (a + x) + contactBound R h (R (a + x)) xs

theorem sum_contacts_le (R h : ℝ → ℝ) (hR : ∀ y, |R y - y| ≤ h y) (a : ℝ) (xs : List ℝ) :
    |sumContacts R a xs| ≤ contactBound R h a xs := by
  induction xs generalizing a with
  | nil => simp [sumContacts, contactBound]
  | cons x xs ih =>
      simp only [sumContacts, contactBound]
      exact (abs_add_le _ _).trans (add_le_add (hR _) (ih _))

/-- **A rounded ordered sum's defect** is at most the contact bounds at its actual partial
sums (`ordered_contact_identity`). -/
theorem rounded_sum_defect (R h : ℝ → ℝ) (hR : ∀ y, |R y - y| ≤ h y) (a : ℝ) (xs : List ℝ) :
    |roundedSum R a xs - (a + xs.sum)| ≤ contactBound R h a xs := by
  rw [ordered_contact_identity]
  have e : a + xs.sum + sumContacts R a xs - (a + xs.sum) = sumContacts R a xs := by ring
  rw [e]
  exact sum_contacts_le R h hR a xs

theorem map_contacts_le (R h : ℝ → ℝ) (hR : ∀ y, |R y - y| ≤ h y) (xs : List ℝ) :
    |(xs.map (fun x => R x - x)).sum| ≤ (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add (hR x) ih)

/-- **A stored-product sum's defect** (each product rounded, then each ordered addition): the
products' contacts plus the additions' (`stored_products_identity`). -/
theorem stored_sum_defect (R h : ℝ → ℝ) (hR : ∀ y, |R y - y| ≤ h y) (a : ℝ) (xs : List ℝ) :
    |roundedSum R a (xs.map R) - (a + xs.sum)| ≤
      (xs.map h).sum + contactBound R h a (xs.map R) := by
  rw [stored_products_identity]
  have e : a + xs.sum + ((xs.map (fun x => R x - x)).sum + sumContacts R a (xs.map R)) -
      (a + xs.sum) = (xs.map (fun x => R x - x)).sum + sumContacts R a (xs.map R) := by ring
  rw [e]
  exact (abs_add_le _ _).trans
    (add_le_add (map_contacts_le R h hR xs) (sum_contacts_le R h hR a _))

/-- **A store's weighted defect.** At most `δ i` of displacement at each element of the store,
weighted by nonnegative sensitivities, is at most `Σ ω i δ i`. -/
theorem weighted_store_defect {ι : Type*} (C : Finset ι) (ω δ x y : ι → ℝ)
    (hω : ∀ i ∈ C, 0 ≤ ω i) (hδ : ∀ i ∈ C, |x i - y i| ≤ δ i) :
    ∑ i ∈ C, ω i * |x i - y i| ≤ ∑ i ∈ C, ω i * δ i :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hδ i hi) (hω i hi)

/-- **A weighted store chain:** a realization whose displacement carries the tail's sensitivity weights, making the ideal tail `1`-Lipschitz on the domain with each event's defect given by its store's weighted rounding. -/
structure WeightedChain {S₁ S₂ E O₁ O₂ P : Type*} [PseudoMetricSpace P]
    (I : Transducer S₁ E O₁ P) (R : Transducer S₂ E O₂ P) where
  Inv : S₂ → Prop
  embed : S₂ → S₁
  Dom : S₁ → Prop
  disp : S₁ → S₁ → ℝ
  defect : E → ℝ
  inv_step : ∀ t e, Inv t → Inv (R.step t e)
  obs_embed : ∀ t, Inv t → R.obs t = I.obs (embed t)
  dom_ideal : ∀ t e, Inv t → Dom (I.step (embed t) e)
  dom_real : ∀ t e, Inv t → Dom (embed (R.step t e))
  defect_step : ∀ t e, Inv t → disp (I.step (embed t) e) (embed (R.step t e)) ≤ defect e
  lip : ∀ v x y, Dom x → Dom y → dist (I.obs (I.run x v)) (I.obs (I.run y v)) ≤ disp x y

namespace WeightedChain

variable {S₁ S₂ E O₁ O₂ P : Type*} [PseudoMetricSpace P]
  {I : Transducer S₁ E O₁ P} {R : Transducer S₂ E O₂ P}

/-- The chain as a bounded-defect simulation with unit sensitivity on every word. -/
def toDefectSimulation (C : WeightedChain I R) : DefectSimulation I R where
  Inv := C.Inv
  embed := C.embed
  Dom := C.Dom
  disp := C.disp
  defect := C.defect
  sens := fun _ => 1
  inv_step := C.inv_step
  obs_embed := C.obs_embed
  dom_ideal := C.dom_ideal
  dom_real := C.dom_real
  defect_step := C.defect_step
  sens_nonneg := fun _ => zero_le_one
  sens_lip := fun v x y hx hy => by rw [one_mul]; exact C.lip v x y hx hy

/-- The band of a weighted chain is the sum of its events' weighted defects. -/
theorem band_eq_sum (C : WeightedChain I R) (w : List E) :
    C.toDefectSimulation.band w = (w.map C.defect).sum := by
  induction w with
  | nil => rfl
  | cons e v ih =>
      rw [DefectSimulation.band_cons, ih, List.map_cons, List.sum_cons]
      show C.defect e * 1 + (v.map C.defect).sum = C.defect e + (v.map C.defect).sum
      ring

/-- **The accumulation theorem for a weighted chain**: the realized observation lies within
the sum of the weighted defects of the ideal's from the read-back start. -/
theorem chain_accumulation (C : WeightedChain I R) (w : List E) (t : S₂) (ht : C.Inv t) :
    dist (I.obs (I.run (C.embed t) w)) (R.obs (R.run t w)) ≤ (w.map C.defect).sum := by
  rw [← band_eq_sum]
  exact C.toDefectSimulation.accumulation w t ht

/-- **Decision theorem for a weighted chain (gap form):** whenever the ideal first maximum clears every rival's score difference by the chain's band, the realized first maximum matches the ideal's. -/
theorem chain_decision_of_gaps (C : WeightedChain I R) {ι : Type*} [LinearOrder ι]
    (Q : GapRead P ι) (w : List E) {t : S₂} (ht : C.Inv t) {a : ι}
    (hideal : firstMax (Q.score (I.obs (I.run (C.embed t) w))) Q.roster = some a)
    (clears : ClearsGap (Q.score (I.obs (I.run (C.embed t) w))) Q.roster a
      ((w.map C.defect).sum)) :
    firstMax (Q.score (R.obs (R.run t w))) Q.roster = some a := by
  rw [← band_eq_sum] at clears
  exact C.toDefectSimulation.decision_agreement_of_gaps Q w ht hideal clears

end WeightedChain

/-- **The realized pair reduction.** If every rival trails both members of the pair in the ideal
by more than its band on each difference, it trails both in the realization. -/
theorem realized_pair_reduction {J : Type*} (σ τ : J → ℝ) (a b : J) (W : J → ℝ)
    (band : ∀ k, |(σ a - σ k) - (τ a - τ k)| ≤ W k ∧ |(σ b - σ k) - (τ b - τ k)| ≤ W k)
    (clears : ∀ k, k ≠ a → k ≠ b → W k < σ a - σ k ∧ W k < σ b - σ k) :
    ∀ k, k ≠ a → k ≠ b → τ k < τ a ∧ τ k < τ b := by
  intro k hka hkb
  obtain ⟨h1, h2⟩ := band k
  obtain ⟨c1, c2⟩ := clears k hka hkb
  have u1 := (abs_le.mp h1).2
  have u2 := (abs_le.mp h2).2
  exact ⟨by linarith, by linarith⟩

/-- The realized decision is then the realized pair comparison, the earlier member owning the
tie (`first_max_pair_iff`). -/
theorem realized_pair_decision {J : Type*} [LinearOrder J] (σ τ : J → ℝ) (a b : J) (hab : a < b)
    (W : J → ℝ)
    (band : ∀ k, |(σ a - σ k) - (τ a - τ k)| ≤ W k ∧ |(σ b - σ k) - (τ b - τ k)| ≤ W k)
    (clears : ∀ k, k ≠ a → k ≠ b → W k < σ a - σ k ∧ W k < σ b - σ k) :
    (NormalizedSetDecision.FirstMax τ a ↔ τ b ≤ τ a) ∧
      (NormalizedSetDecision.FirstMax τ b ↔ τ a < τ b) :=
  NormalizedSetDecision.first_max_pair_iff τ a b hab (realized_pair_reduction σ τ a b W band clears)

/-! Stage transducers (`stageTransducer`, `stageTransducer_run`, `stageTransducer_run_range`) and the step identification `stage_step` live upstream in `FiniteTransport`. -/

/-! The switch term. -/

/-- **The deviation fan at a reference:** for any realized deviation stages `f` and additive reference stages `g`, the deviation run from zero equals minus the sum over stages of the reference-minus-realized injection carried forward by the reference suffix. -/
theorem reference_deviation_fan {α : Type*} [AddCommGroup α] (f : ℕ → α → α) (g : ℕ → α →+ α)
    (n : ℕ) :
    flow f n 0 0 = -∑ k ∈ Finset.range n,
      flow (fun k => g k) n (k + 1) (g k (flow f k 0 0) - f k (flow f k 0 0)) := by
  have h := flow_sub_telescope_additive f g n 0
  have z : flow (fun k => g k) n 0 (0 : α) = 0 := by
    have e := flow_map_sub g n 0 (0 : α) 0
    simp only [sub_self] at e
    exact e
  rw [z, zero_sub] at h
  rw [← h, neg_neg]

/-- **A rectifier passes at most its input deviation:** `x ↦ max x 0` is `1`-Lipschitz (via `abs_max_sub_max_le_abs`, matching `ComponentArithmetic.rectification_contact`). -/
theorem switch_contact (z i D : ℝ) (h : |z - i| ≤ D) : |max z 0 - max i 0| ≤ D :=
  (abs_max_sub_max_le_abs z i 0).trans h

/-- **The deviation through a rectifier is a secant between the two exact branches**: a slope
in `[0, 1]` times the input deviation. -/
theorem relu_secant (z i : ℝ) : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ max z 0 - max i 0 = s * (z - i) := by
  rcases le_total z 0 with hz | hz <;> rcases le_total i 0 with hi | hi
  · exact ⟨0, le_rfl, zero_le_one, by rw [max_eq_right hz, max_eq_right hi]; ring⟩
  · by_cases hzi : i - z = 0
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      have e1 : i = 0 := by linarith
      have e2 : z = 0 := by linarith
      rw [e1, e2]
      simp
    · have hpos : 0 < i - z := lt_of_le_of_ne (by linarith) (Ne.symm hzi)
      have hne : i - z ≠ 0 := hzi
      refine ⟨i / (i - z), div_nonneg hi hpos.le, (div_le_one hpos).2 (by linarith), ?_⟩
      rw [max_eq_right hz, max_eq_left hi, div_mul_eq_mul_div, eq_div_iff hne]
      ring
  · by_cases hzi : z - i = 0
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      have e1 : i = 0 := by linarith
      have e2 : z = 0 := by linarith
      rw [e1, e2]
      simp
    · have hpos : 0 < z - i := lt_of_le_of_ne (by linarith) (Ne.symm hzi)
      have hne : z - i ≠ 0 := hzi
      refine ⟨z / (z - i), div_nonneg hz hpos.le, (div_le_one hpos).2 (by linarith), ?_⟩
      rw [max_eq_left hz, max_eq_right hi, div_mul_eq_mul_div, eq_div_iff hne]
      ring
  · exact ⟨1, zero_le_one, le_rfl, by rw [max_eq_left hz, max_eq_left hi]; ring⟩

/-- **The rectifier as a two-mode system**: the selector reads `0 < z`; the active mode is the identity and the inactive mode is zero. -/
noncomputable def rectifierModes : ModeSystem ℝ Unit Bool where
  selector := fun z => decide (0 < z)
  step := fun m z _ => cond m z 0

/-- Its step is the rectifier. -/
theorem rectifierModes_next (z : ℝ) : rectifierModes.next z () = max z 0 := by
  show cond (decide (0 < z)) z 0 = max z 0
  by_cases h : 0 < z
  · rw [decide_eq_true h, max_eq_left h.le, cond_true]
  · rw [decide_eq_false h, max_eq_right (not_lt.1 h), cond_false]

/-- **A gate's one-sided charge about a reference:** the mode system's step difference between `z` and `i` minus the reference map is bounded by the mode jump `J` at `z` plus the ideal mode's remainder `r`, with the jump vanishing off a gate. -/
theorem gate_injection_le {α E M : Type*} [SeminormedAddCommGroup α] (A : ModeSystem α E M)
    (L : α →+ α) (i z : α) (e : E) {J r : ℝ}
    (hJ : ‖A.step (A.selector z) z e - A.step (A.selector i) z e‖ ≤ J)
    (hr : ‖A.step (A.selector i) z e - A.step (A.selector i) i e - L (z - i)‖ ≤ r) :
    ‖A.next z e - A.next i e - L (z - i)‖ ≤ J + r := by
  rw [A.next_sub, add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add hJ hr)

/-- **A selector's two-sided charge about a reference.** -/
theorem switch_injection_le {α E M : Type*} [SeminormedAddCommGroup α] [NormedSpace ℝ α]
    (A : ModeSystem α E M) (L : α →+ α) (i z : α) (e : E) {J r : ℝ}
    (hJ : ‖(A.step (A.selector z) z e - A.step (A.selector i) z e) +
        (A.step (A.selector z) i e - A.step (A.selector i) i e)‖ ≤ J)
    (hr : ‖(A.step (A.selector i) z e - A.step (A.selector i) i e - L (z - i)) +
        (A.step (A.selector z) z e - A.step (A.selector z) i e - L (z - i))‖ ≤ r) :
    ‖A.next z e - A.next i e - L (z - i)‖ ≤ (J + r) / 2 := by
  have h2 : (2 : ℝ) • (A.next z e - A.next i e - L (z - i)) =
      ((A.step (A.selector z) z e - A.step (A.selector i) z e) +
          (A.step (A.selector z) i e - A.step (A.selector i) i e)) +
        ((A.step (A.selector i) z e - A.step (A.selector i) i e - L (z - i)) +
          (A.step (A.selector z) z e - A.step (A.selector z) i e - L (z - i))) := by
    have h := A.two_nsmul_next_sub i z e
    rw [two_nsmul] at h
    rw [two_smul, sub_add_sub_comm, h]
    abel
  have hn : ‖(2 : ℝ) • (A.next z e - A.next i e - L (z - i))‖ =
      2 * ‖A.next z e - A.next i e - L (z - i)‖ := by
    rw [norm_smul, Real.norm_ofNat]
  have := (norm_add_le _ _).trans (add_le_add hJ hr)
  rw [← h2, hn] at this
  linarith

/-- **A rectifier's jump is at most the deviation:** its active and inactive maps (identity and zero) agree at the threshold `0`, so at any realized `z` and ideal `i` they differ by at most `|z - i|`. -/
theorem rectifier_jump_le (i z : ℝ) :
    |rectifierModes.step (rectifierModes.selector z) z () -
      rectifierModes.step (rectifierModes.selector i) z ()| ≤ |z - i| := by
  show |cond (decide (0 < z)) z 0 - cond (decide (0 < i)) z 0| ≤ |z - i|
  by_cases hz : 0 < z <;> by_cases hi : 0 < i
  · rw [decide_eq_true hz, decide_eq_true hi, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [decide_eq_true hz, decide_eq_false hi, cond_true, cond_false, sub_zero, abs_of_pos hz,
      abs_of_pos (by linarith [not_lt.1 hi])]
    linarith [not_lt.1 hi]
  · rw [decide_eq_false hz, decide_eq_true hi, cond_true, cond_false, zero_sub, abs_neg,
      abs_of_nonpos (not_lt.1 hz), abs_of_neg (by linarith [not_lt.1 hz])]
    linarith
  · rw [decide_eq_false hz, decide_eq_false hi, sub_self, abs_zero]
    exact abs_nonneg _

/-- **The switch remainder.** About the reference slope `1/2`, the injection a rectifier adds is at most half its input deviation, whatever the signs. -/
theorem switch_remainder (z i : ℝ) :
    |(max z 0 - max i 0) - (1 / 2) * (z - i)| ≤ (1 / 2) * |z - i| := by
  have hJr : ∃ J r : ℝ,
      ‖(rectifierModes.step (rectifierModes.selector z) z () -
          rectifierModes.step (rectifierModes.selector i) z ()) +
        (rectifierModes.step (rectifierModes.selector z) i () -
          rectifierModes.step (rectifierModes.selector i) i ())‖ ≤ J ∧
      ‖(rectifierModes.step (rectifierModes.selector i) z () -
          rectifierModes.step (rectifierModes.selector i) i () -
            AddMonoidHom.mulLeft (1 / 2 : ℝ) (z - i)) +
        (rectifierModes.step (rectifierModes.selector z) z () -
          rectifierModes.step (rectifierModes.selector z) i () -
            AddMonoidHom.mulLeft (1 / 2 : ℝ) (z - i))‖ ≤ r ∧
      J + r = |z - i| := by
    show ∃ J r : ℝ,
      ‖(cond (decide (0 < z)) z 0 - cond (decide (0 < i)) z 0) +
        (cond (decide (0 < z)) i 0 - cond (decide (0 < i)) i 0)‖ ≤ J ∧
      ‖(cond (decide (0 < i)) z 0 - cond (decide (0 < i)) i 0 - 1 / 2 * (z - i)) +
        (cond (decide (0 < z)) z 0 - cond (decide (0 < z)) i 0 - 1 / 2 * (z - i))‖ ≤ r ∧
      J + r = |z - i|
    by_cases hz : 0 < z <;> by_cases hi : 0 < i
    · -- one mode, the active one: no jump; its two remainders add up to the deviation
      refine ⟨0, |z - i|, ?_, ?_, zero_add _⟩
      · rw [decide_eq_true hz, decide_eq_true hi]; simp
      · rw [decide_eq_true hz, decide_eq_true hi, cond_true, cond_true, Real.norm_eq_abs]
        exact le_of_eq (congrArg _ (by ring))
    · -- a gate, the realized state active: the remainders cancel; the jumps add up to `z + i`
      refine ⟨|z - i|, 0, ?_, ?_, add_zero _⟩
      · rw [decide_eq_true hz, decide_eq_false hi, cond_true, cond_true, cond_false, cond_false,
          Real.norm_eq_abs, abs_le]
        have hd : |z - i| = z - i := abs_of_nonneg (by linarith [not_lt.1 hi])
        rw [hd]
        constructor <;> linarith [not_lt.1 hi]
      · rw [decide_eq_true hz, decide_eq_false hi, cond_true, cond_true, cond_false, cond_false,
          Real.norm_eq_abs]
        exact le_of_eq (by
          rw [show (0 : ℝ) - 0 - 1 / 2 * (z - i) + (z - i - 1 / 2 * (z - i)) = 0 by ring, abs_zero])
    · -- a gate, the ideal state active: the remainders cancel; the jumps add up to `-(z + i)`
      refine ⟨|z - i|, 0, ?_, ?_, add_zero _⟩
      · rw [decide_eq_false hz, decide_eq_true hi, cond_true, cond_true, cond_false, cond_false,
          Real.norm_eq_abs, abs_le]
        have hd : |z - i| = i - z := by
          rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [not_lt.1 hz])
        rw [hd]
        constructor <;> linarith [not_lt.1 hz]
      · rw [decide_eq_false hz, decide_eq_true hi, cond_true, cond_true, cond_false, cond_false,
          Real.norm_eq_abs]
        exact le_of_eq (by
          rw [show z - i - 1 / 2 * (z - i) + ((0 : ℝ) - 0 - 1 / 2 * (z - i)) = 0 by ring, abs_zero])
    · -- one mode, the inactive one: no jump; its two remainders add up to minus the deviation
      refine ⟨0, |z - i|, ?_, ?_, zero_add _⟩
      · rw [decide_eq_false hz, decide_eq_false hi]; simp
      · rw [decide_eq_false hz, decide_eq_false hi, cond_false, cond_false, Real.norm_eq_abs]
        exact le_of_eq (by
          rw [show (0 : ℝ) - 0 - 1 / 2 * (z - i) + ((0 : ℝ) - 0 - 1 / 2 * (z - i)) = -(z - i) by ring,
            abs_neg])
  obtain ⟨J, r, hJ, hr, hsum⟩ := hJr
  have h := switch_injection_le rectifierModes (AddMonoidHom.mulLeft (1 / 2 : ℝ)) i z () hJ hr
  rw [rectifierModes_next, rectifierModes_next, Real.norm_eq_abs, hsum] at h
  have e : (AddMonoidHom.mulLeft (1 / 2 : ℝ)) (z - i) = 1 / 2 * (z - i) := rfl
  rw [e] at h
  linarith

/-- A certified-active element: both pre-activations positive, the rectifier is the
identity on the deviation (zero injection at slope `1`). -/
theorem certified_active {z i : ℝ} (hz : 0 < z) (hi : 0 < i) : max z 0 - max i 0 = 1 * (z - i) := by
  rw [max_eq_left hz.le, max_eq_left hi.le, one_mul]

/-- A certified-inactive element: both pre-activations nonpositive, realized and ideal both
exactly `0` (zero injection at slope `0`). -/
theorem certified_inactive {z i : ℝ} (hz : z ≤ 0) (hi : i ≤ 0) : max z 0 - max i 0 = 0 * (z - i) := by
  rw [max_eq_right hz, max_eq_right hi, zero_mul, sub_self]

/-- **The branch endpoint.** A weighted fan of absolute rows `a + t b`, with the switch's secant `t` in `[0, 1]`, is at most the larger of its two branch fans. -/
theorem fan_branch_endpoint {ι : Type*} (C : Finset ι) (w a b : ι → ℝ) (hw : ∀ i ∈ C, 0 ≤ w i)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∑ i ∈ C, w i * |a i + t * b i| ≤
      max (∑ i ∈ C, w i * |a i|) (∑ i ∈ C, w i * |a i + b i|) := by
  have step : ∀ i ∈ C, w i * |a i + t * b i| ≤ (1 - t) * (w i * |a i|) + t * (w i * |a i + b i|) := by
    intro i hi
    have hb : |a i + t * b i| ≤ (1 - t) * |a i| + t * |a i + b i| := by
      have htri := abs_add_le ((1 - t) * a i) (t * (a i + b i))
      rw [show (1 - t) * a i + t * (a i + b i) = a i + t * b i by ring,
        abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t), abs_of_nonneg h0] at htri
      exact htri
    nlinarith [hw i hi]
  calc ∑ i ∈ C, w i * |a i + t * b i|
      ≤ ∑ i ∈ C, ((1 - t) * (w i * |a i|) + t * (w i * |a i + b i|)) := Finset.sum_le_sum step
    _ = (1 - t) * ∑ i ∈ C, w i * |a i| + t * ∑ i ∈ C, w i * |a i + b i| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ max (∑ i ∈ C, w i * |a i|) (∑ i ∈ C, w i * |a i + b i|) := by
        nlinarith [le_max_left (∑ i ∈ C, w i * |a i|) (∑ i ∈ C, w i * |a i + b i|),
          le_max_right (∑ i ∈ C, w i * |a i|) (∑ i ∈ C, w i * |a i + b i|)]

/-- **The additive reference form dominates the branch maximum.** The two branch fans are each at most the fan at the reference slope `1/2` plus half the fan of `b`. -/
theorem fan_branch_le_reference {ι : Type*} (C : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ C, 0 ≤ w i) :
    max (∑ i ∈ C, w i * |a i|) (∑ i ∈ C, w i * |a i + b i|) ≤
      ∑ i ∈ C, w i * |a i + (1 / 2) * b i| + (1 / 2) * ∑ i ∈ C, w i * |b i| := by
  have hr : (1 / 2) * ∑ i ∈ C, w i * |b i| = ∑ i ∈ C, w i * |(1 / 2) * b i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
  rw [hr, ← Finset.sum_add_distrib]
  refine max_le (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_le_sum fun i hi => ?_)
  · rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    have h := abs_add_le (a i + (1 / 2) * b i) (-((1 / 2) * b i))
    simpa only [add_neg_cancel_right, abs_neg] using h
  · rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    have h := abs_add_le (a i + (1 / 2) * b i) ((1 / 2) * b i)
    rwa [show a i + (1 / 2) * b i + (1 / 2) * b i = a i + b i by ring] at h

/-- **Every secant's fan is within the additive reference form**: the two theorems above
composed, the switch's contribution bounded at any realized secant. -/
theorem fan_secant_le_reference {ι : Type*} (C : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ C, 0 ≤ w i) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∑ i ∈ C, w i * |a i + t * b i| ≤
      ∑ i ∈ C, w i * |a i + (1 / 2) * b i| + (1 / 2) * ∑ i ∈ C, w i * |b i| :=
  (fan_branch_endpoint C w a b hw h0 h1).trans (fan_branch_le_reference C w a b hw)

/-- **Point-band decision with one weighted chain per rival:** each rival's chain observes the difference row `S a - S b`, and when the ideal first maximum clears every rival's band, the realized first maximum agrees with the ideal (`firstMax_stable_of_rival_gaps`). -/
theorem rival_chain_decision {S₁ S₂ E O₁ O₂ : Type*} {ι : Type*} [LinearOrder ι]
    {I : ι → Transducer S₁ E O₁ ℝ} {R : ι → Transducer S₂ E O₂ ℝ}
    (C : ∀ b, WeightedChain (I b) (R b)) (w : List E) (t : S₂) (ht : ∀ b, (C b).Inv t)
    {σ τ : ι → ℝ} {L : Finset ι} {a : ι}
    (hI : ∀ b ∈ L, b ≠ a → (I b).obs ((I b).run ((C b).embed t) w) = σ a - σ b)
    (hR : ∀ b ∈ L, b ≠ a → (R b).obs ((R b).run t w) = τ a - τ b)
    (hσ : firstMax σ L = some a)
    (clears : ClearsRivalGaps σ L a (fun b => (w.map (C b).defect).sum)) :
    firstMax τ L = some a := by
  refine firstMax_stable_of_rival_gaps hσ (fun b hb hba => ?_) clears
  have h := (C b).chain_accumulation w t (ht b)
  rw [hI b hb hba, hR b hb hba, Real.dist_eq] at h
  exact h

end VerificationKernel.Mechanics.Recovered.SoundBand
end
