import VerificationKernel.Kernel.Decisions.CoupledSupport.CoarseningAndAffineCoupling
import VerificationKernel.Kernel.Composition.SelectedTransition
import VerificationKernel.Kernel.Decisions.NativeMargins

/-! Complete consumer supports across branches and positive-gate clipping of coupling gains. -/

section

/-! Complete consumer supports retain the same source through every branch.
The outer maximum discounts local slack by the branch's actual headroom. -/
namespace VerificationKernel.Mechanics.Recovered.ConsumerSupport
open Finset Deciding DecidingComposition DecidingComposition.SourceCeiling
open CoarseningSlack ConditionedSupport
noncomputable section
variable {B X K G H : Type*}

def envelope [Fintype B] (b0 : B) (reads : B → X → ℝ) (x : X) : ℝ :=
  finiteMaximum b0 (fun b => reads b x)

theorem envelope_le [Fintype B] (b0 : B) (reads : B → X → ℝ) (E : B → ℝ)
    (x : X) (hb : ∀ b, reads b x ≤ E b) :
    envelope b0 reads x ≤ finiteMaximum b0 E :=
  (finiteMaximum_le_iff b0 _ _).mpr
    (fun b => (hb b).trans (le_finiteMaximum b0 E b))

theorem envelope_sourceMaximum [Fintype B] [Fintype X]
    (b0 : B) (x0 : X) (reads : B → X → ℝ) :
    finiteMaximum x0 (envelope b0 reads) =
      finiteMaximum b0 (fun b => finiteMaximum x0 (reads b)) := by
  apply le_antisymm
  · apply (finiteMaximum_le_iff x0 _ _).mpr
    intro x
    exact envelope_le b0 reads _ x (fun b => le_finiteMaximum x0 (reads b) x)
  · apply (finiteMaximum_le_iff b0 _ _).mpr
    intro b
    apply (finiteMaximum_le_iff x0 _ _).mpr
    intro x
    exact (le_finiteMaximum b0 (fun b => reads b x) b).trans
      (le_finiteMaximum x0 (envelope b0 reads) x)

/-- Algebraic account; nonnegative local losses require the separate a<=E premise. -/
theorem envelope_slack [Fintype B] (b0 : B) (a E : B → ℝ) :
    finiteMaximum b0 E - finiteMaximum b0 a =
      finiteMaximum b0 (fun b => (E b - a b) - (finiteMaximum b0 a - a b)) := by
  rw [← finiteMaximum_sub_const b0 E (finiteMaximum b0 a)]
  congr 1
  funext b
  ring

theorem envelope_sharp_iff [Fintype B] (b0 : B) (a E : B → ℝ)
    (ha : ∀ b, a b ≤ E b) :
    finiteMaximum b0 E = finiteMaximum b0 a ↔
      ∀ b, E b - a b ≤ finiteMaximum b0 a - a b := by
  constructor
  · intro he b
    have h := le_finiteMaximum b0 E b
    rw [he] at h
    linarith
  · intro h
    apply le_antisymm
    · exact (finiteMaximum_le_iff b0 E _).mpr (fun b => by linarith [h b])
    · exact (finiteMaximum_le_iff b0 a _).mpr
        (fun b => (ha b).trans (le_finiteMaximum b0 E b))

section Grouped
variable [Fintype B] [Fintype X] [Fintype K] [Fintype G] [DecidableEq G]

def consumerBudget (b0 : B) (x0 : X) (π : K → G) (fields : B → K → X → ℝ) : ℝ :=
  finiteMaximum b0 (fun b => groupingBudget π (fields b) x0)

theorem consumer_support_le_budget (b0 : B) (x0 : X) (π : K → G)
    (fields : B → K → X → ℝ) :
    finiteMaximum x0 (envelope b0 (fun b x => ∑ k, fields b k x)) ≤
      consumerBudget b0 x0 π fields := by
  rw [envelope_sourceMaximum]
  exact (finiteMaximum_le_iff b0 _ _).mpr (fun b =>
    (joint_max_le_groupingBudget π (fields b) x0).trans
      (le_finiteMaximum b0 (fun b => groupingBudget π (fields b) x0) b))

theorem consumer_budget_coarsening [Fintype H] [DecidableEq H]
    (b0 : B) (x0 : X) (π : K → G) (ρ : G → H) (fields : B → K → X → ℝ) :
    consumerBudget b0 x0 (ρ ∘ π) fields ≤ consumerBudget b0 x0 π fields :=
  (finiteMaximum_le_iff b0 _ _).mpr (fun b =>
    (groupingBudget_coarsening π ρ (fields b) x0).trans
      (le_finiteMaximum b0 (fun b => groupingBudget π (fields b) x0) b))

omit [Fintype G] [DecidableEq G] in
theorem consumer_budget_one (b0 : B) (x0 : X) (fields : B → K → X → ℝ) :
    consumerBudget b0 x0 (fun _ : K => ()) fields =
      finiteMaximum x0 (envelope b0 (fun b x => ∑ k, fields b k x)) := by
  simp only [consumerBudget, groupingBudget_one, envelope_sourceMaximum]

theorem consumer_slack (b0 : B) (x0 : X) (π : K → G) (fields : B → K → X → ℝ) :
    consumerBudget b0 x0 π fields -
        finiteMaximum x0 (envelope b0 (fun b x => ∑ k, fields b k x)) =
      finiteMaximum b0 (fun b =>
        (groupingBudget π (fields b) x0 - finiteMaximum x0 (fun x => ∑ k, fields b k x)) -
        (finiteMaximum x0 (envelope b0 (fun b x => ∑ k, fields b k x)) -
          finiteMaximum x0 (fun x => ∑ k, fields b k x))) := by
  simpa only [consumerBudget, envelope_sourceMaximum] using
    envelope_slack b0 (fun b => finiteMaximum x0 (fun x => ∑ k, fields b k x))
      (fun b => groupingBudget π (fields b) x0)

theorem consumer_sharp_iff (b0 : B) (x0 : X) (π : K → G) (fields : B → K → X → ℝ) :
    consumerBudget b0 x0 π fields =
        finiteMaximum x0 (envelope b0 (fun b x => ∑ k, fields b k x)) ↔
      ∀ b, groupingBudget π (fields b) x0 - finiteMaximum x0 (fun x => ∑ k, fields b k x) ≤
        finiteMaximum x0 (envelope b0 (fun b x => ∑ k, fields b k x)) -
          finiteMaximum x0 (fun x => ∑ k, fields b k x) := by
  simpa only [consumerBudget, envelope_sourceMaximum] using
    envelope_sharp_iff b0 (fun b => finiteMaximum x0 (fun x => ∑ k, fields b k x))
      (fun b => groupingBudget π (fields b) x0)
      (fun b => joint_max_le_groupingBudget π (fields b) x0)

theorem consumer_coarsening_gain [Fintype H] [DecidableEq H]
    (b0 : B) (x0 : X) (π : K → G) (ρ : G → H) (fields : B → K → X → ℝ) :
    consumerBudget b0 x0 π fields - consumerBudget b0 x0 (ρ ∘ π) fields =
      finiteMaximum b0 (fun b =>
        (∑ h, blockSlack (blockPreimage ρ {h}) (groupedField π (fields b)) x0) -
        (consumerBudget b0 x0 (ρ ∘ π) fields - groupingBudget (ρ ∘ π) (fields b) x0)) := by
  simpa only [consumerBudget, exact_coarsening_gain] using
    envelope_slack b0 (fun b => groupingBudget (ρ ∘ π) (fields b) x0)
      (fun b => groupingBudget π (fields b) x0)

end Grouped

theorem conditioned_exact_residual [Fintype B] [Fintype X] [Fintype K]
    (D : B → Set X) (d : ∀ b, D b) (fields : K → X → ℝ) (x0 : X) (b0 : B)
    (cover : ∀ x, ∃ b, x ∈ D b) :
    conditionedBudget D d fields b0 - finiteMaximum x0 (fun x => ∑ k, fields k x) =
      finiteMaximum b0 (fun b => withinRegionSlack (D b) (d b) fields -
        (finiteMaximum x0 (fun x => ∑ k, fields k x) -
          regionMaximum (D b) (d b) (fun x => ∑ k, fields k x))) := by
  simpa only [conditionedBudget, regionProfile, withinRegionSlack_expansion,
    complete_cover_maximum D d x0 b0 (fun x => ∑ k, fields k x) cover] using
    envelope_slack b0 (fun b => regionMaximum (D b) (d b) (fun x => ∑ k, fields k x))
      (fun b => ∑ k, regionMaximum (D b) (d b) (fields k))

/-- Native contacts and complete branch supports are uniform on the original
guard. The original carrier need not be finite. Every rival is retained. -/
theorem native_all_rivals [Fintype B] [Fintype K] {R J : Type*}
    (b0 : B) (fields : R → B → K → X → ℝ) (E : R → B → ℝ)
    (D : Set X) (x : X) (hx : x ∈ D) (winner : R) (score : R → ℝ)
    (s : Finset J) (row : R → J → ℝ) (error lo hi : J → ℝ)
    (contact : ∀ r, r ≠ winner → score r - score winner =
      envelope b0 (fun b y => ∑ k, fields r b k y) x + ∑ j ∈ s, row r j * error j)
    (hE : ∀ y ∈ D, ∀ r, r ≠ winner → ∀ b, ∑ k, fields r b k y ≤ E r b)
    (hlo : ∀ r, r ≠ winner → ∀ j ∈ s, row r j < 0 → lo j ≤ error j)
    (hhi : ∀ r, r ≠ winner → ∀ j ∈ s, 0 < row r j → error j ≤ hi j)
    (strict : ∀ r, r ≠ winner →
      finiteMaximum b0 (E r) - boxSupport s (fun j => -row r j) lo hi < 0) :
    ∀ r, r ≠ winner → score r < score winner := by
  intro r hr
  have hc := envelope_le b0 (fun b y => ∑ k, fields r b k y) (E r) x (hE x hx r hr)
  have hn : boxSupport s (fun j => -row r j) lo hi ≤ ∑ j ∈ s, (-row r j) * error j :=
    boxSupport_le (fun j hj hp => hlo r hr j hj (by linarith)) (fun j hj hp => hhi r hr j hj (by linarith))
  simp only [neg_mul, sum_neg_distrib] at hn
  linarith [contact r hr, strict r hr]

end
end VerificationKernel.Mechanics.Recovered.ConsumerSupport

end

section

/-! The positive gate clips the useful coupling gain at the complete consumer.
This consumes a supplied joint source law; it does not acquire source supports. -/
namespace VerificationKernel.Mechanics.Recovered.ConsumerGate
open DecidingComposition.SourceCeiling
noncomputable section

theorem positive_gate_eq_max (B V c : ℝ) (hc : 0 ≤ c) :
    B + c * max 0 V = max B (B + c * V) := by
  rcases le_total V 0 with hv | hv
  · have hcv : B + c * V ≤ B := by nlinarith
    simp [max_eq_left hv, max_eq_left hcv]
  · have hcv : B ≤ B + c * V := by nlinarith
    rw [max_eq_right hv, max_eq_right hcv]

theorem positive_gate_lt_iff (B V c t : ℝ) (hc : 0 ≤ c) :
    B + c * max 0 V < t ↔ B < t ∧ B + c * V < t := by
  rw [positive_gate_eq_max B V c hc, max_lt_iff]

theorem positive_gate_le_iff (B V c t : ℝ) (hc : 0 ≤ c) :
    B + c * max 0 V ≤ t ↔ B ≤ t ∧ B + c * V ≤ t := by
  rw [positive_gate_eq_max B V c hc, max_le_iff]

/-- Supporting lattice algebra for the owned finite extrema. -/
theorem maximum_pair {X : Type*} [Fintype X] (x0 : X) (p q : X → ℝ) :
    finiteMaximum x0 (fun x => max (p x) (q x)) =
      max (finiteMaximum x0 p) (finiteMaximum x0 q) := by
  apply le_antisymm
  · apply (finiteMaximum_le_iff x0 _ _).mpr
    intro x
    exact max_le_max (le_finiteMaximum x0 p x) (le_finiteMaximum x0 q x)
  · apply max_le
    · exact (finiteMaximum_le_iff x0 p _).mpr (fun x =>
        (le_max_left (p x) (q x)).trans
          (le_finiteMaximum x0 (fun x => max (p x) (q x)) x))
    · exact (finiteMaximum_le_iff x0 q _).mpr (fun x =>
        (le_max_right (p x) (q x)).trans
          (le_finiteMaximum x0 (fun x => max (p x) (q x)) x))

theorem positive_gate_support {X : Type*} [Fintype X]
    (x0 : X) (B V : X → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    finiteMaximum x0 (fun x => B x + c * max 0 (V x)) =
      max (finiteMaximum x0 B) (finiteMaximum x0 (fun x => B x + c * V x)) := by
  simp_rw [positive_gate_eq_max _ _ c hc]
  exact maximum_pair x0 B (fun x => B x + c * V x)

theorem joint_gate_gap_nonneg {X : Type*} [Fintype X]
    (x0 : X) (B V : X → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ finiteMaximum x0 B + c * finiteMaximum x0 V -
      finiteMaximum x0 (fun x => B x + c * V x) := by
  apply sub_nonneg.mpr
  apply (finiteMaximum_le_iff x0 _ _).mpr
  intro x
  exact add_le_add (le_finiteMaximum x0 B x)
    (mul_le_mul_of_nonneg_left (le_finiteMaximum x0 V x) hc)

theorem clipped_loss (u d : ℝ) (hd : 0 ≤ d) :
    max 0 u - max 0 (u - d) = min d (max 0 u) := by
  rcases le_total u 0 with hu | hu
  · simp [max_eq_left hu, max_eq_left (by linarith : u - d ≤ 0), min_eq_right hd]
  · rcases le_total u d with hud | hdu
    · simp [max_eq_right hu, max_eq_left (by linarith : u - d ≤ 0), min_eq_right hud]
    · rw [max_eq_right hu, max_eq_right (by linarith : 0 ≤ u - d), min_eq_left hdu]; ring

theorem scalar_gate_slack (A H D c : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ A + c * H - D) :
    (A + c * max 0 H) - max A D = min (A + c * H - D) (max 0 (c * H)) := by
  have hs : max A D = A + max 0 (c * H - (A + c * H - D)) := by
    rw [show c * H - (A + c * H - D) = D - A by ring]
    rcases le_total D A with h | h
    · simp [max_eq_left h, max_eq_left (by linarith : D - A ≤ 0)]
    · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ D - A)]; ring
  rw [mul_max_of_nonneg 0 H hc, mul_zero, hs]
  linarith [clipped_loss (c * H) (A + c * H - D) hd]

theorem gate_support_slack {X : Type*} [Fintype X]
    (x0 : X) (B V : X → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    (finiteMaximum x0 B + c * max 0 (finiteMaximum x0 V)) -
        finiteMaximum x0 (fun x => B x + c * max 0 (V x)) =
      min (finiteMaximum x0 B + c * finiteMaximum x0 V -
        finiteMaximum x0 (fun x => B x + c * V x)) (max 0 (c * finiteMaximum x0 V)) := by
  rw [positive_gate_support x0 B V c hc]
  exact scalar_gate_slack _ _ _ c hc (joint_gate_gap_nonneg x0 B V c hc)

theorem gate_support_sharp_iff {X : Type*} [Fintype X]
    (x0 : X) (B V : X → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    finiteMaximum x0 B + c * max 0 (finiteMaximum x0 V) =
        finiteMaximum x0 (fun x => B x + c * max 0 (V x)) ↔
      finiteMaximum x0 B + c * finiteMaximum x0 V -
        finiteMaximum x0 (fun x => B x + c * V x) = 0 ∨ c * finiteMaximum x0 V ≤ 0 := by
  have hs := gate_support_slack x0 B V c hc
  have hd := joint_gate_gap_nonneg x0 B V c hc
  set d := finiteMaximum x0 B + c * finiteMaximum x0 V -
    finiteMaximum x0 (fun x => B x + c * V x)
  set u := c * finiteMaximum x0 V
  constructor
  · intro he
    rw [he, sub_self] at hs
    rcases le_total d (max 0 u) with h | h
    · exact Or.inl (by rw [min_eq_left h] at hs; exact hs.symm)
    · rw [min_eq_right h] at hs; exact Or.inr (by linarith [le_max_right 0 u])
  · rintro (hz | hu)
    · rw [hz, min_eq_left (le_max_left 0 u)] at hs; linarith
    · rw [max_eq_left hu, min_eq_right hd] at hs; linarith

end
end VerificationKernel.Mechanics.Recovered.ConsumerGate

end
