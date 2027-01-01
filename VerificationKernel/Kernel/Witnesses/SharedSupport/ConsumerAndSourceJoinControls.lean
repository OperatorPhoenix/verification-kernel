import VerificationKernel.Kernel.Witnesses.SharedSupport.GapAndSlackControls
import VerificationKernel.Kernel.Consumer.SignedRead
import VerificationKernel.Kernel.Decisions.AffineProfiles

/-!
# Shared Support — ConsumerAndSourceJoinControls

Exact controls for consumer support envelopes, gated branches,
source-join recombination, and parity obstructions.
-/

section

/-! Exact constructed controls, including a uniform real-source decision.
None is a learned-model query or a claim of new source admission. -/
namespace VerificationKernel.Mechanics.Calibration.ConsumerSupportControls
open Finset VerificationKernel.Mechanics.Recovered
open Deciding DecidingComposition DecidingComposition.SourceCeiling
open ConsumerSupport ConsumerGate HierarchySlackControls NativeSelection
noncomputable section

theorem maximum_bool (p : Bool → ℝ) : finiteMaximum false p = max (p false) (p true) :=
  le_antisymm ((finiteMaximum_le_iff false p _).mpr fun b => by cases b; exact le_max_left _ _; exact le_max_right _ _)
    (max_le (le_finiteMaximum false p false) (le_finiteMaximum false p true))

def switchFields (b k x : Bool) : ℝ :=
  if b then (if k then 0 else 9)
  else if k then (if x then 2 else 0) else (if x then 6 else 8)

theorem switch_field_max (b k : Bool) :
    finiteMaximum false (switchFields b k) =
      if b then (if k then 0 else 9) else (if k then 2 else 8) := by
  rw [maximum_bool]; cases b <;> cases k <;> norm_num [switchFields]

theorem switch_separate (b : Bool) :
    groupingBudget id (switchFields b) false = if b then 9 else 10 := by
  have hg (g : Bool) : groupedField id (switchFields b) g = switchFields b g := by
    funext x; cases g <;> simp [groupedField, blockPreimage, sum_filter]
  simp only [groupingBudget, hg, switch_field_max, Fintype.sum_bool]
  cases b <;> norm_num

theorem switch_joint (b : Bool) :
    groupingBudget (fun _ : Bool => ()) (switchFields b) false = if b then 9 else 8 := by
  rw [groupingBudget_one, maximum_bool]; cases b <;> norm_num [switchFields, Fintype.sum_bool]

theorem switch_outer_bounds :
    consumerBudget false false id switchFields = 10 ∧
      consumerBudget false false (fun _ : Bool => ()) switchFields = 9 := by
  simp only [consumerBudget, switch_separate, switch_joint, maximum_bool]; norm_num

theorem controlling_branch_changes :
    groupingBudget id (switchFields true) false < groupingBudget id (switchFields false) false ∧
      groupingBudget (fun _ : Bool => ()) (switchFields false) false <
        groupingBudget (fun _ : Bool => ()) (switchFields true) false := by
  norm_num [switch_separate, switch_joint]

theorem consumer_gain_is_not_largest_branch_gain :
    consumerBudget false false id switchFields -
        consumerBudget false false (fun _ : Bool => ()) switchFields = 1 ∧
      finiteMaximum false (fun b => groupingBudget id (switchFields b) false -
        groupingBudget (fun _ : Bool => ()) (switchFields b) false) = 2 :=
  ⟨by rw [switch_outer_bounds.1, switch_outer_bounds.2]; norm_num,
   by norm_num [switch_separate, switch_joint, maximum_bool]⟩

theorem exact_coarsening_account_receipt :
    finiteMaximum false (fun b =>
      (∑ h : Unit, CoarseningSlack.blockSlack
        (blockPreimage (fun _ : Bool => ()) {h}) (groupedField id (switchFields b)) false) -
      (consumerBudget false false (fun _ : Bool => ()) switchFields -
        groupingBudget (fun _ : Bool => ()) (switchFields b) false)) = 1 := by
  have h := consumer_coarsening_gain false false id (fun _ : Bool => ()) switchFields
  change consumerBudget false false id switchFields -
    consumerBudget false false (fun _ : Bool => ()) switchFields = _ at h
  rw [← h]; exact consumer_gain_is_not_largest_branch_gain.1

theorem loose_branch_can_be_harmless :
    finiteMaximum false (fun b : Bool => if b then (11 : ℝ) else 10) =
        finiteMaximum false (fun b : Bool => if b then (11 : ℝ) else 8) ∧
      ((10 : ℝ) - 8 = 2) :=
  ⟨(envelope_sharp_iff false _ _ (fun b => by cases b <;> norm_num)).mpr
      (fun b => by rw [maximum_bool]; cases b <;> norm_num),
   by norm_num⟩

def inactiveB (x : Bool) : ℝ := if x then -1 else 0
def inactiveV (x : Bool) : ℝ := if x then -1 else -2

theorem inactive_supports : finiteMaximum false inactiveB = 0 ∧
    finiteMaximum false inactiveV = -1 ∧
    finiteMaximum false (fun x => inactiveB x + inactiveV x) = -2 := by
  norm_num [maximum_bool, inactiveB, inactiveV]

theorem inactive_gate_clips_positive_loss :
    finiteMaximum false inactiveB + finiteMaximum false inactiveV -
        finiteMaximum false (fun x => inactiveB x + inactiveV x) = 1 ∧
      finiteMaximum false inactiveB + max 0 (finiteMaximum false inactiveV) =
        finiteMaximum false (fun x => inactiveB x + max 0 (inactiveV x)) ∧
      ¬∃ x, inactiveB x = finiteMaximum false inactiveB ∧
        inactiveV x = finiteMaximum false inactiveV :=
  ⟨by rw [inactive_supports.1, inactive_supports.2.1, inactive_supports.2.2]; norm_num,
   by simpa only [one_mul] using
     (gate_support_sharp_iff false inactiveB inactiveV 1 (by norm_num)).mpr
       (Or.inr (by rw [inactive_supports.2.1]; norm_num)),
   fun ⟨x, hx⟩ => by cases x <;> norm_num [inactiveB, inactiveV, inactive_supports.1, inactive_supports.2.1] at hx⟩

theorem negative_gate_max_min_exchange_refused :
    finiteMaximum false (fun x : Bool =>
      (if x then (1 : ℝ) else 0) - max 0 (if x then (1 : ℝ) else -1)) = 0 ∧
      min (finiteMaximum false (fun x : Bool => if x then (1 : ℝ) else 0))
        (finiteMaximum false (fun x : Bool =>
          (if x then (1 : ℝ) else 0) - (if x then (1 : ℝ) else -1))) = 1 := by
  norm_num [maximum_bool]

def baseRead (x : ℝ) : ℝ := x - 2
def gateRead (x : ℝ) : ℝ := 1 - 2 * x
def branchRead (b : Bool) (x : ℝ) : ℝ := if b then baseRead x + gateRead x else baseRead x
def nativeScore (x error : ℝ) (r : Bool) : ℝ :=
  if r then 0 else baseRead x + max 0 (gateRead x) + error

theorem continuous_envelope_identity (x : ℝ) :
    envelope false branchRead x = baseRead x + max 0 (gateRead x) := by
  rw [envelope, maximum_bool]
  simpa only [branchRead, Bool.false_eq_true, if_false, if_true, one_mul] using
    (positive_gate_eq_max (baseRead x) (gateRead x) 1 (by norm_num)).symm

theorem continuous_branch_bounds (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ b, branchRead b x ≤ -1 := fun b => by
  cases b <;> dsimp [branchRead, baseRead, gateRead] <;> linarith [hx.1, hx.2]

/-- These are exact supports on the complete real interval, with attaining witnesses. -/
theorem independent_support_fails_strict_test :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, baseRead x ≤ -1) ∧ baseRead 1 = -1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, gateRead x ≤ 1) ∧ gateRead 0 = 1 ∧
      ¬((-1 : ℝ) + max 0 1 < 0) :=
  ⟨fun _ hx => by dsimp [baseRead]; linarith [hx.2], by norm_num [baseRead],
   fun _ hx => by dsimp [gateRead]; linarith [hx.1], by norm_num [gateRead], by norm_num⟩

theorem gate_switches_inside_family :
    0 < gateRead 0 ∧ gateRead 1 < 0 ∧ gateRead (1 / 2) = 0 := by norm_num [gateRead]

theorem uniform_native_certificate (x error : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (herror : error ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    ∀ r, r ≠ true → nativeScore x error r < nativeScore x error true := by
  apply ConsumerSupport.native_all_rivals false
    (fun (_ : Bool) b (_ : Unit) y => branchRead b y) (fun _ _ => -1)
    (Set.Icc (0 : ℝ) 1) x hx true (nativeScore x error)
    (univ : Finset Unit) (fun _ _ => 1) (fun _ => error)
    (fun _ => -(1 / 4 : ℝ)) (fun _ => (1 / 4 : ℝ))
  · intro r hr; cases r
    · simp only [Fintype.sum_unique, one_mul]; rw [continuous_envelope_identity]; simp [nativeScore]
    · exact (hr rfl).elim
  · intro y hy _ _ b; simpa only [Fintype.sum_unique] using continuous_branch_bounds y hy b
  · intro _ _ _ _ hneg; norm_num at hneg
  · intro _ _ _ _ _; exact herror.2
  · intro _ _; norm_num [finiteMaximum_const, boxSupport]

theorem uniform_native_actual_selection (x error : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (herror : error ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    firstMax (nativeScore x error) univ = some true :=
  firstMax_eq_of_strict (nativeScore x error) univ true (mem_univ true)
    (fun r _ hr => uniform_native_certificate x error hx herror r hr)

end
end VerificationKernel.Mechanics.Calibration.ConsumerSupportControls

end

section

/-! Source-incidence controls: selected conditioning, consumer changes,
separator restoration and genuinely higher-order compatibility. -/
namespace VerificationKernel.Mechanics.Calibration.SourceJoinControls
open Finset VerificationKernel.Mechanics.Recovered
open DecidingComposition.SourceCeiling ConditionedSupport SourceJoin SeparatorHierarchy CouplingHierarchy
noncomputable section

theorem region_max_from_witness {X : Type*} [Fintype X] (D : Set X) (base witness : D)
    (f : X → ℝ) (m : ℝ) (upper : ∀ x ∈ D, f x ≤ m) (attained : f witness = m) :
    regionMaximum D base f = m := by
  classical
  exact HierarchySlackControls.maximum_from_witness base witness (fun x : D => f x) m
    (fun x => upper x x.property) attained

abbrev Pair := Bool × Bool
def selected (x : Pair) : Bool := decide (x.1 = x.2)
def diagonal : Set Pair := {x | selected x = true}
noncomputable instance diagonalFintype : Fintype diagonal := by classical exact Fintype.ofFinite _
def diagonalBase : diagonal := ⟨(false, false), rfl⟩
def diagonalTop : diagonal := ⟨(true, true), rfl⟩

theorem diagonal_iff (x : Pair) : x ∈ diagonal ↔ x.1 = x.2 := by simp [diagonal, selected]

theorem product_join : Recombinable (Set.univ : Set Pair) Prod.fst Prod.snd :=
  fun x _ y _ => ⟨(x.1, y.2), Set.mem_univ _, rfl, rfl⟩

theorem selected_branch_not_join : ¬Recombinable diagonal Prod.fst Prod.snd := fun h => by
  obtain ⟨z, hz, hl, hr⟩ := h (true, true) rfl (false, false) rfl
  have he := (diagonal_iff z).mp hz; rw [hl, hr] at he; contradiction

def rise (b : Bool) : ℝ := if b then 1 else 0
def fall (b : Bool) : ℝ := if b then 0 else 1

theorem rise_le_one (b : Bool) : rise b ≤ 1 := by cases b <;> norm_num [rise]
theorem fall_le_one (b : Bool) : fall b ≤ 1 := by cases b <;> norm_num [fall]

theorem left_max : regionMaximum diagonal diagonalBase (fun x => rise x.1) = 1 :=
  region_max_from_witness diagonal diagonalBase diagonalTop _ 1 (fun x _ => rise_le_one x.1) rfl

theorem right_max : regionMaximum diagonal diagonalBase (fun x => fall x.2) = 1 :=
  region_max_from_witness diagonal diagonalBase diagonalBase _ 1 (fun x _ => fall_le_one x.2) rfl

theorem opposed_total (x : Pair) (hx : x ∈ diagonal) : rise x.1 + fall x.2 = 1 := by
  rw [← (diagonal_iff x).mp hx]; cases x.1 <;> norm_num [rise, fall]

theorem selected_joint_max : regionMaximum diagonal diagonalBase (fun x => rise x.1 + fall x.2) = 1 :=
  region_max_from_witness diagonal diagonalBase diagonalBase _ 1
    (fun x hx => le_of_eq (opposed_total x hx)) (by norm_num [diagonalBase, rise, fall])

theorem selected_support_loss :
    regionMaximum diagonal diagonalBase (fun x => rise x.1) +
      regionMaximum diagonal diagonalBase (fun x => fall x.2) -
      regionMaximum diagonal diagonalBase (fun x => rise x.1 + fall x.2) = 1 := by
  rw [left_max, right_max, selected_joint_max]; norm_num

theorem aligned_exact_without_join :
    regionMaximum diagonal diagonalBase (fun x => rise x.1 + rise x.2) =
      regionMaximum diagonal diagonalBase (fun x => rise x.1) +
      regionMaximum diagonal diagonalBase (fun x => rise x.2) := by
  have hr : regionMaximum diagonal diagonalBase (fun x => rise x.2) = 1 :=
    region_max_from_witness diagonal diagonalBase diagonalTop _ 1 (fun x _ => rise_le_one x.2) rfl
  have ht : regionMaximum diagonal diagonalBase (fun x => rise x.1 + rise x.2) = 2 :=
    region_max_from_witness diagonal diagonalBase diagonalTop _ 2
      (fun x _ => by linarith [rise_le_one x.1, rise_le_one x.2]) (by norm_num [diagonalTop, rise])
  rw [left_max, hr, ht]; norm_num

def cell (b : Bool) : Set diagonal := {x | x.val.1 = b}
def cellBase (b : Bool) : cell b := ⟨⟨(b, b), by simp [diagonal, selected]⟩, rfl⟩

theorem cell_point (b : Bool) (x : diagonal) (hx : x ∈ cell b) : x.val = (b, b) :=
  Prod.ext hx (((diagonal_iff x.val).mp x.property).symm.trans hx)

theorem cell_join (b : Bool) : Recombinable (cell b) (fun x => x.val.1) (fun x => x.val.2) :=
  fun x hx y hy => ⟨x, hx, rfl, by change x.val.2 = y.val.2; rw [cell_point b x hx, cell_point b y hy]⟩

theorem cell_left (b : Bool) :
    regionMaximum (cell b) (cellBase b) (fun x => rise x.val.1) = rise b :=
  region_max_from_witness (cell b) (cellBase b) (cellBase b) (fun x => rise x.val.1) (rise b)
    (fun x hx => by rw [cell_point b x hx]) rfl

theorem cell_right (b : Bool) :
    regionMaximum (cell b) (cellBase b) (fun x => fall x.val.2) = fall b :=
  region_max_from_witness (cell b) (cellBase b) (cellBase b) (fun x => fall x.val.2) (fall b)
    (fun x hx => by rw [cell_point b x hx]) rfl

theorem shared_separator_exact :
    finiteMaximum diagonalBase (fun x : diagonal => rise x.val.1 + fall x.val.2) =
      finiteMaximum false (fun b => regionMaximum (cell b) (cellBase b) (fun x => rise x.val.1) +
        regionMaximum (cell b) (cellBase b) (fun x => fall x.val.2)) :=
  separated_cover_maximum cell cellBase diagonalBase false
    (fun x => x.val.1) (fun x => x.val.2) cell_join (fun x => ⟨x.val.1, rfl⟩) rise fall

theorem separator_value_one :
    finiteMaximum false (fun b => regionMaximum (cell b) (cellBase b) (fun x => rise x.val.1) +
      regionMaximum (cell b) (cellBase b) (fun x => fall x.val.2)) = 1 := by
  simp only [cell_left, cell_right]
  rw [show (fun b => rise b + fall b) = (fun _ => (1 : ℝ)) from funext fun b => by cases b <;> norm_num [rise, fall],
    finiteMaximum_const]

def parityView (i : Fin 3) (x : Pair) : Bool :=
  if i = 0 then x.1 else if i = 1 then x.2 else xor x.1 x.2

theorem parity_pairs_join : ∀ i j : Fin 3, i ≠ j →
    Recombinable Set.univ (parityView i) (parityView j) := by unfold Recombinable; decide

theorem parity_block_not_join : ¬Recombinable (Set.univ : Set Pair)
    (fun x => (parityView 0 x, parityView 1 x)) (parityView 2) := by unfold Recombinable; decide

theorem parity_tree_refused :
    ¬Admitted (Set.univ : Set Pair) parityView HierarchySlackControls.tree012 := fun h =>
  parity_block_not_join fun x hx y hy => by
    obtain ⟨z, hz, hl, hr⟩ := h.2.2 x hx y hy
    exact ⟨z, hz, Prod.ext (congrFun hl ⟨0, by simp⟩) (congrFun hl ⟨1, by simp⟩), congrFun hr ⟨2, by simp⟩⟩

def desired (i : Fin 3) : Bool := decide (i = 2)
def matchRead (i : Fin 3) (b : Bool) : ℝ := if b = desired i then 1 else 0

theorem parity_single_max (i : Fin 3) :
    finiteMaximum (false, false) (fun x => matchRead i (parityView i x)) = 1 := by
  have upper : ∀ x, matchRead i (parityView i x) ≤ 1 := fun x => by unfold matchRead; split_ifs <;> norm_num
  fin_cases i
  · exact HierarchySlackControls.maximum_from_witness (false, false) (false, false) _ 1 upper
      (by norm_num [matchRead, desired, parityView, Fin.ext_iff])
  · exact HierarchySlackControls.maximum_from_witness (false, false) (false, false) _ 1 upper
      (by norm_num [matchRead, desired, parityView, Fin.ext_iff])
  · exact HierarchySlackControls.maximum_from_witness (false, false) (false, true) _ 1 upper
      (by norm_num [matchRead, desired, parityView, Fin.ext_iff])

theorem parity_joint_max :
    finiteMaximum (false, false) (fun x => ∑ i, matchRead i (parityView i x)) = 2 :=
  HierarchySlackControls.maximum_from_witness (false, false) (false, false) _ 2
    (fun ⟨a, b⟩ => by rw [Fin.sum_univ_three]; cases a <;> cases b <;> norm_num [matchRead, desired, parityView, Fin.ext_iff])
    (by rw [Fin.sum_univ_three]; norm_num [matchRead, desired, parityView, Fin.ext_iff])

theorem parity_loss_one :
    (∑ i, finiteMaximum (false, false) (fun x => matchRead i (parityView i x))) -
      finiteMaximum (false, false) (fun x => ∑ i, matchRead i (parityView i x)) = 1 := by
  simp only [parity_single_max, parity_joint_max]; norm_num

end
end VerificationKernel.Mechanics.Calibration.SourceJoinControls

end
