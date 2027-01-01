import VerificationKernel.Kernel.Consumer.QuadraticDemand
import VerificationKernel.Kernel.Consumer.SpectralBudget
import VerificationKernel.Kernel.Decisions.CoupledSupport
import VerificationKernel.Kernel.Decisions.NativeMargins
import Mathlib.Algebra.BigOperators.Fin

/-!
# Shared Support — GapAndSlackControls

Exact algebraic controls for balanced source gaps and hierarchical coupling slacks.
-/

section

/-! Exact algebraic controls. These are not additional trained-source runs. -/
namespace VerificationKernel.Mechanics.Calibration.BalancedGapControls
open VerificationKernel.Mechanics.Recovered
open BalancedSourceGap BalancedGapRead
open LinearMap (BilinForm)
noncomputable section

def one : ℝ →ₗ[ℝ] ℝ := LinearMap.id

theorem relative_sign_changes_gap :
    gap (balanced (outer one) (1/2) LinearMap.id (outer one) 0)
      (update one LinearMap.id one) 1 1 = 0 ∧
    gap (balanced (outer one) (1/2) LinearMap.id (outer (-one)) 0)
      (update one LinearMap.id (-one)) 1 1 = 4 := by
  norm_num [gap, balanced, outer, update, one, QuadraticReadDemand.read]

theorem equal_quadratic_state_different_signed_state :
    outer one = outer (-one) ∧ one 1 = 1 ∧ (-one) 1 = -1 :=
  ⟨LinearMap.ext fun u => LinearMap.ext fun v => by change u * v = (-u) * (-v); ring,
   by norm_num [one]⟩

abbrev E := ℝ × ℝ
def carried : E →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • LinearMap.snd ℝ ℝ ℝ
def fresh : E →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

theorem first_balance_iff (t : ℝ) :
    alignment carried LinearMap.id fresh t (1,0) = 0 ↔ t = 1/2 := by
  change (1-t)*(1+2*0)-t*(1+0) = 0 ↔ t = 1/2
  constructor <;> intro h <;> linarith

theorem second_balance_iff (t : ℝ) :
    alignment carried LinearMap.id fresh t (0,1) = 0 ↔ t = 2/3 := by
  change (1-t)*(0+2*1)-t*(0+1) = 0 ↔ t = 2/3
  constructor <;> intro h <;> linarith

theorem no_shared_zero_balance : ¬ ∃ t : ℝ,
    alignment carried LinearMap.id fresh t (1,0) = 0 ∧
    alignment carried LinearMap.id fresh t (0,1) = 0 := by
  rintro ⟨t, h0, h1⟩
  linarith [(first_balance_iff t).mp h0, (second_balance_iff t).mp h1]

theorem competing_complete_reads :
    gap (balanced (outer carried) (1/2) LinearMap.id (outer fresh) 0)
      (update carried LinearMap.id fresh) (0,1) (0,1) = 1 ∧
    gap (balanced (outer carried) (2/3) LinearMap.id (outer fresh) 0)
      (update carried LinearMap.id fresh) (1,0) (1,0) = 1/2 := by
  norm_num [gap, balanced, outer, update, carried, fresh, QuadraticReadDemand.read]

abbrev V (_ : ℕ) := ℝ
def maps (n : ℕ) : V (n+1) →ₗ[ℝ] V n := LinearMap.id
def injections (n : ℕ) : V (n+1) →ₗ[ℝ] ℝ := if n = 0 then -one else one
def majorants (n : ℕ) : BilinForm ℝ (V (n+1)) := outer (injections n)

theorem complete_two_stage_gap :
    gap (enclosure V maps (outer one) (fun _ => 1/2) majorants (fun _ => 0) 2)
      (signal V one maps injections 2) 1 1 = 9 := by
  norm_num [enclosure, QuadraticReadDemand.forward, QuadraticReadDemand.step,
    QuadraticReadDemand.read, signal, update, injections, majorants, maps, gap, outer, one]

theorem zero_fresh_retains_contact :
    gap (QuadraticReadDemand.read ((4 : ℝ) • outer one) ((3 : ℝ) • one) +
      (2 : ℝ) • outer one) (one.comp ((3 : ℝ) • one)) 1 1 = 29 := by
  norm_num [gap, outer, one, QuadraticReadDemand.read]

theorem zero_carry_can_retain_slack : gap ((2 : ℝ) • outer one) one 1 1 = 1 := by
  norm_num [gap, outer, one]

theorem signed_contact_needs_its_own_premise :
    gap (balanced (outer one) (1/2) LinearMap.id (outer (-one))
      ((-4 : ℝ) • outer one)) (update one LinearMap.id (-one)) 1 1 = 0 ∧
    alignment one LinearMap.id (-one) (1/2) 1 = 1 := by
  norm_num [gap, balanced, outer, update, alignment, one, QuadraticReadDemand.read]

def states (_ : ℕ) : ℝ →ₗ[ℝ] ℝ := one
def cutMaps (n : ℕ) : V (n+1) →ₗ[ℝ] V n := 0
def exactFresh (_ : ℕ) : BilinForm ℝ ℝ := outer one

theorem zero_carry_cuts_an_old_gap :
    gap ((2 : ℝ) • outer one) one 1 1 = 1 ∧
    gap (QuadraticReadDemand.forward V ((2 : ℝ) • outer one) (fun _ => 0)
      cutMaps exactFresh 1) (states 1) 1 1 = 0 ∧
    SourceGapTransport.closes V states (fun _ => 0) cutMaps
      ((2 : ℝ) • outer one) exactFresh 1 1 := by
  norm_num [gap, outer, one, states, cutMaps, exactFresh,
    QuadraticReadDemand.forward, QuadraticReadDemand.step, QuadraticReadDemand.read,
    SourceGapTransport.closes, SourceGapTransport.sourceInjection]

end
end VerificationKernel.Mechanics.Calibration.BalancedGapControls

end

section

/-! Exact mathematical controls, not sampled model evidence. -/
namespace VerificationKernel.Mechanics.Calibration.HierarchySlackControls
open Finset VerificationKernel.Mechanics.Recovered
open Deciding DecidingComposition DecidingComposition.SourceCeiling CouplingHierarchy
noncomputable section

theorem maximum_from_witness {X : Type*} [Fintype X] (base witness : X) (p : X → ℝ)
    (m : ℝ) (upper : ∀ x, p x ≤ m) (attained : p witness = m) :
    finiteMaximum base p = m :=
  le_antisymm ((finiteMaximum_le_iff base p m).mpr upper) (attained ▸ le_finiteMaximum base p witness)

def aligned (g x : Bool) : ℝ := if x then (if g then 2 else 1) else 0

theorem shared_maximum : groupingSlack aligned false = 0 :=
  (common_maximizer_iff aligned false).mpr ⟨true, fun g =>
    (maximum_from_witness false true _ _ (fun x => by cases g <;> cases x <;> norm_num [aligned]) rfl).symm⟩

def offDiagonal (g x : Fin 3) : ℝ := if x = g then 0 else 1

theorem offDiagonal_max (g : Fin 3) : finiteMaximum 0 (offDiagonal g) = 1 := by
  have upper : ∀ x, offDiagonal g x ≤ 1 := fun x => by unfold offDiagonal; split_ifs <;> norm_num
  fin_cases g
  · exact maximum_from_witness 0 1 _ 1 upper (by norm_num [offDiagonal, Fin.ext_iff])
  · exact maximum_from_witness 0 2 _ 1 upper (by norm_num [offDiagonal, Fin.ext_iff])
  · exact maximum_from_witness 0 0 _ 1 upper (by norm_num [offDiagonal, Fin.ext_iff])

theorem offDiagonal_total (x : Fin 3) : (∑ g, offDiagonal g x) = 2 := by
  rw [Fin.sum_univ_three]
  fin_cases x <;> norm_num [offDiagonal, Fin.ext_iff]

theorem pairwise_maximizers (g h : Fin 3) :
    ∃ x, offDiagonal g x = finiteMaximum 0 (offDiagonal g) ∧
      offDiagonal h x = finiteMaximum 0 (offDiagonal h) := by
  simp only [offDiagonal_max]
  fin_cases g <;> fin_cases h <;>
    solve
    | refine ⟨0, ?_, ?_⟩ <;> norm_num [offDiagonal, Fin.ext_iff]
    | refine ⟨1, ?_, ?_⟩ <;> norm_num [offDiagonal, Fin.ext_iff]
    | refine ⟨2, ?_, ?_⟩ <;> norm_num [offDiagonal, Fin.ext_iff]

theorem pairwise_but_grouping_loss_one : groupingSlack offDiagonal 0 = 1 := by
  unfold groupingSlack
  rw [show (fun x => ∑ g, offDiagonal g x) = (fun _ => (2 : ℝ)) from funext offDiagonal_total]
  norm_num [offDiagonal_max, Fin.sum_univ_succ]

theorem pairwise_without_common :
    ¬∃ x, ∀ g, offDiagonal g x = finiteMaximum 0 (offDiagonal g) :=
  (no_common_maximizer_iff_positive offDiagonal 0).mpr (by rw [pairwise_but_grouping_loss_one]; norm_num)

def antiFields (g x : Bool) : ℝ :=
  if g then (if x then 0 else 1) else (if x then 2 else 0)

def antiBounds (g : Bool) : ℝ := if g then 2 else 3

theorem anti_max (g : Bool) :
    finiteMaximum false (antiFields g) = if g then 1 else 2 := by
  cases g
  · exact maximum_from_witness false true _ _ (fun x => by cases x <;> norm_num [antiFields]) (by norm_num [antiFields])
  · exact maximum_from_witness false false _ _ (fun x => by cases x <;> norm_num [antiFields]) (by norm_num [antiFields])

theorem anti_total_max : finiteMaximum false (fun x => ∑ g, antiFields g x) = 2 :=
  maximum_from_witness false true _ _
    (fun x => by cases x <;> norm_num [antiFields, Fintype.sum_bool])
    (by norm_num [antiFields, Fintype.sum_bool])

/-- Abstract finite fields: the four distinct terms can all be strictly positive. -/
theorem four_slacks :
    supportSlack antiFields antiBounds false = 2 ∧
    groupingSlack antiFields false = 1 ∧
    sourceReserve antiFields false false = 1 ∧
    nativeSupportSlack (univ : Finset Unit) (fun _ => 1) (fun _ => 0)
      (fun _ => -1) (fun _ => 1) = 1 := by
  simp only [supportSlack, groupingSlack, sourceReserve, nativeSupportSlack, anti_max, anti_total_max]
  norm_num [antiFields, antiBounds, Fintype.sum_bool, boxSupport]

theorem four_slack_contact :
    (9 : ℝ) - (10 - (∑ g, antiBounds g) +
      boxSupport (univ : Finset Unit) (fun _ => 1) (fun _ => -1) (fun _ => 1)) =
      supportSlack antiFields antiBounds false + groupingSlack antiFields false +
      sourceReserve antiFields false false +
      nativeSupportSlack (univ : Finset Unit) (fun _ => 1) (fun _ => 0)
        (fun _ => -1) (fun _ => 1) :=
  native_slack_identity antiFields antiBounds false false (univ : Finset Unit)
    (fun _ => 1) (fun _ => 0) (fun _ => -1) (fun _ => 1) 10 9
    (by norm_num [antiFields, Fintype.sum_bool])

def tree01 : Tree (Fin 3) ({0} ∪ {1}) := .join (by decide) (.leaf {0}) (.leaf {1})
def tree012 : Tree (Fin 3) (({0} ∪ {1}) ∪ {2}) := .join (by decide) tree01 (.leaf {2})
def tree12 : Tree (Fin 3) ({1} ∪ {2}) := .join (by decide) (.leaf {1}) (.leaf {2})
def tree0_12 : Tree (Fin 3) ({0} ∪ ({1} ∪ {2})) := .join (by decide) (.leaf {0}) tree12

def polynomial (b : Fin 3 → ℝ) : ℝ :=
  7 + b 0 + b 1 + b 2 + b 0 * b 1 - b 0 * b 1 * b 2

theorem inner_pair (b : Fin 3 → ℝ) :
    componentField tree012 polynomial (fun _ => 0) (.inl (.inr (.inr ()))) b = b 0 * b 1 := by
  simp [componentField, tree012, tree01, value, faceValue, polynomial, hybrid]; ring

theorem root_triple (b : Fin 3 → ℝ) :
    componentField tree012 polynomial (fun _ => 0) (.inr (.inr ())) b = -(b 0 * b 1 * b 2) := by
  simp [componentField, tree012, value, faceValue, polynomial, hybrid]; ring

theorem alternate_inner_zero (b : Fin 3 → ℝ) :
    componentField tree0_12 polynomial (fun _ => 0) (.inr (.inl (.inr (.inr ())))) b = 0 := by
  simp [componentField, tree0_12, tree12, value, faceValue, polynomial, hybrid]

theorem alternate_root (b : Fin 3 → ℝ) :
    componentField tree0_12 polynomial (fun _ => 0) (.inr (.inr ())) b =
      b 0 * b 1 - b 0 * b 1 * b 2 := by
  simp [componentField, tree0_12, value, faceValue, polynomial, hybrid]; ring

theorem original_reassembled (b : Fin 3 → ℝ) :
    polynomial b = 7 + ∑ k, componentField tree012 polynomial (fun _ => 0) k b := by
  have h := source_component_total tree012 polynomial (fun _ => 0) b
  have hface : faceValue polynomial (fun _ => 0) (({0} ∪ {1}) ∪ {2}) b = polynomial b := by
    rw [show (({0} ∪ {1}) ∪ {2} : Finset (Fin 3)) = univ by decide, faceValue_univ]
  rw [hface] at h; norm_num [polynomial] at h ⊢; linarith

theorem alternate_reassembled (b : Fin 3 → ℝ) :
    polynomial b = 7 + ∑ k, componentField tree0_12 polynomial (fun _ => 0) k b := by
  have h := source_component_total tree0_12 polynomial (fun _ => 0) b
  have hface : faceValue polynomial (fun _ => 0) ({0} ∪ ({1} ∪ {2})) b = polynomial b := by
    rw [show ({0} ∪ ({1} ∪ {2}) : Finset (Fin 3)) = univ by decide, faceValue_univ]
  rw [hface] at h; norm_num [polynomial] at h ⊢; linarith

theorem triple_owned_once :
    (∑ k, if (univ : Finset (Fin 3)) ∈ ownedCoalitions tree012 k then (1 : ℕ) else 0) = 1 :=
  nonempty_interaction_owned_once tree012 univ (by decide) (by decide)

def bit (b : Bool) : ℝ := if b then 1 else 0

def nativeMargin (k : Fin 3) (b : Bool → Bool) : ℝ :=
  (if k = 0 then 0 else if k = 1 then 3 else 4) - bit (b false) * bit (b true)

def nativeScores (k : Fin 3) : ℝ := if k = 0 then 5 else if k = 1 then 3 else 2
def nativeRow (k : Fin 3) (_ : Unit) : ℝ := if k = 1 then 1 else -1
def fullLeaf : Tree Bool univ := .leaf univ

theorem margin_modulation (k : Fin 3) (b : Bool → Bool) :
    contextModulation (nativeMargin k) (fun _ => false) {false} b = bit (b false) * bit (b true) := by
  simp [contextModulation, sourceDrop, localDrop, nativeMargin, bit, hybrid]

theorem hierarchy_uniform_control (k : Fin 3) (b : Bool → Bool) (g : Unit) :
    groupFields fullLeaf (nativeMargin k) (fun _ => false) {false} (fun _ => ()) g b ≤ 1 := by
  cases g
  have ht := groupFields_total fullLeaf (nativeMargin k) (fun _ => false) b {false} (fun _ => ())
  simp only [Fintype.sum_unique] at ht
  rw [ht, margin_modulation]
  cases h0 : b false <;> cases h1 : b true <;> norm_num [bit]

/-- Complete three-output certificate with shared error, opposite signed rows,
and a uniform bound on the complete source hierarchy's modulation. -/
theorem complete_native_decision : ∀ k : Fin 3, k ≠ 0 → nativeScores k < nativeScores 0 := by
  apply hierarchy_all_rivals fullLeaf nativeMargin (fun _ => false) (fun _ => true)
    {false} (fun _ => ()) (fun _ _ => 1) (univ : Finset Unit) 0 nativeScores nativeRow
    (fun _ => 0) (fun _ => -(1 / 4)) (fun _ => 1 / 4)
  · intro k hk; fin_cases k <;> norm_num [nativeScores, nativeMargin, nativeRow, bit] at *
  · intro k _ x g; exact hierarchy_uniform_control k x g
  · intro _ _ _ _ _; norm_num
  · intro _ _ _ _ _; norm_num
  · intro k hk
    fin_cases k <;>
      norm_num [anchoredAssembly, assembleSlices, nativeMargin, nativeRow, bit, hybrid, boxSupport] at *

theorem zero_lower_is_not_strict :
    ¬(∀ (native lower : ℝ), lower ≤ native → 0 ≤ lower → 0 < native) := fun h => by
  have hz := h 0 0 le_rfl le_rfl; norm_num at hz

end
end VerificationKernel.Mechanics.Calibration.HierarchySlackControls

end
