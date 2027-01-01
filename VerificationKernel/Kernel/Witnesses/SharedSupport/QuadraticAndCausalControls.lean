import VerificationKernel.Kernel.Consumer.ControllerResponse
import VerificationKernel.Kernel.Consumer.QuadraticDemand
import VerificationKernel.Kernel.Consumer.SpectralBudget
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi

/-!
# Shared Support — QuadraticAndCausalControls

Exact controls for quadratic read demand, joined controllers, and causal quadratic chains.
-/

section

/-! Exact controls for discarded cross terms, global budgets, successor demand,
and source terms. These are algebraic witnesses, not new learned-source runs. -/
namespace VerificationKernel.Mechanics.Calibration.QuadraticReadDemandControls
open VerificationKernel.Mechanics.Recovered.QuadraticReadDemand
open LinearMap (BilinForm)
noncomputable section

abbrev E := ℝ × ℝ
def first : E →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
def second : E →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
def square (f : E →ₗ[ℝ] ℝ) : BilinForm ℝ E := BilinForm.linMulLin f f
def plus : BilinForm ℝ E := square (first + second)
def minus : BilinForm ℝ E := square (first - second)
def one : BilinForm ℝ E := square first
def both : BilinForm ℝ E := square first + square second
def e0 : E := (1, 0)
def e1 : E := (0, 1)
def allOne : E := (1, 1)

theorem positive_accounts : (∀ x, 0 ≤ plus x x) ∧ (∀ x, 0 ≤ minus x x) :=
  ⟨fun x => mul_self_nonneg (x.1 + x.2), fun x => mul_self_nonneg (x.1 - x.2)⟩

theorem same_diagonals : plus e0 e0 = minus e0 e0 ∧ plus e1 e1 = minus e1 e1 := by
  change ((1 : ℝ) + 0) * (1 + 0) = (1 - 0) * (1 - 0) ∧
    ((0 : ℝ) + 1) * (0 + 1) = (0 - 1) * (0 - 1)
  norm_num

theorem different_joint_read : plus allOne allOne = 4 ∧ minus allOne allOne = 0 := by
  change (1 + 1) * (1 + 1) = (4 : ℝ) ∧ (1 - 1) * (1 - 1) = (0 : ℝ)
  norm_num

def probe : ℝ →ₗ[ℝ] E where
  toFun t := (t, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

def join : E →ₗ[ℝ] E where
  toFun x := (x.1, x.1 + x.2)
  map_add' _ _ := by ext <;> simp [add_left_comm, add_comm]
  map_smul' _ _ := by ext <;> simp [mul_add]

def shear : E →ₗ[ℝ] E where
  toFun x := (x.1 + x.2, x.2)
  map_add' _ _ := by ext <;> simp [add_left_comm, add_comm]
  map_smul' _ _ := by ext <;> simp [mul_add]

theorem same_present_read : read one probe = read both probe :=
  LinearMap.ext fun u => LinearMap.ext fun v => by change u * v = u * v + 0 * 0; ring

def frobeniusSquare (C : BilinForm ℝ E) : ℝ :=
  C e0 e0 ^ 2 + C e0 e1 ^ 2 + C e1 e0 ^ 2 + C e1 e1 ^ 2

theorem different_global_budget : frobeniusSquare one = 1 ∧ frobeniusSquare both = 2 := by
  change (1 * 1) ^ 2 + (1 * 0) ^ 2 + (0 * 1) ^ 2 + (0 * 0) ^ 2 = (1 : ℝ) ∧
    (1 * 1 + 0 * 0) ^ 2 + (1 * 0 + 0 * 1) ^ 2 +
      (0 * 1 + 1 * 0) ^ 2 + (0 * 0 + 1 * 1) ^ 2 = (2 : ℝ)
  norm_num

theorem different_successor_read :
    read one (join.comp probe) 1 1 = 1 ∧ read both (join.comp probe) 1 1 = 2 := by
  change 1 * 1 = (1 : ℝ) ∧ 1 * 1 + (1 + 0) * (1 + 0) = (2 : ℝ)
  norm_num

def factors : ℕ → ℝ | 0 => 2 | _ + 1 => 3
def maps : ℕ → E →ₗ[ℝ] E | 0 => shear | _ + 1 => join
def fresh : ℕ → BilinForm ℝ E | 0 => both | _ + 1 => (4 : ℝ) • one

/-- Uses the finite-depth theorem, not just evaluation of the nested formula. -/
theorem complete_two_stage :
    readback (fun _ => E) one factors maps fresh 2 probe 1 1 = 34 := by
  rw [readback_eq]
  change 3 * (2 * ((1 + (1 + 0)) * (1 + (1 + 0))) +
    (1 * 1 + (1 + 0) * (1 + 0))) + 4 * (1 * 1) = (34 : ℝ)
  norm_num

theorem omitted_fresh_changes_result :
    read (step (step one 2 shear 0) 3 join ((4 : ℝ) • one)) probe 1 1 = 28 := by
  change 3 * (2 * ((1 + (1 + 0)) * (1 + (1 + 0))) + 0) + 4 * (1 * 1) = (28 : ℝ)
  norm_num

theorem omitted_carry_changes_result :
    read (step (step one 2 shear both) 0 join ((4 : ℝ) • one)) probe 1 1 = 4 := by
  rw [zero_carry]
  change 4 * (1 * 1) = (4 : ℝ)
  norm_num

theorem omitted_scales_change_result :
    read (step (step one 1 shear both) 1 join ((4 : ℝ) • one)) probe 1 1 = 10 := by
  change 1 * (1 * ((1 + (1 + 0)) * (1 + (1 + 0))) +
    (1 * 1 + (1 + 0) * (1 + 0))) + 4 * (1 * 1) = (10 : ℝ)
  norm_num

/-- A genuinely rectangular final map: two source coordinates to one output.
It preserves the same complete value, without dropping an input coordinate. -/
theorem rectangular_final_read :
    step (step one 2 shear both) 3 (join.comp probe)
      ((4 : ℝ) • BilinForm.linMulLin (LinearMap.id : ℝ →ₗ[ℝ] ℝ) LinearMap.id) 1 1 = 34 := by
  change 3 * (2 * ((1 + (1 + 0)) * (1 + (1 + 0))) +
    (1 * 1 + (1 + 0) * (1 + 0))) + 4 * (1 * 1) = (34 : ℝ)
  norm_num

end
end VerificationKernel.Mechanics.Calibration.QuadraticReadDemandControls

end

section

namespace VerificationKernel.Mechanics.Calibration.JoinedControllerControls
open VerificationKernel.Mechanics.Recovered.JoinedControllerConsumer

/-- Uniform nonlinear graph use, not a fitted endpoint. -/
theorem aligned_complete_margin {z g : ℝ} (hz : -1 ≤ z)
    (hsector : 0 ≤ (g-1/2)*z) : (1:ℝ)/4 ≤ 3/4+g*z := by nlinarith

/-- A separately admissible gain/argument pairing can violate the source graph. -/
theorem independent_pair_counterexample :
    ((1:ℝ)-1/2)*(-1) < 0 ∧ 3/4+(1:ℝ)*(-1) < 0 := by norm_num

/-- Dropping the graph slack requires a nonnegative multiplier. -/
theorem negative_multiplier_counterexample :
    (-1:ℝ) * ((1-1/2)*1) < 0 := by norm_num

/-- Native anchor widths are substantive even when all three values are positive. -/
theorem width_cannot_be_dropped :
    sector (49/100:ℝ) (1/2) 1 (1/100) 0 = 0 ∧
      ((49/100:ℝ)-1/2)*1 < 0 := by norm_num [sector, contact]

/-- Two complete rival margins share this source; the second retains its sign. -/
theorem second_complete_margin {z : ℝ} (hz : z ≤ 1) : (1:ℝ) ≤ 2-z := by linarith

/-- A companion value uses the very same gain/argument relationship. -/
theorem companion_value {z g : ℝ} (hl : -1 ≤ z) (hu : z ≤ 1)
    (gl : 0 ≤ g) (gu : g ≤ 1) (hs : 0 ≤ (g-1/2)*z) :
    0 ≤ (2*g-1)*z ∧ (2*g-1)*z ≤ 1 := by
  refine ⟨by nlinarith, ?_⟩
  by_cases hz : 0 ≤ z
  · nlinarith [mul_nonneg (show 0 ≤ 1 - g by linarith) hz]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos gl (le_of_lt (lt_of_not_ge hz))]

/-- Keeping the old suffix after a graph subtraction double-counts a slack.
These are abstract sector-compatible numbers, not claimed native sigmoid outputs. -/
theorem recursive_rebinding_control :
    (3/4:ℝ)^2 = 1/8+1/4+3/16 ∧
      (3/4:ℝ)^2 ≠ 5/16+1/4+3/16 := by norm_num

end VerificationKernel.Mechanics.Calibration.JoinedControllerControls

end

section

/-! Exact controls, not learned-source executions. The frozen tangent has
zero reference queries, keys 2/3, values 11/13 and common q/k/v perturbations.
Its equal softmax weights follow from the zero query; they are not fitted. -/
namespace VerificationKernel.Mechanics.Calibration.CausalQuadraticControls
open VerificationKernel.Mechanics.Recovered
open CausalSourceRead SupportedFreshAccount QuadraticReadDemand
open LinearMap (BilinForm)
open Finset
noncomputable section

def probability (i j : Fin 2) : ℝ :=
  if j ≤ i then (if i = 0 then 1 else 1/2) else 0

def controlled : Chain (Fin 2) ℝ ℝ ℝ where
  query _ j x := (if j = 0 then 2 else 3) * x
  key _ _ _ := 0
  query_zero := by intro _ _; simp
  key_zero := by intro _ _; rfl
  response i s j := probability i j * (s j - ∑ k, probability i k * s k)
  response_zero := by intro _; funext _; simp
  deliver _ j x := x * (if j = 0 then 11 else 13)
  deliver_zero := by intro _ _; simp
  value _ x := x
  value_zero := by intro _; rfl
  probability := probability
  masked := by intro i j hj; simp [probability, not_le_of_gt hj]
  write _ x := x
  write_zero := by intro _; rfl
  localResponse _ x := 2*x
  local_zero := by intro _; simp
  parallel := false

theorem unseen_input_zero : controlled.run (Pi.single 1 (1 : ℝ)) 0 = 0 :=
  future_source_column controlled 0 1 (by decide) 1 0 (by decide)

theorem same_input_visible_later : controlled.run (Pi.single 1 (1 : ℝ)) 1 = 6 := by
  norm_num [Chain.run, Chain.residual, Chain.blend, Chain.responseRow, Chain.score,
    controlled, probability, Fin.sum_univ_two, Pi.single_apply]

theorem changed_message_both_terms :
    (∑ j, controlled.deliver 1 j (controlled.responseRow (Pi.single 1 (1 : ℝ)) 1 j)) = 1/2 ∧
    (∑ j, controlled.probability 1 j * controlled.value j
      ((Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) j)) = 1/2 := by
  norm_num [Chain.responseRow, Chain.score, controlled, probability,
    Fin.sum_univ_two, Pi.single_apply]

def scalarSquare : BilinForm ℝ ℝ :=
  BilinForm.linMulLin (LinearMap.id : ℝ →ₗ[ℝ] ℝ) LinearMap.id
def allowances (b : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then 1 else b
def singletonSupport : Finset (Fin 2) := {0}

theorem exact_unread_charge (b : ℝ) :
    (inheritedAccount (allowances b) (fun _ => scalarSquare) singletonSupport -
      localAccount (allowances b) (fun _ => scalarSquare) singletonSupport) 1 1 = b := by
  simp [inheritedAccount, localAccount, mass, energy, allowances, singletonSupport,
    scalarSquare, Fin.sum_univ_two]

theorem exact_carried_charge :
    QuadraticReadDemand.read
      (inheritedAccount (allowances 2) (fun _ => scalarSquare) singletonSupport -
      localAccount (allowances 2) (fun _ => scalarSquare) singletonSupport)
      ((3 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) 1 1 = 18 := by
  norm_num [QuadraticReadDemand.read, inheritedAccount, localAccount, mass, energy, allowances,
    singletonSupport, scalarSquare, Fin.sum_univ_two]

theorem missing_mask_is_consequential :
    (1 : ℝ)*0 + 0*7 = 0 ∧ (1 : ℝ)*0 + 1*7 = 7 := by norm_num

theorem global_mean_not_prefix_local :
    ((0 : ℝ)+0)/2 = 0 ∧ ((0 : ℝ)+1)/2 = 1/2 ∧ (0 : ℝ) < 1/2 := by norm_num

theorem product_cross_contact_cannot_be_dropped :
    (1/10 : ℝ) + (1/20)*(1+1/10) = 31/200 ∧
    (1/10 : ℝ) + 1/20 < 31/200 := by norm_num

abbrev E := ℝ × ℝ
def xRead : E →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
def yRead : E →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
def identityForm : BilinForm ℝ E :=
  BilinForm.linMulLin xRead xRead + BilinForm.linMulLin yRead yRead
def vRead : E →ₗ[ℝ] ℝ := (3/5 : ℝ) • xRead + (4/5 : ℝ) • yRead
def smaller : BilinForm ℝ E := BilinForm.linMulLin vRead vRead

theorem smaller_in_quadratic_order (u : E) : smaller u u ≤ identityForm u u := by
  change ((3/5 : ℝ)*u.1 + (4/5 : ℝ)*u.2) * ((3/5 : ℝ)*u.1 + (4/5 : ℝ)*u.2) ≤ u.1*u.1 + u.2*u.2
  nlinarith [sq_nonneg ((4/5 : ℝ)*u.1 - (3/5 : ℝ)*u.2)]

def rowSumBound (C : BilinForm ℝ E) : ℝ :=
  max (|C (1,0) (1,0)| + |C (1,0) (0,1)|) (|C (0,1) (1,0)| + |C (0,1) (0,1)|)

theorem smaller_order_larger_proxy :
    rowSumBound smaller = 28/25 ∧ rowSumBound identityForm = 1 ∧
    rowSumBound identityForm < rowSumBound smaller := by
  norm_num [rowSumBound, smaller, identityForm, vRead, xRead, yRead]

end
end VerificationKernel.Mechanics.Calibration.CausalQuadraticControls

end
