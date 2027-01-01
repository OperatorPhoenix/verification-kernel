import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A bridge's residual, by side (Plan 4, PLAN_4R S-DS2.4; lane P4AL, 2026-11-23). Two compositions of a producer `f` (realized
`fh`, residual `ρp`), a consumer `g` (realized `gh`, residual `ρc`, Lipschitz constant `L`) and a bridge `b` (moving a point
by at most `ε`), each the triangle inequality twice; and the counter-case of the plan's one formula for both sides.
* `output_bridge` (P4R-COMPOSE-OUTPUT-BRIDGE): a bridge on the consumer's OUTPUT costs `L ρp + ρc + ε`;
* `input_bridge` (the seat's input-bridge statement of 00:24, PLAN_4R section 5): a bridge on the consumer's INPUT is read
  through the consumer, `L (ρp + ε) + ρc`. Its transducer form is `DefectSimulation.accumulation_from`
  (P4R-COMPOSE-RESIDUAL-INSTANCE, closed) and `accumulation_from_triangle` (staged beside this file);
* `plan_counter` (P4R-COMPOSE-PLAN-COUNTER) and `plan_form_fails`: the plan's `ρ = L ρp + ρc + ε` read on the input side is false,
  on the planted chain `g = gh = 2·`, `f = fh = 0`, `b = · + 1` (deviation 2, the plan's bound 1);
* `input_bridge_toy`, `output_bridge_toy` and `sides_attained`: on that chain each side's bound is attained (2 and 1), so
  neither constant can be lowered there and the side is part of the statement.
Texts: PLAN_4R section 5's scratch proofs (P4PLAN_proofs.lean, examples two to four). -/

namespace VerificationKernel.Mechanics.Recovered.BridgeResidual

section

variable {X Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]

/-- **The output-side bridge** (P4R-COMPOSE-OUTPUT-BRIDGE): the realized composition read through a bridge `b` on the
consumer's output is within `L ρp + ρc + ε` of the ideal composition. -/
theorem output_bridge (f fh : X → Y) (g gh : Y → Z) (b : Z → Z) (L ρp ρc ε : ℝ) (hL : 0 ≤ L)
    (hg : ∀ y y', ‖g y - g y'‖ ≤ L * ‖y - y'‖) (hf : ∀ x, ‖f x - fh x‖ ≤ ρp)
    (hgc : ∀ y, ‖g y - gh y‖ ≤ ρc) (hb : ∀ z, ‖b z - z‖ ≤ ε) (x : X) :
    ‖g (f x) - b (gh (fh x))‖ ≤ L * ρp + ρc + ε := by
  have h1 := hg (f x) (fh x)
  have h2 := hgc (fh x)
  have h3 := hb (gh (fh x))
  have h4 := mul_le_mul_of_nonneg_left (hf x) hL
  have e : g (f x) - b (gh (fh x)) =
      ((g (f x) - g (fh x)) + (g (fh x) - gh (fh x))) - (b (gh (fh x)) - gh (fh x)) := by abel
  have n1 := norm_sub_le ((g (f x) - g (fh x)) + (g (fh x) - gh (fh x))) (b (gh (fh x)) - gh (fh x))
  have n2 := norm_add_le (g (f x) - g (fh x)) (g (fh x) - gh (fh x))
  rw [e]
  linarith

/-- **The input-side bridge**: a bridge `b` between the producer's realized output and the consumer's input is read
through the consumer, so its `ε` is multiplied by `L` with the producer's residual: `L (ρp + ε) + ρc`. -/
theorem input_bridge (f fh : X → Y) (g gh : Y → Z) (b : Y → Y) (L ρp ρc ε : ℝ) (hL : 0 ≤ L)
    (hg : ∀ y y', ‖g y - g y'‖ ≤ L * ‖y - y'‖) (hf : ∀ x, ‖f x - fh x‖ ≤ ρp) (hb : ∀ y, ‖b y - y‖ ≤ ε)
    (hgc : ∀ y, ‖g y - gh y‖ ≤ ρc) (x : X) :
    ‖g (f x) - gh (b (fh x))‖ ≤ L * (ρp + ε) + ρc := by
  have h1 := hg (f x) (b (fh x))
  have h2 := hgc (b (fh x))
  have e1 : f x - b (fh x) = (f x - fh x) - (b (fh x) - fh x) := by abel
  have n0 := norm_sub_le (f x - fh x) (b (fh x) - fh x)
  have h5 : ‖f x - b (fh x)‖ ≤ ρp + ε := by rw [e1]; linarith [hf x, hb (fh x)]
  have h6 := mul_le_mul_of_nonneg_left h5 hL
  have e : g (f x) - gh (b (fh x)) = (g (f x) - g (b (fh x))) + (g (b (fh x)) - gh (b (fh x))) := by abel
  have n1 := norm_add_le (g (f x) - g (b (fh x))) (g (b (fh x)) - gh (b (fh x)))
  rw [e]
  linarith

end

/-- The planted chain's consumer `y ↦ 2 y` is `2`-Lipschitz. -/
theorem planted_lip (y y' : ℝ) : ‖2 * y - 2 * y'‖ ≤ 2 * ‖y - y'‖ := by
  rw [show (2 : ℝ) * y - 2 * y' = 2 * (y - y') by ring, norm_mul, Real.norm_eq_abs, abs_two]

/-- The planted chain's bridge `y ↦ y + 1` moves every point by `1`. -/
theorem planted_shift (y : ℝ) : ‖(y + 1) - y‖ ≤ 1 := by
  rw [add_sub_cancel_left, norm_one]

/-- **The plan's input-side bound is refuted on the planted chain** (P4R-COMPOSE-PLAN-COUNTER): `g = gh = 2·`,
`f = fh = 0`, `b = · + 1`, so `ρp = ρc = 0`, `ε = 1`, `L = 2`; the deviation `‖2·0 - 2·(0 + 1)‖ = 2` exceeds
`L ρp + ρc + ε = 1`. -/
theorem plan_counter : ¬ (‖(2:ℝ) * 0 - 2 * ((0:ℝ) + 1)‖ ≤ (2:ℝ) * 0 + 0 + 1) := by
  norm_num [Real.norm_eq_abs]

/-- **The plan's formula is false on the input side** (the counter-case of S-DS2.4's input-side residual): no statement
that bounds every input-side bridge by `L ρp + ρc + ε` holds; the planted chain refutes it (`plan_counter`). -/
theorem plan_form_fails :
    ¬ ∀ (f fh g gh b : ℝ → ℝ) (L ρp ρc ε : ℝ), 0 ≤ L → (∀ y y', ‖g y - g y'‖ ≤ L * ‖y - y'‖) →
      (∀ x, ‖f x - fh x‖ ≤ ρp) → (∀ y, ‖b y - y‖ ≤ ε) → (∀ y, ‖g y - gh y‖ ≤ ρc) →
      ∀ x, ‖g (f x) - gh (b (fh x))‖ ≤ L * ρp + ρc + ε := fun h =>
  plan_counter (h (fun _ => 0) (fun _ => 0) (fun y => 2 * y) (fun y => 2 * y) (fun y => y + 1) 2 0 0 1
    (by norm_num) planted_lip (fun _ => by simp) planted_shift (fun _ => by simp) 0)

/-- A closed instance of `input_bridge` (class toy): the planted chain, bound `2 (0 + 1) + 0`. -/
theorem input_bridge_toy : ‖(2:ℝ) * 0 - 2 * ((0:ℝ) + 1)‖ ≤ (2:ℝ) * (0 + 1) + 0 :=
  input_bridge (X := ℝ) (fun _ => 0) (fun _ => 0) (fun y => 2 * y) (fun y => 2 * y) (fun y => y + 1) 2 0 0 1
    (by norm_num) planted_lip (fun _ => by simp) planted_shift (fun _ => by simp) 0

/-- A closed instance of `output_bridge` (class toy): the same chain with the bridge on the consumer's output, bound
`2 · 0 + 0 + 1`. -/
theorem output_bridge_toy : ‖(2:ℝ) * 0 - ((2:ℝ) * 0 + 1)‖ ≤ (2:ℝ) * 0 + 0 + 1 :=
  output_bridge (X := ℝ) (fun _ => 0) (fun _ => 0) (fun y => 2 * y) (fun y => 2 * y) (fun z => z + 1) 2 0 0 1
    (by norm_num) planted_lip (fun _ => by simp) (fun _ => by simp) planted_shift 0

/-- **Both sides attained on the planted chain**: the input-side deviation is `2 = L (ρp + ε) + ρc` and the output-side one
is `1 = L ρp + ρc + ε`, so each bound is attained there and the two sides differ by `(L - 1) ε`. -/
theorem sides_attained :
    ‖(2:ℝ) * 0 - 2 * ((0:ℝ) + 1)‖ = (2:ℝ) * (0 + 1) + 0 ∧ ‖(2:ℝ) * 0 - ((2:ℝ) * 0 + 1)‖ = (2:ℝ) * 0 + 0 + 1 := by
  constructor <;> norm_num [Real.norm_eq_abs]

/-! The collided statements (plan4/plan4r/statements.json and plan4/lean/p4al/statements.json), each the theorem above. -/

section

variable {X Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]

/-- P4R-COMPOSE-OUTPUT-BRIDGE -/
example (f fh : X → Y) (g gh : Y → Z) (b : Z → Z) (L ρp ρc ε : ℝ) (hL : 0 ≤ L) (hg : ∀ y y', ‖g y - g y'‖ ≤ L * ‖y - y'‖) (hf : ∀ x, ‖f x - fh x‖ ≤ ρp) (hgc : ∀ y, ‖g y - gh y‖ ≤ ρc) (hb : ∀ z, ‖b z - z‖ ≤ ε) (x : X) : ‖g (f x) - b (gh (fh x))‖ ≤ L * ρp + ρc + ε :=
  output_bridge f fh g gh b L ρp ρc ε hL hg hf hgc hb x

/-- P4AL-INPUT-BRIDGE -/
example (f fh : X → Y) (g gh : Y → Z) (b : Y → Y) (L ρp ρc ε : ℝ) (hL : 0 ≤ L) (hg : ∀ y y', ‖g y - g y'‖ ≤ L * ‖y - y'‖) (hf : ∀ x, ‖f x - fh x‖ ≤ ρp) (hb : ∀ y, ‖b y - y‖ ≤ ε) (hgc : ∀ y, ‖g y - gh y‖ ≤ ρc) (x : X) : ‖g (f x) - gh (b (fh x))‖ ≤ L * (ρp + ε) + ρc :=
  input_bridge f fh g gh b L ρp ρc ε hL hg hf hb hgc x

end

/-- P4R-COMPOSE-PLAN-COUNTER -/
example : ¬ (‖(2:ℝ) * 0 - 2 * ((0:ℝ) + 1)‖ ≤ (2:ℝ) * 0 + 0 + 1) := plan_counter

/-- P4AL-PLAN-FORM-FAILS -/
example : ¬ ∀ (f fh g gh b : ℝ → ℝ) (L ρp ρc ε : ℝ), 0 ≤ L → (∀ y y', ‖g y - g y'‖ ≤ L * ‖y - y'‖) → (∀ x, ‖f x - fh x‖ ≤ ρp) → (∀ y, ‖b y - y‖ ≤ ε) → (∀ y, ‖g y - gh y‖ ≤ ρc) → ∀ x, ‖g (f x) - gh (b (fh x))‖ ≤ L * ρp + ρc + ε :=
  plan_form_fails

/-- P4AL-SIDES-ATTAINED -/
example : ‖(2:ℝ) * 0 - 2 * ((0:ℝ) + 1)‖ = (2:ℝ) * (0 + 1) + 0 ∧ ‖(2:ℝ) * 0 - ((2:ℝ) * 0 + 1)‖ = (2:ℝ) * 0 + 0 + 1 :=
  sides_attained

end VerificationKernel.Mechanics.Recovered.BridgeResidual

#print axioms VerificationKernel.Mechanics.Recovered.BridgeResidual.output_bridge
#print axioms VerificationKernel.Mechanics.Recovered.BridgeResidual.input_bridge
#print axioms VerificationKernel.Mechanics.Recovered.BridgeResidual.planted_lip
#print axioms VerificationKernel.Mechanics.Recovered.BridgeResidual.planted_shift
#print axioms VerificationKernel.Mechanics.Recovered.BridgeResidual.plan_counter
#print axioms VerificationKernel.Mechanics.Recovered.BridgeResidual.plan_form_fails
#print axioms VerificationKernel.Mechanics.Recovered.BridgeResidual.input_bridge_toy
#print axioms VerificationKernel.Mechanics.Recovered.BridgeResidual.output_bridge_toy
#print axioms VerificationKernel.Mechanics.Recovered.BridgeResidual.sides_attained
