import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! The coupling block's exact second moment and the gauge of an edge term (Plan 3, PLAN_3R S-B.2 and S-B.4; lane P3F,
2026-11-22). Both are Mathlib instances, typed one-liners (the fourth prior-work pass, P3PASS4 item 13): the cyclic trace, and a
field identity. Neither was found in the kernel (P3PASS2 7b; P3PASS4 item 13: Matrix.trace, trace_mul_comm and frobenius over the
93 Lean files). -/

namespace VerificationKernel.Mechanics.Recovered.CouplingGauge

/-- **A coupling block's squared Frobenius norm through its two Grams** (P3R-COUPLING-FRO): for a read block `R` and a write
block `D`, `‖R D‖_F^2 = tr((D Dᵀ)(Rᵀ R))`, so the block's exact mean square `tr(G_D G_R)/(m1 m2)` needs only the two Gram
matrices (`Matrix.transpose_mul` and the cyclic trace, `Matrix.trace_mul_comm`). -/
theorem coupling_fro (m1 m2 d : ℕ) (R : Matrix (Fin m2) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m1) ℝ) :
    ((R * D) * (R * D).transpose).trace = ((D * D.transpose) * (R.transpose * R)).trace := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm R]
  simp only [Matrix.mul_assoc]

/-- The planted check's MUST-FAIL (PLAN_3R c1, "G_D twice does not tie"): the block's second moment is not the write Gram
squared. At one by one, `R = 2` and `D = 1` give 4 on the left and 1 on the right. -/
theorem coupling_fro_not_write_gram_twice : ¬ ∀ (R : Matrix (Fin 1) (Fin 1) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ),
    ((R * D) * (R * D).transpose).trace = ((D * D.transpose) * (D * D.transpose)).trace := by
  intro h
  have := h (fun _ _ => 2) (fun _ _ => 1)
  simp [Matrix.trace, Matrix.mul_apply] at this
  norm_num at this

/-- **An edge term is gauge invariant** (P3R-EDGE-TERM-GAUGE): under the gauge `(c u, c⁻¹ d)` of a gated unit, a read-side
coefficient `c a` times a write-side term `(c⁻¹ d) r` is unchanged (`field_simp`). Its vector form is Plan 2's staged
`EditGauge.gauge_write` (claude/neon-plan2, Decisions/EditGauge.lean). -/
theorem edge_term_gauge (c a d r : ℝ) (hc : c ≠ 0) : (c * a) * ((c⁻¹ * d) * r) = a * (d * r) := by
  field_simp

/-- Without the inverse on the write side the term moves: `c = 2`, `a = d = r = 1`. -/
theorem edge_term_not_one_sided : ¬ ∀ c a d r : ℝ, c ≠ 0 → (c * a) * (d * r) = a * (d * r) := by
  intro h
  have := h 2 1 1 1 two_ne_zero
  norm_num at this

/-- A closed instance (class toy) of the gauge at `c = 2`. -/
theorem edge_term_gauge_toy : ((2 : ℝ) * 3) * ((2⁻¹ * 5) * 7) = 3 * (5 * 7) := edge_term_gauge 2 3 5 7 two_ne_zero

/-! The collided statements (plan3f/statements.json), each the theorem above. -/

/-- P3R-COUPLING-FRO -/
example (m1 m2 d : ℕ) (R : Matrix (Fin m2) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m1) ℝ) : ((R * D) * (R * D).transpose).trace = ((D * D.transpose) * (R.transpose * R)).trace :=
  coupling_fro m1 m2 d R D

/-- P3R-EDGE-TERM-GAUGE -/
example (c a d r : ℝ) (hc : c ≠ 0) : (c * a) * ((c⁻¹ * d) * r) = a * (d * r) :=
  edge_term_gauge c a d r hc

end VerificationKernel.Mechanics.Recovered.CouplingGauge

#print axioms VerificationKernel.Mechanics.Recovered.CouplingGauge.coupling_fro
#print axioms VerificationKernel.Mechanics.Recovered.CouplingGauge.coupling_fro_not_write_gram_twice
#print axioms VerificationKernel.Mechanics.Recovered.CouplingGauge.edge_term_gauge
#print axioms VerificationKernel.Mechanics.Recovered.CouplingGauge.edge_term_not_one_sided
#print axioms VerificationKernel.Mechanics.Recovered.CouplingGauge.edge_term_gauge_toy
