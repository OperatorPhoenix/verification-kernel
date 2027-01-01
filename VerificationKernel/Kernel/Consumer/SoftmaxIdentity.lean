import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Pure-Mathlib softmax-share identities promoted from the Looped Lens clean-room line
(D3 C8a approval): `multiplicity_softmax_share` (from `Multiplicity.lean`) and its `m = 1`
corollary `singleton_real_key_mass` (from `SingleSink.lean`). Zero field-tool assumptions. -/
namespace VerificationKernel.Mechanics.Recovered.SoftmaxShare

/-- Grouping `m > 0` equal old rows in one softmax leaves this exact share on the new row. -/
theorem multiplicity_softmax_share (s u m : ℝ) (hm : 0 < m) :
    Real.exp u / (m * Real.exp s + Real.exp u) = 1 / (1 + m * Real.exp (s - u)) := by
  rw [Real.exp_sub]
  have hu := Real.exp_pos u
  have hs := Real.exp_pos s
  field_simp
  ring

/-- A single real attention value competing with a learned zero-valued sink (`m = 1` corollary). -/
theorem singleton_real_key_mass (s b : ℝ) :
    Real.exp s / (Real.exp s + Real.exp b) = 1 / (1 + Real.exp (b - s)) := by
  simpa [add_comm, one_mul] using multiplicity_softmax_share b s 1 zero_lt_one

end VerificationKernel.Mechanics.Recovered.SoftmaxShare
