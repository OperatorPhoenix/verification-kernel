import VerificationKernel.Kernel.Numerics.Binary32Rank
import VerificationKernel.Kernel.Witnesses.CubeActivation

/-! Substitute a concrete finite binary32 real projection into the existing
learned source induction. The native calls supplying the exponential and
the required numerical source shapes and finite guards remain source obligations. -/
namespace VerificationKernel.Kernel.Binary32.Source

open scoped NNReal
open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage
open VerificationKernel.Mechanics.Calibration.OrderedRoundingImagePublic

/-- The exponential action takes the *negated* sigmoid operand. A returned
positive infinity is represented by none. The 79-wire chain never reads the tanh action. -/
noncomputable def params (exp32 : ℝ → Option ℝ≥0) (tanh32 : ℝ → ℝ)
    (weights divisors : ℕ → WireStore) : NativeParams where
  R := project
  S := fun x => sigmoidAfterExp (exp32 (-x))
  T := tanh32
  θ := weights
  den := divisors

/-- The nonnegative binary32 numerical encodings from zero through one inclusive.
Signed zero has one numerical representative in the enclosure's real stores. -/
abbrev CubeWord := Fin 0x3f800001

noncomputable def cubeValue (w : CubeWord) : ℝ :=
  realValue (false,⟨w.val, lt_trans w.isLt (by decide)⟩)

theorem cubeValue_mem (w : CubeWord) : 0 ≤ cubeValue w ∧ cubeValue w ≤ 1 := by
  refine ⟨positive_value_nonneg _, ?_⟩
  rw [← realValue_oneWord]
  exact positive_value_strict.monotone (show w.val ≤ 0x3f800000 from Nat.le_of_lt_succ w.isLt)

/-- Put 7,168 genuine word values into s0019 and zero every other initial
address, precisely the bank the cube induction brackets. -/
noncomputable def inputBank (v : Fin 7168 → CubeWord) : WireBank := fun r e =>
  if h : r = 19 ∧ e < 7168 then cubeValue (v ⟨e,h.2⟩) else 0

theorem inputBank_bracketed (v : Fin 7168 → CubeWord) :
    ∀ r, Bracketed (cubeLo r) (inputBank v r) (cubeHi r) := by
  intro r e
  by_cases h : r = 19 ∧ e < 7168
  · simpa [inputBank, cubeLo, cubeHi, h] using cubeValue_mem (v ⟨e,h.2⟩)
  · simp [inputBank, cubeLo, cubeHi, h]

end VerificationKernel.Kernel.Binary32.Source
