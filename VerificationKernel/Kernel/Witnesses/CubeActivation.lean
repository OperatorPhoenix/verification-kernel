import VerificationKernel.Kernel.Witnesses.NativeReads

/-! Specialize numerical obligations to the writers in the actual cube chain. -/
namespace VerificationKernel.Kernel.CubeActivation

open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage
open VerificationKernel.Mechanics.Calibration.OrderedRoundingImagePublic

def usesTanh : SourceNode → Bool
  | .tanh .. => true
  | _ => false

theorem writer_tanh_irrelevant (P : NativeParams) (f : ℝ → ℝ) (n : SourceNode)
    (hn : usesTanh n = false) :
    n.writer {P with T := f} = n.writer P := by
  cases n <;> first | rfl | contradiction

theorem writers_tanh_irrelevant (P : NativeParams) (f : ℝ → ℝ) (G : List SourceNode)
    (h : G.all (fun n => !usesTanh n) = true) :
    G.map (SourceNode.writer {P with T := f}) = G.map (SourceNode.writer P) := by
  apply List.map_congr_left
  intro n hn
  exact writer_tanh_irrelevant P f n (by simpa using List.all_eq_true.mp h n hn)

/-- Adding even one genuinely consulted tanh breaks the same argument. On
a nonpoint source interval, an unconstrained return of two exceeds its rail. -/
theorem added_tanh_can_escape :
    let lower : WireStore := fun _ => 0
    let upper : WireStore := fun _ => 1
    let op := codOp (fun _ => 2)
    let bounds := uRule 1 op (codRule (-1) 1) lower upper
    ¬ Bracketed bounds.1 (clipAt 1 (op lower)) bounds.2 := by
  intro lower upper op bounds hb
  have hu := (hb 0).2
  have hne : lower ≠ upper := by
    intro he
    have hp := congrFun he 0
    norm_num [lower, upper] at hp
  norm_num [bounds, uRule, hne, op, codRule, codOp, clipAt] at hu

end VerificationKernel.Kernel.CubeActivation
