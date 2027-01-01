import VerificationKernel.Kernel.Witnesses.CubeActivation

/-! A finite query trace specifies exactly where changing a scalar activation
can change the two source runs. The trace preserves order and multiplicity. -/
namespace VerificationKernel.Kernel.CubeDemand

open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage
open VerificationKernel.Mechanics.Calibration.OrderedRoundingImagePublic

def nativeKeys (node : SourceNode) (x : WireBank) : List ℝ :=
  match node with
  | .sigmoid _ src n => (List.range n).map (x src)
  | _ => []

open Classical in
noncomputable def intervalKeys (node : SourceNode) (lo hi : WireBank) : List ℝ :=
  match node with
  | .sigmoid _ src n => if lo src = hi src then (List.range n).map (lo src) else []
  | _ => []

noncomputable def nativeTrace (P : NativeParams) : List SourceNode → WireBank → List ℝ
  | [], _ => []
  | n :: ns, x =>
      nativeKeys n x ++ nativeTrace P ns (Function.update x (n.writer P).dest ((n.writer P).eval x))

noncomputable def intervalTrace (P : NativeParams) : List SourceNode → WireBank → WireBank → List ℝ
  | [], _, _ => []
  | n :: ns, lo, hi =>
      let w := n.writer P
      let v := w.rule lo hi
      intervalKeys n lo hi ++ intervalTrace P ns (Function.update lo w.dest v.1) (Function.update hi w.dest v.2)

theorem dest_eq (P : NativeParams) (g : ℝ → ℝ) (n : SourceNode) :
    (n.writer {P with S := g}).dest = (n.writer P).dest := by cases n <;> rfl

theorem clipped_responses {n : ℕ} {v : WireStore} {f g : ℝ → ℝ}
    (h : ∀ k ∈ (List.range n).map v, f k = g k) :
    clipAt n (codOp f v) = clipAt n (codOp g v) := by
  funext e
  by_cases he : e < n
  · simpa [clipAt, codOp, he] using h (v e) (List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩)
  · simp [clipAt, he]

theorem eval_eq (P : NativeParams) (g : ℝ → ℝ) (n : SourceNode) (x : WireBank)
    (h : ∀ k ∈ nativeKeys n x, P.S k = g k) :
    (n.writer P).eval x = (n.writer {P with S := g}).eval x := by
  cases n <;> first | rfl | exact clipped_responses h

theorem rule_eq (P : NativeParams) (g : ℝ → ℝ) (n : SourceNode) (lo hi : WireBank)
    (h : ∀ k ∈ intervalKeys n lo hi, P.S k = g k) :
    (n.writer P).rule lo hi = (n.writer {P with S := g}).rule lo hi := by
  classical
  cases n <;> try rfl
  rename_i dest src len
  by_cases he : lo src = hi src
  · have h' : ∀ k ∈ (List.range len).map (lo src), P.S k = g k := by
      simpa only [intervalKeys, if_pos he] using h
    simp only [SourceNode.writer, unaryWriter, uRule, if_pos he, clipped_responses h']
  · simp [SourceNode.writer, unaryWriter, uRule, he]

/-- A successful finite lookup discharges all differences for that original, at every wire. -/
theorem native_congr (P : NativeParams) (g : ℝ → ℝ) (G : List SourceNode) (x : WireBank)
    (h : ∀ k ∈ nativeTrace P G x, P.S k = g k) :
    nativeRun (G.map (SourceNode.writer P)) x =
      nativeRun (G.map (SourceNode.writer {P with S := g})) x := by
  induction G generalizing x with
  | nil => rfl
  | cons n ns ih =>
    have one := eval_eq P g n x (fun k hk => h k (List.mem_append_left _ hk))
    have tail := ih (Function.update x (n.writer P).dest ((n.writer P).eval x))
      (fun k hk => h k (List.mem_append_right _ hk))
    simpa only [List.map_cons, nativeRun, dest_eq, ← one] using tail

/-- Finite lookups on point inputs of interval writers are sufficient for exact
agreement of *both* endpoint banks, including any later point-branch decisions. -/
theorem interval_congr (P : NativeParams) (g : ℝ → ℝ) (G : List SourceNode) (lo hi : WireBank)
    (h : ∀ k ∈ intervalTrace P G lo hi, P.S k = g k) :
    intervalRun (G.map (SourceNode.writer P)) lo hi =
      intervalRun (G.map (SourceNode.writer {P with S := g})) lo hi := by
  induction G generalizing lo hi with
  | nil => rfl
  | cons n ns ih =>
    have one := rule_eq P g n lo hi (fun k hk => h k (List.mem_append_left _ hk))
    have tail := ih (Function.update lo (n.writer P).dest ((n.writer P).rule lo hi).1)
      (Function.update hi (n.writer P).dest ((n.writer P).rule lo hi).2)
      (fun k hk => h k (List.mem_append_right _ hk))
    simpa only [List.map_cons, intervalRun, dest_eq, ← one] using tail

/-- A point activation has an observable return even when no subsequent writer reads it. -/
theorem point_separates (P : NativeParams) (a b z : ℝ) (hab : a ≠ b) :
    let bank : WireBank := fun _ _ => z
    intervalRun [(SourceNode.sigmoid 1 0 1).writer {P with S := fun _ => a}] bank bank ≠
      intervalRun [(SourceNode.sigmoid 1 0 1).writer {P with S := fun _ => b}] bank bank := by
  intro bank eq
  have hv := congrArg (fun t : WireBank × WireBank => t.1 1 0) eq
  exact hab (by simpa [intervalRun, SourceNode.writer, unaryWriter, uRule, clipAt, codOp] using hv)

end VerificationKernel.Kernel.CubeDemand
