import VerificationKernel.Kernel.Consumer.NativeRegion.RoundingImageProgram

/-! Elementwise monotone/antitone wire operations, batch normalization, and full-source interval soundness. -/

section
namespace VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-- An elementwise unary map from a scalar map per element. -/
def elemOp (f : ℕ → ℝ → ℝ) (v : WireStore) : WireStore := fun e => f e (v e)

theorem elemOp_dir (f : ℕ → ℝ → ℝ) (hf : ∀ e, Monotone (f e) ∨ Antitone (f e)) :
    ∀ e, (∀ v w, StoreLE v w → elemOp f v e ≤ elemOp f w e) ∨
      (∀ v w, StoreLE v w → elemOp f w e ≤ elemOp f v e) := by
  intro e
  rcases hf e with m | m
  · exact Or.inl fun _ _ h => m (h e)
  · exact Or.inr fun _ _ h => m (h e)

theorem mono_or_anti_mul (c : ℝ) : Monotone (fun u : ℝ => u * c) ∨ Antitone (fun u : ℝ => u * c) := by
  rcases le_total 0 c with hc | hc
  · exact Or.inl fun _ _ h => mul_le_mul_of_nonneg_right h hc
  · exact Or.inr fun _ _ h => mul_le_mul_of_nonpos_right h hc

theorem mono_or_anti_div (d : ℝ) : Monotone (fun u : ℝ => u / d) ∨ Antitone (fun u : ℝ => u / d) := by
  rcases mono_or_anti_mul d⁻¹ with m | m
  · exact Or.inl fun _ _ h => by simpa only [div_eq_mul_inv] using m h
  · exact Or.inr fun _ _ h => by simpa only [div_eq_mul_inv] using m h

/-- The source's evaluation normalization at one element: subtract the mean, divide by the stored divisor, scale, shift,
each step rounded. -/
noncomputable def bnScalar (R : ℝ → ℝ) (μ d γ β : ℝ) (u : ℝ) : ℝ := R (R (R (R (u - μ) / d) * γ) + β)

/-- A normalization element is monotone or antitone in its input, by the signs of its divisor and its scale. -/
theorem bnScalar_dir (R : ℝ → ℝ) (hR : Monotone R) (μ d γ β : ℝ) :
    Monotone (bnScalar R μ d γ β) ∨ Antitone (bnScalar R μ d γ β) := by
  have h1 : Monotone (fun u => R (u - μ)) := fun _ _ h => hR (sub_le_sub_right h μ)
  have hpost : ∀ g : ℝ → ℝ, Monotone g → Monotone (fun u => R (g u + β)) :=
    fun _ hg _ _ h => hR (add_le_add (hg h) le_rfl)
  have hpostA : ∀ g : ℝ → ℝ, Antitone g → Antitone (fun u => R (g u + β)) :=
    fun _ hg _ _ h => hR (add_le_add (hg h) le_rfl)
  rcases mono_or_anti_div d with md | md <;> rcases mono_or_anti_mul γ with mg | mg
  · exact Or.inl (hpost _ fun _ _ h => hR (mg (hR (md (h1 h)))))
  · exact Or.inr (hpostA _ fun _ _ h => hR (mg (hR (md (h1 h)))))
  · exact Or.inr (hpostA _ fun _ _ h => hR (mg (hR (md (h1 h)))))
  · exact Or.inl (hpost _ fun _ _ h => hR (mg (hR (md (h1 h)))))

/-- The source's rectifier. -/
def reluOp (v : WireStore) : WireStore := fun e => max (v e) 0
/-- A copy (reshape, slice): element `e` is the operand's element `off + e`. -/
def copyOp (off : ℕ) (v : WireStore) : WireStore := fun e => v (off + e)
/-- A gather by an index table. -/
def gatherOp (idx : List ℕ) (v : WireStore) : WireStore := fun e => v (idx.getD e 0)
/-- The spatial mean: an ordered rounded sum of `n` elements, then the rounded division by `n`. -/
noncomputable def meanOp (R : ℝ → ℝ) (n : ℕ) (v : WireStore) : WireStore :=
  fun c => R (roundedSum R 0 ((List.range n).map fun i => v (c * n + i)) / n)
/-- The rounded add. -/
def addOp (R : ℝ → ℝ) (v w : WireStore) : WireStore := fun e => R (v e + w e)
/-- The rounded add of a per-channel operand. -/
def baddOp (R : ℝ → ℝ) (hw : ℕ) (v w : WireStore) : WireStore := fun e => R (v e + w (e / hw))

theorem relu_sound : USound reluOp (uEnd reluOp) :=
  uEnd_sound _ fun e => Or.inl fun _ _ h => max_le_max (h e) le_rfl

theorem copy_sound (off : ℕ) : USound (copyOp off) (uEnd (copyOp off)) :=
  uEnd_sound _ fun e => Or.inl fun _ _ h => h (off + e)

theorem gather_sound (idx : List ℕ) : USound (gatherOp idx) (uEnd (gatherOp idx)) :=
  uEnd_sound _ fun _ => Or.inl fun _ _ h => h _

theorem mean_sound (R : ℝ → ℝ) (hR : Monotone R) (n : ℕ) : USound (meanOp R n) (uEnd (meanOp R n)) := by
  refine uEnd_sound _ fun _ => Or.inl fun _ _ h => hR ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  refine rounded_sum_mono R hR ?_ le_rfl
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun _ _ => h _

theorem bn_sound (R : ℝ → ℝ) (hR : Monotone R) (μ d γ β : ℕ → ℝ) (hw : ℕ) :
    USound (elemOp fun e => bnScalar R (μ (e / hw)) (d (e / hw)) (γ (e / hw)) (β (e / hw)))
      (uEnd (elemOp fun e => bnScalar R (μ (e / hw)) (d (e / hw)) (γ (e / hw)) (β (e / hw)))) :=
  uEnd_sound _ (elemOp_dir _ fun _ => bnScalar_dir R hR _ _ _ _)

theorem add_sound (R : ℝ → ℝ) (hR : Monotone R) : BSound (addOp R) (bEnd (addOp R)) :=
  bEnd_sound _ fun e _ _ _ _ h h' => hR (add_le_add (h e) (h' e))

theorem badd_sound (R : ℝ → ℝ) (hR : Monotone R) (hw : ℕ) : BSound (baddOp R hw) (bEnd (baddOp R hw)) :=
  bEnd_sound _ fun e _ _ _ _ h h' => hR (add_le_add (h e) (h' (e / hw)))

/-- A convolution's taps at output element `e = (o, y, x)` of an `h × w` plane, in the source's order: channel, kernel
row, kernel column, each the weight `W[o, c, r, s]` and the padded operand (zero outside the plane). -/
def convTaps (ci h w k : ℕ) (W : WireStore) (e : ℕ) : List (ℝ × Option ℕ) :=
  (List.range ci).flatMap fun c => (List.range k).flatMap fun r => (List.range k).map fun s =>
    (W ((((e / (h * w)) * ci + c) * k + r) * k + s),
      if k / 2 ≤ e % (h * w) / w + r ∧ e % (h * w) / w + r < h + k / 2 ∧ k / 2 ≤ e % w + s ∧ e % w + s < w + k / 2
      then some ((c * h + (e % (h * w) / w + r - k / 2)) * w + (e % w + s - k / 2)) else none)

/-- A linear map's taps at output element `e = (row, j)`: the columns in order, each `W[j, i]` and `x[row, i]`. -/
def linTaps (cols out : ℕ) (W : WireStore) (e : ℕ) : List (ℝ × Option ℕ) :=
  (List.range cols).map fun i => (W ((e % out) * cols + i), some ((e / out) * cols + i))

/-- One source node as data: its kind, the wires it writes and reads, its extent attributes and its parameter tensors
(the source's normalization reads its mean, scale and shift; its stored divisor is `NativeParams.den`). -/
inductive SourceNode
  | conv (dest src ci co h w k wt : ℕ) (bias : Option ℕ)
  | linear (dest src rows cols out wt bias : ℕ)
  | bn (dest src c hw mu gamma beta : ℕ)
  | relu (dest src n : ℕ)
  | copy (dest src n off : ℕ)
  | gather (dest src : ℕ) (idx : List ℕ)
  | mean (dest src c n : ℕ)
  | sigmoid (dest src n : ℕ)
  | tanh (dest src n : ℕ)
  | add (dest a b n : ℕ)
  | badd (dest a b c hw : ℕ)
  | bmul (dest a b c hw : ℕ)

/-- The premises' objects: the rounding, the native sigmoid and tanh kernels, the parameter tensors (flat), and each
normalization's stored divisor by channel. -/
structure NativeParams where
  R : ℝ → ℝ
  S : ℝ → ℝ
  T : ℝ → ℝ
  θ : ℕ → WireStore
  den : ℕ → WireStore

/-- Admissibility premises for native parameters: the rounding is monotone, the native sigmoid returns in `[0, 1]`, and the native tanh returns in `[-1, 1]` at every argument. -/
structure NativeParams.Admitted (P : NativeParams) : Prop where
  round : Monotone P.R
  sig : ∀ t, 0 ≤ P.S t ∧ P.S t ≤ 1
  tanh : ∀ t, -1 ≤ P.T t ∧ P.T t ≤ 1

/-- The writer a node is, with the owner's interval rule for its kind. -/
noncomputable def SourceNode.writer (P : NativeParams) : SourceNode → IntervalWriter
  | .conv dest src ci co h w k wt bias =>
      unaryWriter dest src (co * h * w)
        (accOp P.R (convTaps ci h w k (P.θ wt)) fun e => bias.map fun b => P.θ b (e / (h * w)))
        (accRule P.R (convTaps ci h w k (P.θ wt)) fun e => bias.map fun b => P.θ b (e / (h * w)))
  | .linear dest src rows cols out wt bias =>
      unaryWriter dest src (rows * out) (accOp P.R (linTaps cols out (P.θ wt)) fun e => some (P.θ bias (e % out)))
        (accRule P.R (linTaps cols out (P.θ wt)) fun e => some (P.θ bias (e % out)))
  | .bn dest src c hw mu gamma beta =>
      unaryWriter dest src (c * hw)
        (elemOp fun e => bnScalar P.R (P.θ mu (e / hw)) (P.den dest (e / hw)) (P.θ gamma (e / hw)) (P.θ beta (e / hw)))
        (uEnd (elemOp fun e => bnScalar P.R (P.θ mu (e / hw)) (P.den dest (e / hw)) (P.θ gamma (e / hw))
          (P.θ beta (e / hw))))
  | .relu dest src n => unaryWriter dest src n reluOp (uEnd reluOp)
  | .copy dest src n off => unaryWriter dest src n (copyOp off) (uEnd (copyOp off))
  | .gather dest src idx => unaryWriter dest src idx.length (gatherOp idx) (uEnd (gatherOp idx))
  | .mean dest src c n => unaryWriter dest src c (meanOp P.R n) (uEnd (meanOp P.R n))
  | .sigmoid dest src n => unaryWriter dest src n (codOp P.S) (codRule 0 1)
  | .tanh dest src n => unaryWriter dest src n (codOp P.T) (codRule (-1) 1)
  | .add dest a b n => binaryWriter dest a b n (addOp P.R) (bEnd (addOp P.R))
  | .badd dest a b c hw => binaryWriter dest a b (c * hw) (baddOp P.R hw) (bEnd (baddOp P.R hw))
  | .bmul dest a b c hw => binaryWriter dest a b (c * hw) (mulOp P.R fun e => e / hw) (mulRule P.R fun e => e / hw)

/-- **Every kind's rule is sound** under the premises. -/
theorem SourceNode.writer_sound (P : NativeParams) (hP : P.Admitted) (s : SourceNode) : (s.writer P).Sound := by
  cases s <;> dsimp only [SourceNode.writer]
  · exact unaryWriter_sound _ _ _ _ _ (acc_sound _ hP.round _ _)
  · exact unaryWriter_sound _ _ _ _ _ (acc_sound _ hP.round _ _)
  · exact unaryWriter_sound _ _ _ _ _ (bn_sound _ hP.round _ _ _ _ _)
  · exact unaryWriter_sound _ _ _ _ _ relu_sound
  · exact unaryWriter_sound _ _ _ _ _ (copy_sound _)
  · exact unaryWriter_sound _ _ _ _ _ (gather_sound _)
  · exact unaryWriter_sound _ _ _ _ _ (mean_sound _ hP.round _)
  · exact unaryWriter_sound _ _ _ _ _ (cod_sound _ _ _ hP.sig)
  · exact unaryWriter_sound _ _ _ _ _ (cod_sound _ _ _ hP.tanh)
  · exact binaryWriter_sound _ _ _ _ _ _ (add_sound _ hP.round)
  · exact binaryWriter_sound _ _ _ _ _ _ (badd_sound _ hP.round _)
  · exact binaryWriter_sound _ _ _ _ _ _ (mul_sound _ hP.round _)

/-- **The interval program encloses every source of these kinds**: under the premises, from any start bracketed at every
wire, every realized store of the source's run lies in the interval run's enclosure, at every wire. -/
theorem source_enclosure (P : NativeParams) (hP : P.Admitted) (G : List SourceNode) (lo x hi : WireBank)
    (h : ∀ r, Bracketed (lo r) (x r) (hi r)) :
    ∀ r, Bracketed ((intervalRun (G.map (SourceNode.writer P)) lo hi).1 r) (nativeRun (G.map (SourceNode.writer P)) x r)
      ((intervalRun (G.map (SourceNode.writer P)) lo hi).2 r) :=
  run_enclosure _ (fun w hw => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hw
    exact SourceNode.writer_sound P hP s) lo x hi h

/-- **An outward widening keeps a writer's rule sound.** -/
theorem IntervalWriter.sound_widen (w : IntervalWriter) (hw : w.Sound) (rule' : WireBank → WireBank → WireStore × WireStore)
    (hwide : ∀ lo hi e, (rule' lo hi).1 e ≤ (w.rule lo hi).1 e ∧ (w.rule lo hi).2 e ≤ (rule' lo hi).2 e) :
    ({ w with rule := rule' } : IntervalWriter).Sound := by
  intro lo x hi hr e
  have h := hw lo x hi hr e
  exact ⟨(hwide lo hi e).1.trans h.1, h.2.trans (hwide lo hi e).2⟩

/-- The ideal writer of a source node: identical to the native rules except that a sigmoid is enclosed by its exact endpoints because the exact sigmoid is monotone increasing. -/
noncomputable def SourceNode.idealWriter (P : NativeParams) : SourceNode → IntervalWriter
  | .sigmoid dest src n => unaryWriter dest src n (codOp P.S) (uEnd (codOp P.S))
  | s => s.writer P

theorem SourceNode.idealWriter_sound (P : NativeParams) (hP : P.Admitted) (hS : Monotone P.S) (s : SourceNode) :
    (s.idealWriter P).Sound := by
  cases s
  case sigmoid dest src n =>
    exact unaryWriter_sound _ _ _ _ _ (uEnd_sound _ fun e => Or.inl fun _ _ h => hS (h e))
  all_goals exact SourceNode.writer_sound P hP _

/-- The exact sigmoid. -/
noncomputable def idealSigmoid (t : ℝ) : ℝ := 1 / (1 + Real.exp (-t))

theorem idealSigmoid_mono : Monotone idealSigmoid := by
  intro a b h
  unfold idealSigmoid
  have ea : 0 < Real.exp (-a) := Real.exp_pos _
  have eb : 0 < Real.exp (-b) := Real.exp_pos _
  have hab : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (neg_le_neg h)
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem idealSigmoid_bounds (t : ℝ) : 0 ≤ idealSigmoid t ∧ idealSigmoid t ≤ 1 := by
  unfold idealSigmoid
  have e := Real.exp_pos (-t)
  constructor
  · positivity
  · rw [div_le_one (by linarith)]
    linarith

/-- **The ideal function's parameters:** identity rounding, exact sigmoid and tanh, parameter tensors, and each normalization's exact divisor. -/
noncomputable def idealParams (θ den : ℕ → WireStore) : NativeParams := ⟨id, idealSigmoid, Real.tanh, θ, den⟩

/-- The ideal parameters meet the premises, with no premise left: CLOSED. -/
theorem idealParams_admitted (θ den : ℕ → WireStore) : (idealParams θ den).Admitted :=
  ⟨monotone_id, idealSigmoid_bounds, fun t => ⟨(Real.neg_one_lt_tanh t).le, (Real.tanh_lt_one t).le⟩⟩

/-- **Interval enclosure of the ideal by structural induction over the source:** every ideal store from an original in a box lies in the exact endpoint program's enclosure, and any outward-containing interval rule encloses every ideal store as well. -/
theorem ideal_enclosure (θ den : ℕ → WireStore) (G : List SourceNode) (lo x hi : WireBank)
    (h : ∀ r, Bracketed (lo r) (x r) (hi r)) :
    ∀ r, Bracketed ((intervalRun (G.map (SourceNode.idealWriter (idealParams θ den))) lo hi).1 r)
      (nativeRun (G.map (SourceNode.idealWriter (idealParams θ den))) x r)
      ((intervalRun (G.map (SourceNode.idealWriter (idealParams θ den))) lo hi).2 r) :=
  run_enclosure _ (fun w hw => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hw
    exact SourceNode.idealWriter_sound _ (idealParams_admitted θ den) idealSigmoid_mono s) lo x hi h

/-- The owner's form: each node's owner rule `O s` contains the exact rule; then the ideal run's every store lies in the
owner's run's enclosure. -/
theorem ideal_owner_enclosure (θ den : ℕ → WireStore) (G : List SourceNode)
    (O : SourceNode → WireBank → WireBank → WireStore × WireStore)
    (hO : ∀ s ∈ G, ∀ lo hi e, (O s lo hi).1 e ≤ ((s.idealWriter (idealParams θ den)).rule lo hi).1 e ∧
      ((s.idealWriter (idealParams θ den)).rule lo hi).2 e ≤ (O s lo hi).2 e)
    (lo x hi : WireBank) (h : ∀ r, Bracketed (lo r) (x r) (hi r)) :
    ∀ r, Bracketed ((intervalRun (G.map fun s => { s.idealWriter (idealParams θ den) with rule := O s }) lo hi).1 r)
      (nativeRun (G.map fun s => { s.idealWriter (idealParams θ den) with rule := O s }) x r)
      ((intervalRun (G.map fun s => { s.idealWriter (idealParams θ den) with rule := O s }) lo hi).2 r) :=
  run_enclosure _ (fun w hw => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
    exact IntervalWriter.sound_widen _ (SourceNode.idealWriter_sound _ (idealParams_admitted θ den) idealSigmoid_mono s)
      (O s) (hO s hs)) lo x hi h

/-- **The graph as a chain of stages:** stage `k` of a writer list writes its `k`-th writer's store into the bank; past the end of the list a stage is the identity. -/
noncomputable def writerStage (W : List IntervalWriter) (k : ℕ) (x : WireBank) : WireBank :=
  match W[k]? with
  | some w => Function.update x w.dest (w.eval x)
  | none => x

theorem stageRun_shift {β : Type*} (f : ℕ → β → β) (n : ℕ) (y : β) :
    stageRun f 1 n y = stageRun (fun k => f (k + 1)) 0 n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show f (1 + n) (stageRun f 1 n y) = f (0 + n + 1) (stageRun (fun k => f (k + 1)) 0 n y)
      rw [ih, show 1 + n = 0 + n + 1 by omega]

/-- The source's run is the flow of its stages, writer by writer. -/
theorem nativeRun_eq_flow : ∀ (W : List IntervalWriter) (x : WireBank),
    nativeRun W x = flow (writerStage W) W.length 0 x
  | [], x => by simp [nativeRun, flow, stageRun]
  | w :: ws, x => by
      rw [nativeRun, nativeRun_eq_flow ws]
      show flow (writerStage ws) ws.length 0 _ = stageRun (writerStage (w :: ws)) 0 (ws.length + 1 - 0) x
      rw [Nat.sub_zero, stageRun_succ_right, stageRun_shift]
      simp only [flow, Nat.sub_zero]
      rfl

/-- **Deviation between ideal and realized source runs:** for an ideal and a realized writer list of equal length, the deviation flow about the ideal run from `x` started at `d` equals the realized run from `x + d` minus the ideal run from `x`. -/
theorem graph_deviation (WI WR : List IntervalWriter) (hlen : WR.length = WI.length) (x d : WireBank) :
    flow (devFrom (writerStage WI) (writerStage WR) x) WI.length 0 d = nativeRun WR (x + d) - nativeRun WI x := by
  rw [devFrom_flow, nativeRun_eq_flow, nativeRun_eq_flow, hlen]

/-- **The shared-control return is one monotone function of a site's operands.** -/
theorem shared_return_monotone (R : ℝ → ℝ) (hR : Monotone R) {g : ℝ} (hg : 0 ≤ g) (o : ℝ) {x x' p p' : ℝ}
    (hx : x ≤ x') (hp : p ≤ p') :
    max (R (x + R (R (p * g) + o))) 0 ≤ max (R (x' + R (R (p' * g) + o))) 0 :=
  max_le_max (hR (add_le_add hx (hR (add_le_add (hR (mul_le_mul_of_nonneg_right hp hg)) le_rfl)))) le_rfl

/-- The per-site reading admits what the shared one refuses: two sites with ordered operands and reversed returns are each reached by their own offset under identity rounding and unit gain, whereas no single offset reaches both. -/
theorem per_site_admits_shared_refuses :
    (∃ o₁ : ℝ, max (id (1 + id (id (1 * 1) + o₁))) 0 = (3 : ℝ)) ∧
      (∃ o₂ : ℝ, max (id (2 + id (id (2 * 1) + o₂))) 0 = (1 : ℝ)) ∧
      ¬ ∃ o : ℝ, max (id (1 + id (id (1 * 1) + o))) 0 = (3 : ℝ) ∧ max (id (2 + id (id (2 * 1) + o))) 0 = (1 : ℝ) := by
  refine ⟨⟨1, by norm_num⟩, ⟨-3, by norm_num⟩, ?_⟩
  rintro ⟨o, h₁, h₂⟩
  have := shared_return_monotone id monotone_id zero_le_one o (show (1 : ℝ) ≤ 2 by norm_num)
    (show (1 : ℝ) ≤ 2 by norm_num)
  rw [h₁, h₂] at this
  norm_num at this

end VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

end
