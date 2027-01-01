import VerificationKernel.Kernel.Consumer.NativeRegion
import VerificationKernel.Kernel.Witnesses.CubeVectorActivation

/-!
# Stage Chain

A concrete run through ordered stages stays inside an abstract run of elements, each element re-encoded
after its stage. The interval program, the coupled-vector range program and the source-order pass are
instances; a state contained in an element inherits every later element without re-running.
-/

section

/-! The unified root of a staged enclosure (R2A, Plan 2 Part B item 1; the unified root R5). A chain is a
concrete stage map, an abstract stage map, a membership of concrete states in abstract elements and a
re-encoding of each element after its stage, each stage sound for the membership. Membership is the only
order used: an element contains another when it admits every state the other admits. The abstract run is an
outer bound of the realized image and need not be it (`widen_not_image`). -/
namespace VerificationKernel.Mechanics.Recovered

universe u v

/-- **A stage chain**: stage `k` carries a concrete state in `S k` to `S (k + 1)` and an abstract element
in `E k` to `E (k + 1)`, the element then re-encoded in `E (k + 1)` (widened, rounded outward or forgotten
in part). Both stage maps are sound for the membership. -/
structure StageChain (S : ℕ → Type u) (E : ℕ → Type v) where
  /-- The concrete stage maps. -/
  step : ∀ k, S k → S (k + 1)
  /-- A concrete state lies in an abstract element. -/
  mem : ∀ k, S k → E k → Prop
  /-- The abstract stage maps. -/
  post : ∀ k, E k → E (k + 1)
  /-- The re-encoding of the element after each stage. -/
  reenc : ∀ k, E (k + 1) → E (k + 1)
  /-- A stage carries a member of an element into the element's post. -/
  step_sound : ∀ k x e, mem k x e → mem (k + 1) (step k x) (post k e)
  /-- The re-encoding loses no member. -/
  reenc_sound : ∀ k x e, mem (k + 1) x e → mem (k + 1) x (reenc k e)

namespace StageChain

variable {S : ℕ → Type u} {E : ℕ → Type v} (C : StageChain S E)

/-- The concrete run from a state at stage `0`. -/
def run (x0 : S 0) (n : ℕ) : S n := Nat.rec (motive := S) x0 C.step n

/-- The abstract run from an element at stage `0`: each stage's post, then its re-encoding. -/
def absRun (e0 : E 0) (n : ℕ) : E n :=
  Nat.rec (motive := E) e0 (fun k e => C.reenc k (C.post k e)) n

@[simp] theorem run_zero (x0 : S 0) : C.run x0 0 = x0 := rfl

@[simp] theorem run_succ (x0 : S 0) (n : ℕ) : C.run x0 (n + 1) = C.step n (C.run x0 n) := rfl

@[simp] theorem absRun_zero (e0 : E 0) : C.absRun e0 0 = e0 := rfl

@[simp] theorem absRun_succ (e0 : E 0) (n : ℕ) :
    C.absRun e0 (n + 1) = C.reenc n (C.post n (C.absRun e0 n)) := rfl

/-- **The concrete run stays in the abstract run** (R2A-STAGE-CHAIN-RUN): a state the entering element
admits is admitted, at every stage, by the abstract run's element there. -/
theorem run_mem (x0 : S 0) (e0 : E 0) (h0 : C.mem 0 x0 e0) (n : ℕ) :
    C.mem n (C.run x0 n) (C.absRun e0 n) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact C.reenc_sound n _ _ (C.step_sound n _ _ ih)

/-- The realized image at stage `n`: the stage-`n` states of the runs from the states the entering
element admits. -/
def image (e0 : E 0) (n : ℕ) (y : S n) : Prop := ∃ x0, C.mem 0 x0 e0 ∧ C.run x0 n = y

/-- **The abstract run is an outer bound of the realized image.** -/
theorem image_mem (e0 : E 0) (n : ℕ) (y : S n) (hy : C.image e0 n y) :
    C.mem n y (C.absRun e0 n) := by
  obtain ⟨x0, h0, rfl⟩ := hy
  exact C.run_mem x0 e0 h0 n

/-- The concrete run from a state entering at stage `k`. -/
def runFrom (k : ℕ) (x : S k) (m : ℕ) : S (k + m) :=
  Nat.rec (motive := fun m => S (k + m)) x (fun m y => C.step (k + m) y) m

/-- The abstract run from an element entering at stage `k`. -/
def absRunFrom (k : ℕ) (e : E k) (m : ℕ) : E (k + m) :=
  Nat.rec (motive := fun m => E (k + m)) e (fun m f => C.reenc (k + m) (C.post (k + m) f)) m

/-- The run from stage `k` of the run's own state there is the run. -/
theorem runFrom_run (x0 : S 0) (k m : ℕ) : C.runFrom k (C.run x0 k) m = C.run x0 (k + m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (C.step (k + m)) ih

/-- The abstract run from stage `k` of the abstract run's own element there is the abstract run. -/
theorem absRunFrom_absRun (e0 : E 0) (k m : ℕ) :
    C.absRunFrom k (C.absRun e0 k) m = C.absRun e0 (k + m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun f => C.reenc (k + m) (C.post (k + m) f)) ih

/-- **One stage's license transfers to a contained interface.** Where every state `e'` admits is admitted
by `e` (the containment the structure needs: of what the elements admit; no order on `E` and no monotone
post or re-encoding is asked), every state `e'` admits steps into `reenc k (post k e)`, and the post of
`e'` is never computed. -/
theorem license_transfer_step (k : ℕ) (e e' : E k) (hsub : ∀ y, C.mem k y e' → C.mem k y e)
    (x : S k) (hx : C.mem k x e') : C.mem (k + 1) (C.step k x) (C.reenc k (C.post k e)) :=
  C.reenc_sound k _ _ (C.step_sound k _ _ (hsub x hx))

/-- **The license transfers along the chain** (R2A): a state entering at stage `k` inside an interface `e'`
contained in `e` stays, at every later stage, inside the abstract run from `e`. -/
theorem license_transfer (k : ℕ) (e e' : E k) (hsub : ∀ y, C.mem k y e' → C.mem k y e)
    (x : S k) (hx : C.mem k x e') (m : ℕ) :
    C.mem (k + m) (C.runFrom k x m) (C.absRunFrom k e m) := by
  induction m with
  | zero => exact hsub x hx
  | succ m ih => exact C.reenc_sound (k + m) _ _ (C.step_sound (k + m) _ _ ih)

/-- **Without re-running**: a state entering at stage `k` inside an interface contained in the abstract
run's own element there stays inside the abstract run's elements already computed, at every later stage. -/
theorem license_transfer_run (e0 : E 0) (k : ℕ) (e' : E k)
    (hsub : ∀ y, C.mem k y e' → C.mem k y (C.absRun e0 k)) (x : S k) (hx : C.mem k x e') (m : ℕ) :
    C.mem (k + m) (C.runFrom k x m) (C.absRun e0 (k + m)) := by
  rw [← C.absRunFrom_absRun e0 k m]
  exact C.license_transfer k _ e' hsub x hx m

end StageChain

/-- The collided form of R2A-STAGE-CHAIN-RUN (its statement as `plan2_lean/statements.json` holds it): the
stage chain's fields unbundled and its two runs written as recursions. It is `StageChain.run_mem`. -/
theorem stage_chain_run (S E : ℕ → Type*) (step : ∀ k, S k → S (k + 1)) (mem : ∀ k, S k → E k → Prop)
    (post : ∀ k, E k → E (k + 1)) (reenc : ∀ k, E (k + 1) → E (k + 1))
    (hstep : ∀ k x e, mem k x e → mem (k + 1) (step k x) (post k e))
    (hreenc : ∀ k x e, mem (k + 1) x e → mem (k + 1) x (reenc k e)) (x0 : S 0) (e0 : E 0)
    (h0 : mem 0 x0 e0) (n : Nat) :
    mem n (Nat.rec x0 step n) (Nat.rec e0 (fun k e => reenc k (post k e)) n) :=
  (StageChain.mk step mem post reenc hstep hreenc).run_mem x0 e0 h0 n

namespace StageChain

/-! ### The outer row's counter-case: a re-encoding that strictly loses -/

/-- One stage on the integers that keeps its state, and its abstract element an integer interval kept
exactly by the post and widened by one on each side by the re-encoding. -/
def widen : StageChain (fun _ => ℤ) (fun _ => ℤ × ℤ) where
  step _ x := x
  mem _ x e := e.1 ≤ x ∧ x ≤ e.2
  post _ e := e
  reenc _ e := (e.1 - 1, e.2 + 1)
  step_sound _ _ _ h := h
  reenc_sound _ x e h := by
    obtain ⟨h1, h2⟩ := h
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- **The abstract run is strictly larger than the realized image** (the counter-case of the outer row):
from the point interval `[0, 0]` one stage realizes only `0`, its abstract element `[-1, 1]` admits `1`,
so not every state the abstract run admits is realized. -/
theorem widen_not_image :
    ¬ ∀ y, widen.mem 1 y (widen.absRun (0, 0) 1) → widen.image (0, 0) 1 y := by
  intro h
  obtain ⟨x0, ⟨h1, h2⟩, hx⟩ := h 1 (by simp [widen, absRun])
  have hx' : x0 = 1 := hx
  have h2' : x0 ≤ 0 := h2
  omega

/-- The strict loss stated whole: the realized image lies in the abstract run (`image_mem`), the
re-encoded element admits `1`, the exact post admits only the realized `0`, and `1` is not realized. -/
theorem widen_strict :
    (∀ y, widen.image (0, 0) 1 y → widen.mem 1 y (widen.absRun (0, 0) 1)) ∧
      widen.mem 1 1 (widen.absRun (0, 0) 1) ∧ ¬ widen.mem 1 1 (widen.post 0 (0, 0)) ∧
        ¬ widen.image (0, 0) 1 1 := by
  refine ⟨widen.image_mem (0, 0) 1, by simp [widen, absRun], by simp [widen], ?_⟩
  rintro ⟨x0, ⟨h1, h2⟩, hx⟩
  have hx' : x0 = 1 := hx
  have h2' : x0 ≤ 0 := h2
  omega

/-! ### A list of stages -/

section Lists

variable {α S E : Type*}

/-- The stage map of a list at stage `k`: its `k`-th entry applied, the identity past its end. -/
def listStage (L : List α) (f : α → S → S) (k : ℕ) (x : S) : S := (L[k]?).elim x (fun a => f a x)

theorem foldl_take_succ (L : List α) (f : α → S → S) (x : S) (n : ℕ) :
    (L.take (n + 1)).foldl (fun y a => f a y) x =
      listStage L f n ((L.take n).foldl (fun y a => f a y) x) := by
  rw [List.take_add_one, List.foldl_append]
  cases h : L[n]? <;> simp [listStage, h]

/-- **A list of stages as a chain**: entry `k` is stage `k`, sound for one membership; the re-encoding is
the identity. -/
def ofList (L : List α) (apply : α → S → S) (absApply : α → E → E) (mem : S → E → Prop)
    (sound : ∀ a ∈ L, ∀ x e, mem x e → mem (apply a x) (absApply a e)) :
    StageChain (fun _ => S) (fun _ => E) where
  step := listStage L apply
  mem _ := mem
  post := listStage L absApply
  reenc _ e := e
  step_sound k x e h := by
    cases hk : L[k]? with
    | none => simpa [listStage, hk] using h
    | some a => simpa [listStage, hk] using sound a (List.mem_of_getElem? hk) x e h
  reenc_sound _ _ _ h := h

variable (L : List α) (apply : α → S → S) (absApply : α → E → E) (mem : S → E → Prop)
  (sound : ∀ a ∈ L, ∀ x e, mem x e → mem (apply a x) (absApply a e))

/-- The list chain's run is the fold of its first `n` entries. -/
theorem ofList_run (x0 : S) (n : ℕ) :
    (ofList L apply absApply mem sound).run x0 n = (L.take n).foldl (fun y a => apply a y) x0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [run_succ, ih, foldl_take_succ]
      rfl

/-- The list chain's abstract run is the fold of its first `n` entries. -/
theorem ofList_absRun (e0 : E) (n : ℕ) :
    (ofList L apply absApply mem sound).absRun e0 n = (L.take n).foldl (fun f a => absApply a f) e0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [absRun_succ, ih, foldl_take_succ]
      rfl

end Lists

/-! ### The interval program -/

section Interval

open OrderedRoundingImage VerificationKernel.Mechanics.Calibration.OrderedRoundingImagePublic

theorem nativeRun_eq_foldl (W : List IntervalWriter) (x : WireBank) :
    nativeRun W x = W.foldl (fun y w => Function.update y w.dest (w.eval y)) x := by
  induction W generalizing x with
  | nil => rfl
  | cons w ws ih => exact ih _

theorem intervalRun_eq_foldl (W : List IntervalWriter) (lo hi : WireBank) :
    intervalRun W lo hi = W.foldl (fun e w =>
      (Function.update e.1 w.dest (w.rule e.1 e.2).1, Function.update e.2 w.dest (w.rule e.1 e.2).2))
      (lo, hi) := by
  induction W generalizing lo hi with
  | nil => rfl
  | cons w ws ih => exact ih _ _

/-- **The interval program as a stage chain** (R2A's first instance; the re-encoding is the identity).
Stage `k` is writer `k` of `W`; a bank is a member of a pair of endpoint banks when every wire is bracketed.
Each stage's soundness is the owner's induction at that one writer (`run_enclosure` on `[w]`). This is the
run of `intervalRun` (`Consumer/NativeRegion.lean`); the coupled-vector range program is `ofRangeRun`. -/
def ofIntervalRun (W : List IntervalWriter) (hW : ∀ w ∈ W, w.Sound) :
    StageChain (fun _ => WireBank) (fun _ => WireBank × WireBank) :=
  ofList W (fun w x => Function.update x w.dest (w.eval x))
    (fun w e => (Function.update e.1 w.dest (w.rule e.1 e.2).1, Function.update e.2 w.dest (w.rule e.1 e.2).2))
    (fun x e => ∀ r, Bracketed (e.1 r) (x r) (e.2 r))
    (fun w hw x e h => run_enclosure [w] (fun _ hv => (List.mem_singleton.1 hv) ▸ hW w hw) e.1 x e.2 h)

/-- At the end of the list the interval chain's two runs are the source's run and the owner's interval
program, so `run_mem` there is `run_enclosure`'s conclusion. -/
theorem ofIntervalRun_complete (W : List IntervalWriter) (hW : ∀ w ∈ W, w.Sound) (x lo hi : WireBank) :
    (ofIntervalRun W hW).run x W.length = nativeRun W x ∧
      (ofIntervalRun W hW).absRun (lo, hi) W.length = intervalRun W lo hi := by
  unfold ofIntervalRun
  rw [ofList_run, ofList_absRun, List.take_length, nativeRun_eq_foldl, intervalRun_eq_foldl]
  exact ⟨rfl, rfl⟩


end Interval

/-! ### The coupled-vector range program -/

section Range

open OrderedRoundingImage VerificationKernel.Kernel.CubeDemand

theorem vectorRun_eq_foldl (P : NativeParams) (a : VectorSigmoid) (G : List SourceNode) (x : WireBank) :
    vectorRun P a G x = G.foldl (fun y n => Function.update y (n.writer P).dest (vectorEval P a n y)) x := by
  induction G generalizing x with
  | nil => rfl
  | cons n ns ih => exact ih _

theorem rangeRun_eq_foldl (P : NativeParams) (G : List SourceNode) (lo hi : WireBank) :
    rangeRun P G lo hi = G.foldl (fun e n =>
      (Function.update e.1 (n.writer P).dest (rangeRule P n e.1 e.2).1,
        Function.update e.2 (n.writer P).dest (rangeRule P n e.1 e.2).2)) (lo, hi) := by
  induction G generalizing lo hi with
  | nil => rfl
  | cons n ns ih => exact ih _ _

/-- **The region-wide endpoint program as a stage chain** (R2A's second instance; the re-encoding is the
identity): stage `k` is source node `k` with the activation's full range at every sigmoid, sound by the
owner at that one node (`CubeDemand.range_enclosure` on `[n]`). -/
noncomputable def ofRangeRun (P : NativeParams) (hp : P.Admitted) (a : VectorSigmoid) (G : List SourceNode) :
    StageChain (fun _ => WireBank) (fun _ => WireBank × WireBank) :=
  ofList G (fun n x => Function.update x (n.writer P).dest (vectorEval P a n x))
    (fun n e => (Function.update e.1 (n.writer P).dest (rangeRule P n e.1 e.2).1,
      Function.update e.2 (n.writer P).dest (rangeRule P n e.1 e.2).2))
    (fun x e => ∀ r, Bracketed (e.1 r) (x r) (e.2 r))
    (fun n _ x e h => range_enclosure P hp a [n] e.1 x e.2 h)

/-- At the end of the list the range chain's two runs are the coupled run and the owner's range program. -/
theorem ofRangeRun_complete (P : NativeParams) (hp : P.Admitted) (a : VectorSigmoid) (G : List SourceNode)
    (x lo hi : WireBank) :
    (ofRangeRun P hp a G).run x G.length = vectorRun P a G x ∧
      (ofRangeRun P hp a G).absRun (lo, hi) G.length = rangeRun P G lo hi := by
  unfold ofRangeRun
  rw [ofList_run, ofList_absRun, List.take_length, vectorRun_eq_foldl, rangeRun_eq_foldl]
  exact ⟨rfl, rfl⟩

end Range

/-! ### The source-order pass -/

section Pass

open SoundBand

variable {α ι M : Type*} [AddCommGroup α]

/-- **The pass on a region as a stage chain** (R2A's third instance; the re-encoding is the identity).
The concrete stage maps are the pass's realized deviation stages and the abstract elements its bands.
The pass reads ONE word (the deviation from `0`), and its band premise is the rows fan over every earlier
charge (the section comment of `ChainPass`, its second read's limit (2)), not a one-step rule from a box to
a box; so the membership names the visited state and carries the earlier stages' injections within their
charges. With that history in the membership each stage is one use of the law at a point (`at_point`) and
of the two premises of `on_region`; `on_region`'s strong induction is this chain's `run_mem`. -/
def ofChainPass (P : ChainPass α ι M) (n : ℕ) (B c : ℕ → ι → ℝ)
    (hrow : ∀ k ≤ n, ∀ i ∈ P.C, ∀ j < k, ∀ y,
      P.pre k i (flow (fun k => P.ref k) k (j + 1) y) = ∑ l ∈ P.C, P.row k i j l * P.coord l y)
    (hB : ∀ k ≤ n, ∀ i ∈ P.C, P.bandOf c k i ≤ B k i)
    (hcharge : ∀ k < n, ∀ y, (∀ l ∈ P.C, |P.pre k l y| ≤ B k l) →
      ∀ i ∈ P.C, |P.coord i (P.ref k y - P.dev k y)| ≤ c k i) :
    StageChain (fun _ => α) (fun _ => ι → ℝ) where
  step := P.dev
  mem k y b := k ≤ n → y = flow P.dev k 0 0 ∧
    (∀ j < k, ∀ l ∈ P.C,
      |P.coord l (P.ref j (flow P.dev j 0 0) - P.dev j (flow P.dev j 0 0))| ≤ c j l) ∧
    ∀ i ∈ P.C, |P.pre k i y| ≤ b i
  post k _ := B (k + 1)
  reenc _ b := b
  step_sound k x e h := by
    intro hk1
    obtain ⟨rfl, hinj, -⟩ := h (by omega)
    have hk : k < n := by omega
    have hbox : ∀ l ∈ P.C, |P.pre k l (flow P.dev k 0 0)| ≤ B k l := fun l hl =>
      ((P.at_point k c (fun k' hk' => hrow k' (by omega)) hinj).2 k le_rfl l hl).trans (hB k hk.le l hl)
    have hinj' : ∀ j < k + 1, ∀ l ∈ P.C,
        |P.coord l (P.ref j (flow P.dev j 0 0) - P.dev j (flow P.dev j 0 0))| ≤ c j l := by
      intro j hj l hl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hinj j hj l hl
      · exact hcharge j hk _ hbox l hl
    have hflow : P.dev k (flow P.dev k 0 0) = flow P.dev (k + 1) 0 0 :=
      (flow_succ_left P.dev (Nat.zero_le k) 0).symm
    refine ⟨hflow, hinj', fun i hi => ?_⟩
    rw [hflow]
    exact ((P.at_point (k + 1) c (fun k' hk' => hrow k' (by omega)) hinj').2 (k + 1) le_rfl i hi).trans
      (hB (k + 1) hk1 i hi)
  reenc_sound _ _ _ h := h

variable (P : ChainPass α ι M) (n : ℕ) (B c : ℕ → ι → ℝ)
  (hrow : ∀ k ≤ n, ∀ i ∈ P.C, ∀ j < k, ∀ y,
    P.pre k i (flow (fun k => P.ref k) k (j + 1) y) = ∑ l ∈ P.C, P.row k i j l * P.coord l y)
  (hB : ∀ k ≤ n, ∀ i ∈ P.C, P.bandOf c k i ≤ B k i)
  (hcharge : ∀ k < n, ∀ y, (∀ l ∈ P.C, |P.pre k l y| ≤ B k l) →
    ∀ i ∈ P.C, |P.coord i (P.ref k y - P.dev k y)| ≤ c k i)

/-- The pass's chain enters at the zero deviation inside the first stage's bands. -/
theorem ofChainPass_start : (ofChainPass P n B c hrow hB hcharge).mem 0 0 (B 0) := by
  intro _
  refine ⟨(flow_self P.dev 0 0).symm, fun j hj => absurd hj (Nat.not_lt_zero j), fun i hi => ?_⟩
  have hb := hB 0 (Nat.zero_le n) i hi
  rw [map_zero, abs_zero]
  simpa [ChainPass.bandOf] using hb

/-- The pass's chain runs the visited deviations. -/
theorem ofChainPass_run (k : ℕ) : (ofChainPass P n B c hrow hB hcharge).run 0 k = flow P.dev k 0 0 := by
  induction k with
  | zero => exact (flow_self P.dev 0 0).symm
  | succ k ih =>
      rw [run_succ, ih]
      exact (flow_succ_left P.dev (Nat.zero_le k) 0).symm

/-- The pass's chain's abstract run is the table of bands. -/
theorem ofChainPass_absRun (k : ℕ) : (ofChainPass P n B c hrow hB hcharge).absRun (B 0) k = B k := by
  cases k <;> rfl

end Pass

end StageChain

end VerificationKernel.Mechanics.Recovered

end

#print axioms VerificationKernel.Mechanics.Recovered.StageChain.run_mem
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.image_mem
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.runFrom_run
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.absRunFrom_absRun
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.license_transfer_step
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.license_transfer
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.license_transfer_run
#print axioms VerificationKernel.Mechanics.Recovered.stage_chain_run
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.widen_not_image
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.widen_strict
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.foldl_take_succ
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.ofList_run
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.ofList_absRun
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.nativeRun_eq_foldl
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.intervalRun_eq_foldl
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.ofIntervalRun_complete
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.vectorRun_eq_foldl
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.rangeRun_eq_foldl
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.ofRangeRun_complete
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.ofChainPass_start
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.ofChainPass_run
#print axioms VerificationKernel.Mechanics.Recovered.StageChain.ofChainPass_absRun

namespace VerificationKernel.Mechanics.Recovered.StageChain

/-- The realized states form a subset of the abstract run's enclosure. -/
theorem realized_subset_enclosure {S : ℕ → Type*} {E : ℕ → Type*} (C : StageChain S E)
    (e₀ : E 0) (n : ℕ) :
    {y : S n | C.image e₀ n y} ⊆ {y : S n | C.mem n y (C.absRun e₀ n)} :=
  fun y hy => C.image_mem e₀ n y hy

end VerificationKernel.Mechanics.Recovered.StageChain
