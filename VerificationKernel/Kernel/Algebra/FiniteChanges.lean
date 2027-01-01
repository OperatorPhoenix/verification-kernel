import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import VerificationKernel.Kernel.Semantics.Transducer
import VerificationKernel.Kernel.Algebra.Interaction

/-!
# Finite Changes

Ordered pullback and secants telescope a realized displacement through a composition.
-/

section

/-!
## Ordered fixed-map pullback and the telescoping of two runs

Assistant-level encoding of the recovered-computation unit `RC-G-TELE`
(`reviews/recovered-computation-2026-10-31/lemmas_reconciled.json`), the
general lemma behind 48 census instances: for an ordered composition of fixed
maps a read pulls back stage by stage, and the change between two runs
telescopes, each stage's change contributing its own term.

* `stageRun` / `flow` — the run of the stages `m, …, n - 1` of an arbitrary
  (nonlinear) stage family; `flow_sub_telescope` is the two-run telescoping
  through the hybrid runs (old prefix, new suffix), with no hypothesis on the
  maps, and `flow_sub_telescope_additive` the form whose terms are each stage's
  change pulled back through the later stages when those are additive.
* `stepProd` / `transition` — the ordered coefficient product
  `Φ(n, m) = A (n-1) ⋯ A m` in any monoid (matrices included, so the factors
  need not commute); `transition_sub` is the multi-stage form of `RC-G-PROD1`
  (`one_sided_product`, `NativeAlgebra.lean`): `Φ_B(n, 0) - Φ_A(n, 0)` is the
  sum over stages of `Φ_B(n, k+1) (B k - A k) Φ_A(k, 0)`.
  `read_pullback` is the stage-by-stage pullback of a read covector.
* the serial and parallel residual blocks: their exact two-run changes, the
  serial block's linearization `(I + M')(I + A')` by the chain rule, the
  parallel block's `I + A' + M'`, and the mediated route `M' A'` that separates
  them (the attention-to-MLP route of a serial transformer block).

The `transition` products are reused by `Recurrence.lean`
(`RC-G-LINEAR-RECURRENCE`, variation of constants).
-/

namespace VerificationKernel.Mechanics.Recovered

open Finset

section Run

variable {α : Type*}

/-- The run of the stages `m, m + 1, …, m + k - 1` of a stage family `f`,
applied in order to `x`. -/
def stageRun (f : ℕ → α → α) (m : ℕ) : ℕ → α → α
  | 0, x => x
  | k + 1, x => f (m + k) (stageRun f m k x)

/-- The flow from stage `m` to stage `n`: the stages `m, …, n - 1` in order
(the identity when `n ≤ m`). -/
def flow (f : ℕ → α → α) (n m : ℕ) (x : α) : α := stageRun f m (n - m) x

/-- Replace each actual source cut in order. The cut may change with the stage;
its law is needed only on this run, up to this horizon. A cut must retain every
externally used wire; shared ancestors are one value, not separate witnesses. -/
theorem stageRun_map {β : Type*} (f : ℕ → α → α) (g : ℕ → β → β)
    (cut : ℕ → α → β) (m n : ℕ) (x : α)
    (law : ∀ j < n,
      cut (m+j+1) (f (m+j) (stageRun f m j x)) =
        g (m+j) (cut (m+j) (stageRun f m j x))) :
    cut (m+n) (stageRun f m n x) = stageRun g m n (cut m x) := by
  induction n with
  | zero => simp [stageRun]
  | succ n ih =>
      have prev := ih (fun j hj => law j (by omega))
      simpa only [stageRun, Nat.add_assoc] using
        (law n (by omega)).trans (congrArg (g (m+n)) prev)

theorem stageRun_succ_right (f : ℕ → α → α) (m k : ℕ) (x : α) :
    stageRun f m (k + 1) x = stageRun f (m + 1) k (f m x) := by
  induction k with
  | zero => simp [stageRun]
  | succ k ih =>
      rw [stageRun, ih, stageRun, show m + (k + 1) = m + 1 + k by omega]

@[simp] theorem flow_self (f : ℕ → α → α) (m : ℕ) (x : α) : flow f m m x = x := by
  simp [flow, stageRun]

/-- Peel the last stage. -/
theorem flow_succ_left (f : ℕ → α → α) {m n : ℕ} (h : m ≤ n) (x : α) :
    flow f (n + 1) m x = f n (flow f n m x) := by
  unfold flow
  rw [Nat.succ_sub h, stageRun, Nat.add_sub_cancel' h]

/-- Peel the first stage. -/
theorem flow_succ_right (f : ℕ → α → α) {m n : ℕ} (h : m < n) (x : α) :
    flow f n m x = flow f n (m + 1) (f m x) := by
  unfold flow
  rw [show n - m = n - (m + 1) + 1 by omega, stageRun_succ_right]

/-- **A read pulls back stage by stage** (`RC-G-TELE`): reading the flow from
stage `m` is reading the flow from stage `m + 1` after the stage `f m`. -/
theorem read_flow_pullback {β : Type*} (c : α → β) (f : ℕ → α → α) {m n : ℕ} (h : m < n) :
    (fun x => c (flow f n m x)) = fun x => c (flow f n (m + 1) (f m x)) := by
  funext x
  rw [flow_succ_right f h]

end Run

namespace SoundBand

/-! A chain of stages as a transducer (A8, lane SEAM; in `Consumer/NativeRegion.lean` until A8, lane
ROOT, moved it here, full names kept, so that the root's telescope below is proved through it).  The
events are the stage indices and the observation is the state, so the mixed run of two stage families
is the root's hybrid run (`stage_mixedObs`), and the two runs one step of the law along the word
compares are the new suffix after the new stage and after the old stage, at the old prefix's output
(`stage_step`). -/

/-- **The stage transducer** of a stage family: events are stage indices, event `k` applies
stage `k`, and the observation is the state. -/
def stageTransducer {α : Type*} (f : ℕ → α → α) : Transducer α ℕ Unit α where
  step := fun x k => f k x
  out := fun _ _ => ()
  obs := id

/-- Its run over the stage indices `m, …, m + j - 1` is the stage run. -/
theorem stageTransducer_run {α : Type*} (f : ℕ → α → α) (m j : ℕ) (x : α) :
    (stageTransducer f).run x (List.range' m j) = stageRun f m j x := by
  induction j generalizing m x with
  | zero => rfl
  | succ j ih =>
      rw [List.range'_succ, Transducer.run_cons]
      exact (ih (m + 1) (f m x)).trans (stageRun_succ_right f m j x).symm

/-- Its run over the word `0, …, n - 1` is the flow. -/
theorem stageTransducer_run_range {α : Type*} (f : ℕ → α → α) (n : ℕ) (x : α) :
    (stageTransducer f).run x (List.range n) = flow f n 0 x := by
  rw [List.range_eq_range', stageTransducer_run]
  rfl

/-- **The root's telescope is the mixed run at the stage transducers** (B2): the hybrid run of
`flow_sub_telescope`, the old family for `k` stages and then the new one, is the `k`-th mixed run
of the new family's stage transducer against the old one's, read back by the identity, over the
word `0, …, n - 1`. -/
theorem stage_mixedObs {α : Type*} (f g : ℕ → α → α) {n k : ℕ} (hk : k ≤ n) (x : α) :
    (stageTransducer g).mixedObs (stageTransducer f) id x (List.range n) k =
      flow g n k (flow f k 0 x) := by
  rw [Transducer.mixedObs, List.range_eq_range', List.take_range'_of_length_ge hk,
    List.drop_range', stageTransducer_run, stageTransducer_run]
  simp [flow, stageTransducer]

/-- **The steps of the law along the word, at two stage families** (A8, lane WORD2): at stage `k`
of the word `0, …, n - 1`, with the new family `g` in the ideal's place and the old family `f` the
realization, read back by the identity from `x`, the two runs the law compares are the new suffix
after the NEW stage and after the OLD stage, both at the old prefix's output.  These are the two
arguments of the root telescope's `k`-th term; both forms of the law along the word
(`Transducer.exact_along`, `Transducer.fidelity_along`) are read at a chain through this one
identification. -/
theorem stage_step {α : Type*} (f g : ℕ → α → α) {n k : ℕ} (hk : k < (List.range n).length)
    (x : α) :
    (stageTransducer g).obs ((stageTransducer g).run
        ((stageTransducer g).step (id ((stageTransducer f).run x ((List.range n).take k)))
          (List.range n)[k]) ((List.range n).drop (k + 1))) =
        flow g n (k + 1) (g k (flow f k 0 x)) ∧
      (stageTransducer g).obs ((stageTransducer g).run
        (id ((stageTransducer f).step ((stageTransducer f).run x ((List.range n).take k))
          (List.range n)[k])) ((List.range n).drop (k + 1))) =
        flow g n (k + 1) (f k (flow f k 0 x)) := by
  have hk' : k < n := by simpa using hk
  constructor
  · rw [← Transducer.mixedObs_eq_ideal_step _ _ _ _ _ hk, stage_mixedObs f g hk'.le,
      flow_succ_right g hk']
  · rw [← Transducer.mixedObs_succ_eq_real_step _ _ _ _ _ hk,
      stage_mixedObs f g (Nat.succ_le_of_lt hk'), flow_succ_left f (Nat.zero_le k)]

end SoundBand

section Run

variable {α : Type*} [AddCommGroup α]

/-- **Two runs telescope** (`RC-G-TELE`).  For arbitrary stage families `f`
(old) and `g` (new), the change of the composed run from `x` is the sum over
stages `k` of the new suffix applied to the new stage minus the new suffix
applied to the old stage, both at the old prefix's output.  No linearity is
assumed: the terms are the hybrid runs' increments.  It IS the fidelity law
along one word in its exact form (`Transducer.exact_along`) at the stage
transducers, the new family in the ideal's place and the old one the
realization, read back by the identity over the word `0, …, n - 1`: the law's
`k`-th step is the new suffix after the old stage less after the new one
(`SoundBand.stage_step`), and the law's left side is the old run less the new,
so the statement is the law's with both sides negated.  (Proved from the law
since A8, lane ROOT; before, by its own telescoping sum.) -/
theorem flow_sub_telescope (f g : ℕ → α → α) (n : ℕ) (x : α) :
    flow g n 0 x - flow f n 0 x =
      ∑ k ∈ range n,
        (flow g n (k + 1) (g k (flow f k 0 x)) - flow g n (k + 1) (f k (flow f k 0 x))) := by
  have law := (SoundBand.stageTransducer g).exact_along (SoundBand.stageTransducer f) id x
    (List.range n)
    (fun k => flow g n (k + 1) (f k (flow f k 0 x)) - flow g n (k + 1) (g k (flow f k 0 x))) rfl
    fun k hk => by rw [(SoundBand.stage_step f g hk x).1, (SoundBand.stage_step f g hk x).2]
  have e1 : (SoundBand.stageTransducer g).obs ((SoundBand.stageTransducer g).run (id x)
      (List.range n)) = flow g n 0 x := SoundBand.stageTransducer_run_range g n x
  have e2 : (SoundBand.stageTransducer f).obs ((SoundBand.stageTransducer f).run x
      (List.range n)) = flow f n 0 x := SoundBand.stageTransducer_run_range f n x
  rw [e1, e2, List.length_range] at law
  rw [← neg_sub, law, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => neg_sub _ _

/-- The flow of additive stages is additive. -/
theorem flow_map_sub (g : ℕ → α →+ α) (n m : ℕ) (x y : α) :
    flow (fun k => g k) n m (x - y) = flow (fun k => g k) n m x - flow (fun k => g k) n m y := by
  unfold flow
  induction n - m with
  | zero => rfl
  | succ k ih => simp only [stageRun, ih, map_sub]

/-- **Each stage's change, pulled back through the later stages**
(`RC-G-TELE`).  When the new stages are additive (the old ones are arbitrary),
the two-run change is the sum over stages of the stage change
`g k y - f k y` at the old prefix output `y`, carried forward by the new
suffix. -/
theorem flow_sub_telescope_additive (f : ℕ → α → α) (g : ℕ → α →+ α) (n : ℕ) (x : α) :
    flow (fun k => g k) n 0 x - flow f n 0 x =
      ∑ k ∈ range n,
        flow (fun k => g k) n (k + 1) (g k (flow f k 0 x) - f k (flow f k 0 x)) := by
  rw [flow_sub_telescope]
  exact Finset.sum_congr rfl fun k _ => (flow_map_sub g n (k + 1) _ _).symm

/-- The deviation stages of a family `R` about the run of a family `I` from `x` (A14, lane KERNEL14; A13 lane SENIOR's
`devOf`, lane ATLAS's `devFrom`): at stage `k`, the realized stage at the ideal prefix plus the entering deviation,
less the ideal's next prefix. -/
def devFrom (I R : ℕ → α → α) (x : α) (k : ℕ) (y : α) : α :=
  R k (flow I k 0 x + y) - flow I (k + 1) 0 x

/-- **The tie** (A14, lane KERNEL14; MISSING 2): the deviation run from `d` is the run of `R` from `x + d` less the run of
`I` from `x`.  So the pass's deviation is the realized run less the ideal run, at every prefix. -/
theorem devFrom_flow (I R : ℕ → α → α) (x d : α) (k : ℕ) :
    flow (devFrom I R x) k 0 d = flow R k 0 (x + d) - flow I k 0 x := by
  induction k with
  | zero =>
      rw [flow_self, flow_self, flow_self]
      abel
  | succ k ih =>
      rw [flow_succ_left (devFrom I R x) (Nat.zero_le k), ih, flow_succ_left R (Nat.zero_le k)]
      show R k (flow I k 0 x + (flow R k 0 (x + d) - flow I k 0 x)) - flow I (k + 1) 0 x = _
      have e : flow I k 0 x + (flow R k 0 (x + d) - flow I k 0 x) = flow R k 0 (x + d) := by abel
      rw [e]

end Run

section Dividends

/-!
### The chain of single changes and the root's dividends (A8, lane ROOT)

The interaction root says a difference between two settings of finitely many switches splits two
ways.  ALONG THE CHAIN of single changes (the telescope above, the law along one word at the stage
transducers): exactly where values subtract, and within the sum of the steps where they have only a
distance.  INTO DIVIDENDS where values are real (`Deciding.sum_interaction`): the value at a set of
thrown switches is the sum of the dividends of its subsets.  The two are one account: each step of the
chain is the sum of the dividends whose last stage it is (`step_eq_dividends`), so the telescope is
the dividends grouped by their last stage, one sharing of them among the stages.

The senior read (A10, lane ROOT2): the account is the same for EVERY order of throwing the switches.
Throwing one more switch `k` on top of any set `S` changes the value by the dividends of the subsets of
`S` with `k` added (`Deciding.insert_sub_eq_sum_interaction`, two uses of the root row's
`sum_interaction`); `step_eq_dividends` is that at the prefix sets and is proved from it.  The prefix
sets are the law's own chain: the realization for the first stages, then the ideal's remainder.  With
the two systems exchanged (the ideal first, the realization's remainder after) the chain is the suffix
sets, as exact, and it groups every dividend by its FIRST stage (`switchRun_Ico`,
`step_eq_dividends_first`).  So the dividends are fixed by the two families and the read, and a
sharing of them among the stages is fixed only by the choice of who runs the tail.
-/

variable {α : Type*}

/-- **One more switch, on any set** (A10, lane ROOT2).  For any real function `v` of a set of thrown
switches and any switch `k` outside a set `S`: the value with `k` thrown on top of `S`, less the value
at `S`, is the sum of the dividends of the subsets of `S` with `k` added.  It is the root row's
dividend theorem (`Deciding.sum_interaction`) at `insert k S` and at `S`, subtracted.  Every chain of
single changes from no switch to all of them splits the whole change into such steps, one per order of
throwing; the dividends do not depend on the order, and which step holds a joint dividend does. -/
theorem Deciding.insert_sub_eq_sum_interaction {ι : Type*} [DecidableEq ι] (v : Finset ι → ℝ)
    {S : Finset ι} {k : ι} (hk : k ∉ S) :
    v (insert k S) - v S = ∑ T ∈ S.powerset, Deciding.interaction v (insert k T) := by
  rw [← Deciding.sum_interaction v (insert k S), ← Deciding.sum_interaction v S,
    Finset.sum_powerset_insert hk, add_sub_cancel_left]

/-- **The run with a set of stages switched** (A8, lane ROOT): the stages `0, …, n - 1` from `x`,
stage `j` taken by the old family `f` exactly when `j ∈ S` and by the new family `g` otherwise.  With
no stage switched it is the new run, with every stage the old one, and with the first `k` stages the
telescope's `k`-th hybrid run (`switchRun_range`). -/
def switchRun (f g : ℕ → α → α) (S : Finset ℕ) (n : ℕ) (x : α) : α :=
  flow (fun j => if j ∈ S then f j else g j) n 0 x

/-- A stage run reads only the stages it runs. -/
theorem stageRun_congr {f g : ℕ → α → α} (m : ℕ) {k : ℕ} (h : ∀ j < k, f (m + j) = g (m + j))
    (x : α) : stageRun f m k x = stageRun g m k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show f (m + k) (stageRun f m k x) = g (m + k) (stageRun g m k x)
      rw [h k (Nat.lt_succ_self k), ih fun j hj => h j (Nat.lt_succ_of_lt hj)]

/-- A stage run of `a + b` stages is the run of the last `b` after the run of the first `a`. -/
theorem stageRun_add (f : ℕ → α → α) (m a b : ℕ) (x : α) :
    stageRun f m (a + b) x = stageRun f (m + a) b (stageRun f m a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      show f (m + (a + b)) (stageRun f m (a + b) x) = f (m + a + b) (stageRun f (m + a) b (stageRun f m a x))
      rw [ih, Nat.add_assoc]

/-- With the first `k` stages switched the run is the telescope's `k`-th hybrid run: the old family
for the first `k` stages, then the new one. -/
theorem switchRun_range (f g : ℕ → α → α) {n k : ℕ} (hk : k ≤ n) (x : α) :
    switchRun f g (Finset.range k) n x = flow g n k (flow f k 0 x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : stageRun (fun j => if j ∈ Finset.range k then f j else g j) 0 k x = stageRun f 0 k x :=
    stageRun_congr 0 (fun j hj => by simp [hj]) x
  have h2 : ∀ y, stageRun (fun j => if j ∈ Finset.range k then f j else g j) (0 + k) d y =
      stageRun g (0 + k) d y := fun y => stageRun_congr (0 + k) (fun j _ => by simp) y
  unfold switchRun flow
  rw [Nat.sub_zero, Nat.sub_zero, Nat.add_sub_cancel_left, stageRun_add, h1, h2, Nat.zero_add]

/-- With the stages from `k` on switched the run is the MIRRORED hybrid run: the new family for the
first `k` stages, then the old one (A10, lane ROOT2).  It is the mixed run of the law along one word
with the two systems exchanged, the old family in the ideal's place. -/
theorem switchRun_Ico (f g : ℕ → α → α) {n k : ℕ} (hk : k ≤ n) (x : α) :
    switchRun f g (Finset.Ico k n) n x = flow f n k (flow g k 0 x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : stageRun (fun j => if j ∈ Finset.Ico k (k + d) then f j else g j) 0 k x =
      stageRun g 0 k x :=
    stageRun_congr 0 (fun j hj => if_neg (by simp only [Finset.mem_Ico]; omega)) x
  have h2 : ∀ y, stageRun (fun j => if j ∈ Finset.Ico k (k + d) then f j else g j) (0 + k) d y =
      stageRun f (0 + k) d y := fun y =>
    stageRun_congr (0 + k) (fun j hj => if_pos (by simp only [Finset.mem_Ico]; omega)) y
  unfold switchRun flow
  rw [Nat.sub_zero, Nat.sub_zero, Nat.add_sub_cancel_left, stageRun_add, h1, h2, Nat.zero_add]

/-- **The chain's step is the root's dividends whose last stage it is** (A8, lane ROOT).  Throw the
switches of the stages in a set `S` (stage `j` old exactly when `j ∈ S`, `switchRun`) and read the
end by any real read `r`.  The interaction root's dividend theorem (`Deciding.sum_interaction`) writes
the read at each `S` as the sum of the dividends of the subsets of `S`.  The chain of single changes
the telescope and the law along one word walk is the chain of prefix sets, so its `k`-th step, the new
suffix after the OLD stage less after the NEW one at the old prefix's output (the law's `k`-th step,
`SoundBand.stage_step`; the telescope's `k`-th term with the sign turned), is the sum of the dividends
of exactly the sets of stages whose last member is `k`: `k` with any set of earlier stages.  Summed
over `k` it groups every nonempty set's dividend by its last stage, so the telescope is ONE sharing of
the root's dividends among the stages: the one the law's hand-off makes, the old family (the
realization) first and the new one's (the ideal's) remainder after.  It is not the only exact one:
`step_eq_dividends_first` is the same account for the mirrored chain, and both are
`Deciding.insert_sub_eq_sum_interaction` at their own chain of sets, from which this theorem is
proved (A10, lane ROOT2; lane ROOT proved it from two uses of `sum_interaction` directly, and its
docstring said "the one the source order makes").  No algebra on the states is asked: the read takes
the values to the reals, where the dividends live. -/
theorem step_eq_dividends (f g : ℕ → α → α) (r : α → ℝ) {n k : ℕ} (hk : k < n) (x : α) :
    r (flow g n (k + 1) (f k (flow f k 0 x))) - r (flow g n (k + 1) (g k (flow f k 0 x))) =
      ∑ T ∈ (Finset.range k).powerset,
        Deciding.interaction (fun S => r (switchRun f g S n x)) (insert k T) := by
  rw [← flow_succ_left f (Nat.zero_le k), ← flow_succ_right g hk, ← switchRun_range f g hk x,
    ← switchRun_range f g hk.le x, Finset.range_add_one]
  exact Deciding.insert_sub_eq_sum_interaction (fun S => r (switchRun f g S n x))
    Finset.notMem_range_self

/-- **The mirrored chain's step is the root's dividends whose FIRST stage it is** (A10, lane ROOT2).
Hand the word over the other way: the new family for the first stages, the old one for the rest (the
suffix sets, `switchRun_Ico`; the law along one word with the old family in the ideal's place).  Its
`k`-th step, the OLD suffix after the old stage less after the new one, at the NEW prefix's output, is
the sum of the dividends of exactly the sets of stages whose first member is `k`: `k` with any set of
later stages.  The dividends are those of `step_eq_dividends`, the same function of the same sets; the
two chains share them among the stages differently, and each is exact.  So which stage a joint dividend
is charged to is not a fact about the two families: it is the choice of whose remainder carries the
error, and the method's choice (one reference, the ideal's remainder) is the last-stage one. -/
theorem step_eq_dividends_first (f g : ℕ → α → α) (r : α → ℝ) {n k : ℕ} (hk : k < n) (x : α) :
    r (flow f n (k + 1) (f k (flow g k 0 x))) - r (flow f n (k + 1) (g k (flow g k 0 x))) =
      ∑ T ∈ (Finset.Ico (k + 1) n).powerset,
        Deciding.interaction (fun S => r (switchRun f g S n x)) (insert k T) := by
  have e : Finset.Ico k n = insert k (Finset.Ico (k + 1) n) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hk' : k ∉ Finset.Ico (k + 1) n := by simp
  rw [← flow_succ_right f hk, ← flow_succ_left g (Nat.zero_le k), ← switchRun_Ico f g hk.le x,
    ← switchRun_Ico f g hk x, e]
  exact Deciding.insert_sub_eq_sum_interaction (fun S => r (switchRun f g S n x)) hk'

end Dividends

section Coefficients

variable {R : Type*}

/-- The ordered product of the stages `m, …, m + k - 1`, the latest on the
left: `stepProd A m k = A (m + k - 1) * ⋯ * A m`. -/
def stepProd [Monoid R] (A : ℕ → R) (m : ℕ) : ℕ → R
  | 0 => 1
  | k + 1 => A (m + k) * stepProd A m k

/-- The transition `Φ(n, m) = A (n - 1) * ⋯ * A m` (the unit when `n ≤ m`). -/
def transition [Monoid R] (A : ℕ → R) (n m : ℕ) : R := stepProd A m (n - m)

section Monoid

variable [Monoid R]

theorem stepProd_succ_right (A : ℕ → R) (m k : ℕ) :
    stepProd A m (k + 1) = stepProd A (m + 1) k * A m := by
  induction k with
  | zero => simp [stepProd]
  | succ k ih =>
      rw [stepProd, ih, stepProd, mul_assoc, show m + (k + 1) = m + 1 + k by omega]

/-- `stepProd` reads only the stages it runs. -/
theorem stepProd_congr {A B : ℕ → R} {m m' : ℕ} (k : ℕ) (h : ∀ j < k, A (m + j) = B (m' + j)) :
    stepProd A m k = stepProd B m' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [stepProd, stepProd, h k (Nat.lt_succ_self k), ih fun j hj => h j (by omega)]

@[simp] theorem transition_self (A : ℕ → R) (m : ℕ) : transition A m m = 1 := by
  simp [transition, stepProd]

theorem transition_succ_left (A : ℕ → R) {m n : ℕ} (h : m ≤ n) :
    transition A (n + 1) m = A n * transition A n m := by
  unfold transition
  rw [Nat.succ_sub h, stepProd, Nat.add_sub_cancel' h]

theorem transition_succ_right (A : ℕ → R) {m n : ℕ} (h : m < n) :
    transition A n m = transition A n (m + 1) * A m := by
  unfold transition
  rw [show n - m = n - (m + 1) + 1 by omega, stepProd_succ_right]

/-- The cocycle law `Φ(n, k) Φ(k, m) = Φ(n, m)` for `m ≤ k ≤ n`. -/
theorem transition_mul (A : ℕ → R) {m k n : ℕ} (h₁ : m ≤ k) (h₂ : k ≤ n) :
    transition A n k * transition A k m = transition A n m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h₂
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← add_assoc, transition_succ_left A (by omega), transition_succ_left A (by omega),
        mul_assoc, ih (by omega)]

/-- An autonomous transition is a power. -/
theorem transition_const (A : R) (n m : ℕ) : transition (fun _ => A) n m = A ^ (n - m) := by
  unfold transition
  induction n - m with
  | zero => simp [stepProd]
  | succ k ih => rw [stepProd, ih, pow_succ']

end Monoid

/-- **The multi-stage one-sided product** (`RC-G-TELE` with `RC-G-PROD1` at
every stage).  In any ring (the factors need not commute), the change of an
ordered product is the sum over stages `k` of the new later stages times the
stage's coefficient change times the old earlier stages. -/
theorem transition_sub [Ring R] (A B : ℕ → R) (n : ℕ) :
    transition B n 0 - transition A n 0 =
      ∑ k ∈ range n, transition B n (k + 1) * (B k - A k) * transition A k 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, transition_self, one_mul,
        transition_succ_left B (Nat.zero_le n), transition_succ_left A (Nat.zero_le n)]
      have hterm : ∀ k ∈ range n, transition B (n + 1) (k + 1) * (B k - A k) * transition A k 0 =
          B n * (transition B n (k + 1) * (B k - A k) * transition A k 0) := by
        intro k hk
        rw [transition_succ_left B (by simp at hk; omega)]
        simp only [mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← ih]
      noncomm_ring

/-- **A read covector pulls back stage by stage** (`RC-G-TELE`): with matrix
stages, `c Φ(n, m) = (c Φ(n, m + 1)) A m`. -/
theorem read_pullback {d : Type*} [Fintype d] [DecidableEq d] [CommRing R]
    (A : ℕ → Matrix d d R) (c : d → R) {m n : ℕ} (h : m < n) :
    Matrix.vecMul c (transition A n m) = Matrix.vecMul (Matrix.vecMul c (transition A n (m + 1))) (A m) := by
  rw [transition_succ_right A h, Matrix.vecMul_vecMul]

end Coefficients

section Blocks

variable {V : Type*} [AddCommGroup V]

/-- **The serial block's exact change** (`RC-G-TELE`).  For
`x ↦ x + A x + M (x + A x)` and a second run with `A'`, `M'` on the same block
input, the change is the first sublayer's change plus the second sublayer's
change at the two runs' own intermediate states. -/
theorem serial_block_change (A A' M M' : V → V) (x : V) :
    (x + A' x + M' (x + A' x)) - (x + A x + M (x + A x)) =
      (A' x - A x) + (M' (x + A' x) - M (x + A x)) := by
  abel

/-- **The parallel block's exact change**: both sublayers read the block input. -/
theorem parallel_block_change (A A' M M' : V → V) (x : V) :
    (x + A' x + M' x) - (x + A x + M x) = (A' x - A x) + (M' x - M x) := by
  abel

/-- The linear serial block's change is `RC-G-PROD1` for the two block
factors: `(1 + M')(1 + A') - (1 + M)(1 + A) = (1 + M')(A' - A) + (M' - M)(1 + A)`. -/
theorem serial_linear_change {R : Type*} [Ring R] (A A' M M' : R) :
    (1 + M') * (1 + A') - (1 + M) * (1 + A) = (1 + M') * (A' - A) + (M' - M) * (1 + A) := by
  noncomm_ring

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **The serial block linearizes as `(I + M')(I + A')`** (`RC-G-TELE`, chain
rule): `M'` is taken at the intermediate state `x + A x`. -/
theorem serial_block_hasFDerivAt {A M : E → E} {A' M' : E →L[𝕜] E} {x : E}
    (hA : HasFDerivAt A A' x) (hM : HasFDerivAt M M' (x + A x)) :
    HasFDerivAt (fun y => y + A y + M (y + A y))
      ((ContinuousLinearMap.id 𝕜 E + M').comp (ContinuousLinearMap.id 𝕜 E + A')) x := by
  have hg : HasFDerivAt (fun y => y + A y) (ContinuousLinearMap.id 𝕜 E + A') x :=
    (hasFDerivAt_id (𝕜 := 𝕜) x).add hA
  have hh : HasFDerivAt (fun z => z + M z) (ContinuousLinearMap.id 𝕜 E + M') (x + A x) :=
    (hasFDerivAt_id (𝕜 := 𝕜) (x + A x)).add hM
  exact hh.comp x hg

/-- **The parallel block linearizes as `I + A' + M'`**: both derivatives at the
block input. -/
theorem parallel_block_hasFDerivAt {A M : E → E} {A' M' : E →L[𝕜] E} {x : E}
    (hA : HasFDerivAt A A' x) (hM : HasFDerivAt M M' x) :
    HasFDerivAt (fun y => y + A y + M y) (ContinuousLinearMap.id 𝕜 E + A' + M') x :=
  ((hasFDerivAt_id (𝕜 := 𝕜) x).add hA).add hM

/-- **The mediated route.**  The serial linearization is the parallel one plus
`M' A'`, the route through which the second sublayer reads the first. -/
theorem serial_eq_parallel_add_mediated (A' M' : E →L[𝕜] E) :
    (ContinuousLinearMap.id 𝕜 E + M').comp (ContinuousLinearMap.id 𝕜 E + A') =
      ContinuousLinearMap.id 𝕜 E + A' + M' + M'.comp A' := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.coe_id', id_eq, map_add]
  abel

end Blocks

end VerificationKernel.Mechanics.Recovered

end

section

/-! Exact secant witnesses compose; the canonical straight-segment derivative
average generally does not. This interface makes that distinction explicit.
No differentiability or native correspondence is silently inferred. -/
namespace VerificationKernel.Mechanics.Recovered.GeneralLawSecant

variable {V W U : Type*}
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable [AddCommGroup U] [Module ℝ U]

def IsSecant (f : V → W) (x y : V) (S : V →ₗ[ℝ] W) : Prop :=
  f y - f x = S (y - x)

theorem compose {f : V → W} {g : W → U} {x y : V}
    {S : V →ₗ[ℝ] W} {T : W →ₗ[ℝ] U}
    (hf : IsSecant f x y S) (hg : IsSecant g (f x) (f y) T) :
    IsSecant (g ∘ f) x y (T.comp S) := by
  change g (f y) - g (f x) = T (S (y - x))
  rw [← hf]
  exact hg

theorem deviation_step (f : V → V) (x y e : V) (S : V →ₗ[ℝ] V)
    (h : IsSecant f x y S) : (f y + e) - f x = S (y - x) + e := by
  dsimp [IsSecant] at h
  rw [← h]
  abel

theorem deviation_recurrence (f : ℕ → V → V) (z zh e : ℕ → V)
    (S : ℕ → V →ₗ[ℝ] V)
    (hz : ∀ n, z (n+1) = f n (z n))
    (hh : ∀ n, zh (n+1) = f n (zh n) + e n)
    (hs : ∀ n, IsSecant (f n) (z n) (zh n) (S n)) :
    ∀ n, zh (n+1) - z (n+1) = S n (zh n - z n) + e n := by
  intro n
  rw [hz, hh]
  exact deviation_step _ _ _ _ _ (hs n)

theorem secants_agree_on_displacement {f : V → W} {x y : V}
    {S T : V →ₗ[ℝ] W} (hs : IsSecant f x y S) (ht : IsSecant f x y T) :
    (S - T) (y-x) = 0 := by
  change S (y-x) - T (y-x) = 0
  rw [← hs, ← ht, sub_self]

/- The polynomial counterexample uses f(x,y)=(x,y+x²), g(u,v)=v²,
endpoints (0,0),(1,0). The product of the straight-segment averages has
row (1,1); the composite's straight-segment average has row (1,2/3).
The integrals are ordinary polynomial integrals, proved below. -/
theorem transverse_integral :
    (∫ t : ℝ in (0 : ℝ)..1, 2 * t^2) = 2/3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

theorem first_integral : (∫ t : ℝ in (0 : ℝ)..1, 4 * t^3) = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

theorem factor_integral : (∫ t : ℝ in (0 : ℝ)..1, 2 * t) = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num

def witnessF (v : ℝ × ℝ) : ℝ × ℝ := (v.1, v.2 + v.1^2)
def witnessG (v : ℝ × ℝ) : ℝ := v.2^2

def productSecant : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
noncomputable def straightSecant : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ ℝ + (2/3 : ℝ) • LinearMap.snd ℝ ℝ ℝ

theorem canonical_composition_counterexample :
    IsSecant (witnessG ∘ witnessF) (0,0) (1,0) productSecant ∧
    IsSecant (witnessG ∘ witnessF) (0,0) (1,0) straightSecant ∧
    productSecant ≠ straightSecant := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [IsSecant, witnessF, witnessG, productSecant]
  · norm_num [IsSecant, witnessF, witnessG, straightSecant]
  · intro h
    have e := LinearMap.congr_fun h (0,1)
    norm_num [productSecant, straightSecant] at e

end VerificationKernel.Mechanics.Recovered.GeneralLawSecant

end
