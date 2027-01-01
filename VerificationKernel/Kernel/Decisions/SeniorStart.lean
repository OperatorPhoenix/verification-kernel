import VerificationKernel.Kernel.Consumer.NativeRegion

/-!
Unwrapped from A13 lane SENIOR (`SeniorStart.lean.txt`).
`devOf`/`devOf_flow` (already owned in `VerificationKernel.Kernel.Algebra.FiniteChanges` as `devFrom`/`devFrom_flow`),
`#print axioms`, and the planted `1 = 2` control at line 194 have been removed.
-/

namespace VerificationKernel.Mechanics.Recovered

open Finset

section Prepend

variable {α : Type*}

/-- A family with one more stage in front. -/
def prependStage {β : Type*} (a : β) (f : ℕ → β) : ℕ → β
  | 0 => a
  | k + 1 => f k

theorem stageRun_prepend (a : α → α) (f : ℕ → α → α) (m k : ℕ) (y : α) :
    stageRun (prependStage a f) (m + 1) k y = stageRun f m k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show prependStage a f (m + 1 + k) (stageRun (prependStage a f) (m + 1) k y) =
        f (m + k) (stageRun f m k y)
      rw [ih, show m + 1 + k = (m + k) + 1 by omega]
      rfl

theorem flow_prepend (a : α → α) (f : ℕ → α → α) (n m : ℕ) (y : α) :
    flow (prependStage a f) (n + 1) (m + 1) y = flow f n m y := by
  unfold flow
  rw [show n + 1 - (m + 1) = n - m by omega]
  exact stageRun_prepend a f m (n - m) y

theorem flow_prepend_zero (a : α → α) (f : ℕ → α → α) (n : ℕ) (y : α) :
    flow (prependStage a f) (n + 1) 0 y = flow f n 0 (a y) := by
  rw [flow_succ_right (prependStage a f) (Nat.succ_pos n)]
  exact flow_prepend a f n 0 (a y)

end Prepend

namespace SoundBand.ChainPass

variable {α ι M : Type*} [AddCommGroup α] (P : ChainPass α ι M)

/-- The chain with a start `x` prepended as a stage: stage `0` adds `x` to the zero deviation about
the identity reference, and stage `k + 1` is `P`'s stage `k`. `row0 k i l` is the row of the read
`P.pre k i` carried back through ALL of `P`'s reference stages before `k`. -/
def withStart (x : α) (row0 : ℕ → ι → ι → ℝ) : ChainPass α ι M where
  C := P.C
  dev := prependStage (fun y => y + x) P.dev
  ref := prependStage (AddMonoidHom.id α) P.ref
  coord := P.coord
  pre := prependStage (fun _ => 0) P.pre
  ideal := prependStage (P.ideal 0) P.ideal
  sel := prependStage (P.sel 0) P.sel
  row := fun k i j l =>
    match k, j with
    | 0, _ => 0
    | k + 1, 0 => row0 k i l
    | k + 1, j + 1 => P.row k i j l
  defect := prependStage (fun _ => 0) P.defect
  gate := prependStage (fun _ _ => 0) P.gate

/-- **The pass on a region from a box of starts** (lane STAGE0's statement, A11). The start `x` is
any deviation whose coordinates lie within `r`; `row0` carries a read back to the start through the
reference; each band dominates its rows against the start's radii plus its rows against the earlier
charges. Then from EVERY such start every visited pre-activation deviation lies within its band and
every selector with no gate on its band's ball reads the base's mode. It is `on_region` at the chain
with the start prepended as a stage: nothing in `ChainPass` or `on_region` changes. -/
theorem on_region_from (n : ℕ) (x : α) (B c : ℕ → ι → ℝ) (row0 : ℕ → ι → ι → ℝ) (r : ι → ℝ)
    (hrow0 : ∀ k ≤ n, ∀ i ∈ P.C, ∀ y,
      P.pre k i (flow (fun k => P.ref k) k 0 y) = ∑ l ∈ P.C, row0 k i l * P.coord l y)
    (hrow : ∀ k ≤ n, ∀ i ∈ P.C, ∀ j < k, ∀ y,
      P.pre k i (flow (fun k => P.ref k) k (j + 1) y) = ∑ l ∈ P.C, P.row k i j l * P.coord l y)
    (hr : ∀ l ∈ P.C, |P.coord l x| ≤ r l)
    (hB : ∀ k ≤ n, ∀ i ∈ P.C, (∑ l ∈ P.C, |row0 k i l| * r l) + P.bandOf c k i ≤ B k i)
    (hcharge : ∀ k < n, ∀ y, (∀ l ∈ P.C, |P.pre k l y| ≤ B k l) →
      ∀ i ∈ P.C, |P.coord i (P.ref k y - P.dev k y)| ≤ c k i) :
    (∀ k ≤ n, ∀ i ∈ P.C, |P.pre k i (flow P.dev k 0 x)| ≤ B k i) ∧
      (∀ k ≤ n, ∀ i ∈ P.C,
        NoGateOn (P.sel k i) (P.ideal k i) (Metric.closedBall (P.ideal k i) (B k i)) →
          P.sel k i (P.ideal k i + P.pre k i (flow P.dev k 0 x)) = P.sel k i (P.ideal k i)) := by
  have eref : (fun k => ((P.withStart x row0).ref k : α → α)) =
      prependStage (AddMonoidHom.id α : α → α) (fun k => (P.ref k : α → α)) := by
    funext k
    cases k <;> rfl
  have h1 : ∀ k ≤ n + 1, ∀ i ∈ (P.withStart x row0).C, ∀ j < k, ∀ y,
      (P.withStart x row0).pre k i (flow (fun k => (P.withStart x row0).ref k) k (j + 1) y) =
        ∑ l ∈ (P.withStart x row0).C, (P.withStart x row0).row k i j l * (P.withStart x row0).coord l y := by
    intro k hk i hi j hj y
    cases k with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ k =>
        rw [eref, flow_prepend]
        cases j with
        | zero => exact hrow0 k (by omega) i hi y
        | succ j => exact hrow k (by omega) i hi j (by omega) y
  have h2 : ∀ k ≤ n + 1, ∀ i ∈ (P.withStart x row0).C,
      (P.withStart x row0).bandOf (prependStage r c) k i ≤ prependStage (fun _ => (0 : ℝ)) B k i := by
    intro k hk i hi
    cases k with
    | zero =>
        unfold bandOf
        rw [Finset.sum_range_zero]
        exact le_rfl
    | succ k =>
        unfold bandOf
        rw [Finset.sum_range_succ', add_comm]
        exact hB k (by omega) i hi
  have h3 : ∀ k < n + 1, ∀ y,
      (∀ l ∈ (P.withStart x row0).C, |(P.withStart x row0).pre k l y| ≤ prependStage (fun _ => (0 : ℝ)) B k l) →
      ∀ i ∈ (P.withStart x row0).C,
        |(P.withStart x row0).coord i ((P.withStart x row0).ref k y - (P.withStart x row0).dev k y)| ≤
          prependStage r c k i := by
    intro k hk y hy i hi
    cases k with
    | zero =>
        show |P.coord i (y - (y + x))| ≤ r i
        rw [show y - (y + x) = -x by abel, map_neg, abs_neg]
        exact hr i hi
    | succ k => exact hcharge k (by omega) y hy i hi
  have key := (P.withStart x row0).on_region (n + 1) (prependStage (fun _ => (0 : ℝ)) B)
    (prependStage r c) h1 h2 h3
  have hflow : ∀ k, flow (P.withStart x row0).dev (k + 1) 0 0 = flow P.dev k 0 x := by
    intro k
    show flow (prependStage (fun y => y + x) P.dev) (k + 1) 0 0 = _
    rw [flow_prepend_zero, zero_add]
  refine ⟨fun k hk i hi => ?_, fun k hk i hi hno => ?_⟩
  · have h := key.1 (k + 1) (by omega) i hi
    rw [hflow] at h
    exact h
  · have h := key.2 (k + 1) (by omega) i hi hno
    rw [hflow] at h
    exact h

end SoundBand.ChainPass

/-- The box of ORIGINALS (lane ROOT3's 1.4): a family of chains `P c` sharing one table, each from
the zero deviation. It is `on_region` under a quantifier; no new mathematics. -/
theorem SoundBand.on_region_family {α ι M X : Type*} [AddCommGroup α] (P : X → SoundBand.ChainPass α ι M)
    (box : Set X) (n : ℕ) (B c : ℕ → ι → ℝ)
    (hrow : ∀ x ∈ box, ∀ k ≤ n, ∀ i ∈ (P x).C, ∀ j < k, ∀ y,
      (P x).pre k i (flow (fun k => (P x).ref k) k (j + 1) y) =
        ∑ l ∈ (P x).C, (P x).row k i j l * (P x).coord l y)
    (hB : ∀ x ∈ box, ∀ k ≤ n, ∀ i ∈ (P x).C, (P x).bandOf c k i ≤ B k i)
    (hcharge : ∀ x ∈ box, ∀ k < n, ∀ y, (∀ l ∈ (P x).C, |(P x).pre k l y| ≤ B k l) →
      ∀ i ∈ (P x).C, |(P x).coord i ((P x).ref k y - (P x).dev k y)| ≤ c k i) :
    ∀ x ∈ box, (∀ k ≤ n, ∀ i ∈ (P x).C, |(P x).pre k i (flow (P x).dev k 0 0)| ≤ B k i) ∧
      (∀ k ≤ n, ∀ i ∈ (P x).C,
        NoGateOn ((P x).sel k i) ((P x).ideal k i) (Metric.closedBall ((P x).ideal k i) (B k i)) →
          (P x).sel k i ((P x).ideal k i + (P x).pre k i (flow (P x).dev k 0 0)) =
            (P x).sel k i ((P x).ideal k i)) :=
  fun x hx => (P x).on_region n B c (hrow x hx) (hB x hx) (hcharge x hx)

end VerificationKernel.Mechanics.Recovered
