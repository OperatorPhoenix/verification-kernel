import VerificationKernel.Kernel.Consumer.NativeRegion

/-!
Extracted floor-decision extension module cut strictly to the four declarations
unowned in kernel 2.11.8 (`family_decision_of_fan`, `read_fan_from`, `gap_from_base`,
`SoundBand.ChainPass.onestep_table`). The six declarations already landed in kernel 2.11.8
(`firstMax_mem_of_gap_bounds`, `floor_decision`, `devFrom`, `devFrom_flow`,
`at_point_of_envelope`, `on_region_band_of_envelope`) and the planted `1 = 2` control are omitted.
-/

namespace VerificationKernel.Mechanics.Recovered

open Finset

section FloorDecisionExt

variable {ι : Type*} [LinearOrder ι]

/-- **The one-sided decision over a family.** Each member `y` of a family carries its own roster `L y` holding `a` and
its own scores; its gap from `a` to each rival is a base value `g b`, plus a signed value `lin y b`, plus a rest within
`rem b`. Where the base value plus the signed value clears the rest's bound, the member's first maximum is `a`. No
base gap is asked to be positive, and the family is any set. -/
theorem family_decision_of_fan {X : Type*} (S : Set X) (τ : X → ι → ℝ) (L : X → Finset ι) (a : ι)
    (g : ι → ℝ) (lin rest : X → ι → ℝ) (rem : ι → ℝ)
    (ha : ∀ y ∈ S, a ∈ L y)
    (fan : ∀ y ∈ S, ∀ b ∈ L y, b ≠ a → τ y a - τ y b = g b + lin y b + rest y b)
    (hrem : ∀ y ∈ S, ∀ b ∈ L y, b ≠ a → |rest y b| ≤ rem b)
    (earlier : ∀ y ∈ S, ∀ b ∈ L y, b < a → rem b < g b + lin y b)
    (later : ∀ y ∈ S, ∀ b ∈ L y, a < b → rem b ≤ g b + lin y b) :
    ∀ y ∈ S, firstMax (τ y) (L y) = some a := by
  intro y hy
  refine firstMax_eq_some_of_gap_bounds (ha y hy) (fun b => g b + lin y b - rem b) (fun b hb hba => ?_)
    (fun b hb hlt => ?_) (fun b hb hgt => ?_)
  · have c := (abs_le.1 (hrem y hy b hb hba)).1
    rw [fan y hy b hb hba]
    linarith
  · have := earlier y hy b hb hlt
    show 0 < g b + lin y b - rem b
    linarith
  · have := later y hy b hb hgt
    show 0 ≤ g b + lin y b - rem b
    linarith

end FloorDecisionExt

section FromAStartExt

variable {α : Type*} [AddCommGroup α]

/-- **The read from a start, signed.** For deviation stages `f`, additive reference stages `g` and ANY start `d`, a
read of the run from `d` is the read of the reference's run of `d` (a VALUE: the reference's row at the start) less the
reads of the injections carried by the reference suffix. It is the root's `flow_sub_telescope_additive` read by `read`;
`reference_read_fan` is its case at the zero start. -/
theorem read_fan_from (f : ℕ → α → α) (g : ℕ → α →+ α) (n : ℕ) (d : α) (read : α →+ ℝ) :
    read (flow f n 0 d) = read (flow (fun k => g k) n 0 d) -
      ∑ k ∈ range n, read (flow (fun k => g k) n (k + 1) (g k (flow f k 0 d) - f k (flow f k 0 d))) := by
  have h := flow_sub_telescope_additive f g n d
  have h' : flow f n 0 d = flow (fun k => g k) n 0 d -
      ∑ k ∈ range n, flow (fun k => g k) n (k + 1) (g k (flow f k 0 d) - f k (flow f k 0 d)) := by
    rw [← h]
    abel
  rw [h', map_sub, map_sum]

/-- **A read at a neighbour from the base.** For one stage family `I` (the ideal against itself: an input change and
no dialect) and any additive reference: the read at `x + d` is the read at `x`, plus the reference's row at `d` as a
value, less the carried injections of `I` between the two runs about the reference. -/
theorem gap_from_base (I : ℕ → α → α) (g : ℕ → α →+ α) (n : ℕ) (x d : α) (read : α →+ ℝ) :
    read (flow I n 0 (x + d)) = read (flow I n 0 x) + read (flow (fun k => g k) n 0 d) -
      ∑ k ∈ range n, read (flow (fun k => g k) n (k + 1)
        (g k (flow (devFrom I I x) k 0 d) - devFrom I I x k (flow (devFrom I I x) k 0 d))) := by
  have h := read_fan_from (devFrom I I x) g n d read
  rw [devFrom_flow I I x d n, map_sub] at h
  linarith

end FromAStartExt

namespace SoundBand.ChainPass

variable {α ι M : Type*} [AddCommGroup α] (P : ChainPass α ι M)

/-- A band table by ONE-STEP rules alone: each stage carries the box of its bands into the next stage's box. No band
is asked to dominate a rows fan. -/
theorem onestep_table (n : ℕ) (B c : ℕ → ι → ℝ)
    (hrow : ∀ k ≤ n, ∀ i ∈ P.C, ∀ j < k, ∀ y,
      P.pre k i (flow (fun k => P.ref k) k (j + 1) y) = ∑ l ∈ P.C, P.row k i j l * P.coord l y)
    (hB0 : ∀ l ∈ P.C, 0 ≤ B 0 l)
    (hone : ∀ k < n, ∀ y, (∀ l ∈ P.C, |P.pre k l y| ≤ B k l) →
      ∀ i ∈ P.C, |P.pre (k + 1) i (P.dev k y)| ≤ B (k + 1) i)
    (hcharge : ∀ k < n, ∀ y, (∀ l ∈ P.C, |P.pre k l y| ≤ B k l) →
      ∀ i ∈ P.C, |P.coord i (P.ref k y - P.dev k y)| ≤ c k i) :
    (∀ k ≤ n, ∀ i ∈ P.C, |P.pre k i (flow P.dev k 0 0)| ≤ B k i) ∧
      (∀ k ≤ n, ∀ i ∈ P.C, |P.pre k i (flow P.dev k 0 0)| ≤ P.bandOf c k i) := by
  have h := P.at_point_of_envelope n c (fun k => {y | ∀ l ∈ P.C, |P.pre k l y| ≤ B k l}) hrow
    (by
      intro l hl
      show |P.pre 0 l 0| ≤ B 0 l
      rw [map_zero, abs_zero]
      exact hB0 l hl)
    (fun k hk y hy _ => hone k hk y hy)
    (fun k hk y hy i hi => hcharge k hk y hy i hi)
  exact ⟨fun k hk i hi => h.1 k hk i hi, h.2⟩

end SoundBand.ChainPass

end VerificationKernel.Mechanics.Recovered
