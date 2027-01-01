import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Native Algebra

Exact identities for finite arithmetic contacts, normalized ratios, products and contractions.
-/

section

/-!
## Algebra of the native operations used by recovered-computation proofs

Assistant-level encoding of the recovered-computation units of layers L1–L3 and
L5 whose content is an exact identity or inequality over an ordered field
(`developments/RECOVERED_COMPUTATION_FORMALIZATION.md`;
`registry/RECOVERED_COMPUTATION_UNITS.json`).  Each statement here is the
general lemma that a source instance instantiates with exact coefficients; the
instance's numbers are checked by the certificate kernel
the companion Python certificate engine, never here.

Units: `RC-Q1` (append law), `RC-X4` (the normalized response is not
sufficient state), `RC-Q3` (query split), `RC-Q5` (bilateral product),
`RC-G-PROD1` (one-sided product), `RC-G-DC` (ReLU as a difference of convex
parts), `RC-G-RAT` (the Bernstein-ratio bound), `RC-G-SLACK` (the cone's square
completion), `RC-J3` (left-nullspace conservation), `RC-G-RANK` (triangular
full rank), `RC-G-JOIN` (join before support, with its strictness witness),
`RC-X2` (independent guard testing breaks conservation).
-/

namespace VerificationKernel.Mechanics.Recovered

open Finset

section Field

variable {K : Type*} [Field K]

/-- **Append law** (`RC-Q1`, the release's `eq:append`).  Appending a record of
mass `w` and payload `v` to a memory of mass `Z` and moment `Y` moves the
normalized response by `w / (Z + w)` times the payload's deviation. -/
theorem append_response (Z Y w v : K) (hZ : Z ≠ 0) (hZw : Z + w ≠ 0) :
    (Y + w * v) / (Z + w) - Y / Z = w / (Z + w) * (v - Y / Z) := by
  field_simp
  ring

/-- **Query split** (`RC-Q3`).  At one query, the response change of two
memories is the moment change less the old response times the mass change,
over the new mass. -/
theorem query_split (Z Y dZ dY : K) (hZ : Z ≠ 0) (hZ' : Z + dZ ≠ 0) :
    (Y + dY) / (Z + dZ) - Y / Z = (dY - Y / Z * dZ) / (Z + dZ) := by
  field_simp
  ring

/-- **One-sided product identity** (`RC-G-PROD1`): `a'T' - aT = a'(T' - T) +
(a' - a)T`.  The current coefficient times the change is not the change of the
product; the remainder is the coefficient change on the old value. -/
theorem one_sided_product (a a' T T' : K) :
    a' * T' - a * T = a' * (T' - T) + (a' - a) * T := by
  ring

/-- **Bilateral product identity** (`RC-Q5`, the release's `eq:bilateral`). -/
theorem bilateral_product [CharZero K] {ι : Type*} (s : Finset ι) (p p' v v' : ι → K) :
    ∑ i ∈ s, p' i * v' i - ∑ i ∈ s, p i * v i =
      ∑ i ∈ s, (p' i + p i) / 2 * (v' i - v i) + ∑ i ∈ s, (p' i - p i) * ((v' i + v i) / 2) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Square completion of the cone certificate** (`RC-G-SLACK`). -/
theorem cone_square_completion (ρ F Kc : K) (hρ : ρ ≠ 0) :
    (ρ * F + Kc / ρ) ^ 2 - 4 * Kc * F = (ρ * F - Kc / ρ) ^ 2 := by
  field_simp
  ring

end Field

/-- **The normalized response is not sufficient state** (`RC-X4`).  Two
memories with masses 1 and 2 both return 1; appending mass 1 with payload 0
gives 1/2 and 2/3. -/
theorem response_not_sufficient :
    (1 : ℚ) / 1 = 2 / 2 ∧ (1 + 1 * 0 : ℚ) / (1 + 1) = 1 / 2 ∧ (2 + 1 * 0 : ℚ) / (2 + 1) = 2 / 3 ∧
      (1 : ℚ) / 2 ≠ 2 / 3 := by
  norm_num

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **ReLU as a difference of convex parts** (`RC-G-DC`, the release-era SCV3–SCV5).
`max (u - v) 0 = max u v - v`, so a readout `t = u - v` of two nondecreasing
parts has `ReLU t` equal to a nondecreasing part minus another. -/
theorem relu_sub_eq_max_sub (u v : K) : max (u - v) 0 = max u v - v := by
  rw [← max_sub_sub_right, sub_self]

omit [Field K] [IsStrictOrderedRing K] in
/-- Monotonicity of the convex part used by the box bound (`RC-G-DC`). -/
theorem max_mono_parts {u u' v v' : K} (hu : u ≤ u') (hv : v ≤ v') : max u v ≤ max u' v' :=
  max_le_max hu hv

/-- **The Bernstein-ratio bound** (`RC-G-RAT`).  If every denominator weight
`d k` is positive, every basis value `B k` is nonnegative and their pairing is
positive, then the rational value lies above any common lower bound `m` of the
ratios `n k / d k` (the upper bound is symmetric).  A positive denominator alone
does not supply the hypothesis `∀ k, 0 < d k`. -/
theorem ratio_lower_bound {ι : Type*} (s : Finset ι) (n d B : ι → K) (m : K)
    (hd : ∀ k ∈ s, 0 < d k) (hB : ∀ k ∈ s, 0 ≤ B k) (hm : ∀ k ∈ s, m ≤ n k / d k)
    (hpos : 0 < ∑ k ∈ s, d k * B k) :
    m ≤ (∑ k ∈ s, n k * B k) / ∑ k ∈ s, d k * B k := by
  rw [le_div_iff₀ hpos, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h1 : m * d k ≤ n k := (le_div_iff₀ (hd k hk)).1 (hm k hk)
  calc m * (d k * B k) = (m * d k) * B k := by ring
    _ ≤ n k * B k := mul_le_mul_of_nonneg_right h1 (hB k hk)

theorem ratio_upper_bound {ι : Type*} (s : Finset ι) (n d B : ι → K) (M : K)
    (hd : ∀ k ∈ s, 0 < d k) (hB : ∀ k ∈ s, 0 ≤ B k) (hM : ∀ k ∈ s, n k / d k ≤ M)
    (hpos : 0 < ∑ k ∈ s, d k * B k) :
    (∑ k ∈ s, n k * B k) / ∑ k ∈ s, d k * B k ≤ M := by
  rw [div_le_iff₀ hpos, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h1 : n k ≤ M * d k := (div_le_iff₀ (hd k hk)).1 (hM k hk)
  calc n k * B k ≤ (M * d k) * B k := mul_le_mul_of_nonneg_right h1 (hB k hk)
    _ = M * (d k * B k) := by ring

/-- **Join before support** (`RC-G-JOIN`): a joint linear read is bounded by the
separate supports, `|∑ v_i c_i| ≤ ∑ |v_i| |c_i|`. -/
theorem joint_le_separate {ι : Type*} (s : Finset ι) (v c : ι → K) :
    |∑ i ∈ s, v i * c i| ≤ ∑ i ∈ s, |v i| * |c i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => abs_mul _ _

end Ordered

/-- The separate-support bound is strict on a shared source: `c = (1, -1)`,
`v = (1, 1)` joins to 0 while the separate supports give 2 (`RC-G-JOIN`, `RC-X5`). -/
theorem joint_strict_witness :
    |(1 : ℚ) * 1 + 1 * (-1)| = 0 ∧ |(1 : ℚ)| * |1| + |(1 : ℚ)| * |-1| = 2 := by
  norm_num

/-- **Independent guard testing breaks conservation** (`RC-X2`): two costs of 2
tested independently against capacity 3 are each admitted, and granting both
leaves `-1`. -/
theorem independent_guards_overdraw :
    (2 : ℤ) ≤ 3 ∧ (2 : ℤ) ≤ 3 ∧ (3 : ℤ) - 2 - 2 = -1 ∧ ¬ ((2 : ℤ) ≤ 3 - 2) := by
  decide

section Matrix

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n]

/-- **Left-nullspace conservation** (`RC-J3`, the release's §joins): if
`λ M = 0` then every transfer `x' = x + M u` preserves `λ · x`. -/
theorem left_null_conserves (M : Matrix m n R) (lam : m → R) (x : m → R) (u : n → R)
    (h : Matrix.vecMul lam M = 0) :
    lam ⬝ᵥ (x + M.mulVec u) = lam ⬝ᵥ x := by
  rw [dotProduct_add, Matrix.dotProduct_mulVec, h, zero_dotProduct, add_zero]

end Matrix

/-- **Triangular full rank** (`RC-G-RANK`, the frame obstruction's PF-A): a
lower-triangular matrix over a field with no zero on its diagonal has nonzero
determinant, so it is invertible. -/
theorem lowerTriangular_det_ne_zero {K : Type*} [Field K] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) K) (hM : M.BlockTriangular OrderDual.toDual)
    (hdiag : ∀ i, M i i ≠ 0) : M.det ≠ 0 := by
  rw [Matrix.det_of_lowerTriangular M hM]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hdiag i

end VerificationKernel.Mechanics.Recovered

end
