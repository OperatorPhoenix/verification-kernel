import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extrema

Compare common and separate extrema on their declared carrier, and bound linear objectives with an explicit dual witness.
-/

section

/-! Arbitrary-carrier join slack and weak duality. The finite-family sum is
retained; the source carrier need not be finite, compact, or topological.
Attainment and finite upper bounds are explicit, not supplied by this file. -/
namespace VerificationKernel.Mechanics.Recovered.GeneralLawExtrema
open Finset

variable {I X : Type*} [Fintype I]

/-- The midpoint encloses every scalar in a supplied interval with half its
width. This is a real-valued statement, not a native rounding contract. -/
theorem scalar_midpoint_bound (lo hi x : ℝ) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    |x-(lo+hi)/2| ≤ (hi-lo)/2 := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- No scalar center improves on half the distance between two attained ends. -/
theorem scalar_center_lower (lo hi center : ℝ) :
    (hi-lo)/2 ≤ max |lo-center| |hi-center| := by
  have left := neg_le_abs (lo-center)
  have right := le_abs_self (hi-center)
  have lower := le_max_left |lo-center| |hi-center|
  have upper := le_max_right |lo-center| |hi-center|
  linarith

/-- With attained scalar extrema, a uniform approximation exists exactly at
allowances at least half the range. The midpoint supplies the optimal witness.
The carrier need not be finite when its extrema are supplied. -/
theorem scalar_uniform_center_iff (f : X → ℝ) (xmin xmax : X)
    (hmin : ∀ x, f xmin ≤ f x) (hmax : ∀ x, f x ≤ f xmax) (ε : ℝ) :
    (∃ center : ℝ, ∀ x, |f x-center| ≤ ε) ↔ (f xmax-f xmin)/2 ≤ ε := by
  constructor
  · rintro ⟨center, bound⟩
    exact (scalar_center_lower (f xmin) (f xmax) center).trans
      (max_le (bound xmin) (bound xmax))
  · intro budget
    exact ⟨(f xmin+f xmax)/2, fun x =>
      (scalar_midpoint_bound _ _ _ (hmin x) (hmax x)).trans budget⟩

theorem deficit_identity (f : I → X → ℝ) (M : I → ℝ) (x : X) :
    (∑ i, M i) - (∑ i, f i x) = ∑ i, (M i - f i x) := by
  rw [sum_sub_distrib]

theorem joint_bound (f : I → X → ℝ) (M : I → ℝ)
    (h : ∀ i x, f i x ≤ M i) (x : X) :
    ∑ i, f i x ≤ ∑ i, M i := sum_le_sum (fun i _ => h i x)

theorem deficit_zero_iff (f : I → X → ℝ) (M : I → ℝ)
    (h : ∀ i x, f i x ≤ M i) (x : X) :
    (∑ i, M i) - (∑ i, f i x) = 0 ↔ ∀ i, f i x = M i := by
  rw [sub_eq_zero, eq_comm]
  simpa using (sum_eq_sum_iff_of_le (s := univ) (fun i _ => h i x))

/-- A joint maximum reaches the sum of the individual bounds exactly when one
source attains all active bounds. Order duality gives the minimum version. -/
theorem attained_sum_eq_bound_iff {J Y A : Type*} [AddCommMonoid A] [PartialOrder A]
    [IsOrderedCancelAddMonoid A] (s : Finset J) (f : J → Y → A) (bound : J → A)
    {best : A} (hbound : ∀ y i, i ∈ s → f i y ≤ bound i)
    (hbest : IsGreatest (Set.range (fun y => ∑ i ∈ s, f i y)) best) :
    best = ∑ i ∈ s, bound i ↔ ∃ y, ∀ i ∈ s, f i y = bound i := by
  obtain ⟨⟨w, hw⟩, hmax⟩ := hbest
  constructor
  · intro sharp
    exact ⟨w, (sum_eq_sum_iff_of_le (hbound w)).mp (hw.trans sharp)⟩
  · rintro ⟨y, hy⟩
    exact le_antisymm (hw ▸ sum_le_sum (hbound w))
      ((sum_congr rfl hy).symm.le.trans (hmax (Set.mem_range_self y)))

/-- A supplied joint maximizer minimizes the complete deficit. This includes
all nonempty compact continuous carriers, but also noncompact attained cases. -/
theorem joint_maximizer_minimizes_deficit (f : I → X → ℝ) (M : I → ℝ)
    (xstar : X) (hs : ∀ x, (∑ i, f i x) ≤ ∑ i, f i xstar) :
    ∀ x, (∑ i, (M i - f i xstar)) ≤ ∑ i, (M i - f i x) := by
  intro x
  rw [← deficit_identity, ← deficit_identity]
  exact sub_le_sub_left (hs x) _

theorem attained_join_zero_iff (f : I → X → ℝ) (M : I → ℝ)
    (h : ∀ i x, f i x ≤ M i) (xstar : X)
    (hs : ∀ x, (∑ i, f i x) ≤ ∑ i, f i xstar) :
    (∑ i, M i) - (∑ i, f i xstar) = 0 ↔ ∃ x, ∀ i, f i x = M i := by
  rw [sub_eq_zero, eq_comm]
  simpa using attained_sum_eq_bound_iff univ f M (fun x i _ => h i x)
    (best := ∑ i, f i xstar) ⟨⟨xstar, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hs x⟩

/-- Sup/inf version without attainment. IsLUB/IsGLB exclude the misleading
default values of real sSup/sInf for empty or unbounded sets. -/
theorem lub_to_deficit_glb (f : X → ℝ) (U B : ℝ)
    (h : IsLUB (Set.range f) U) :
    IsGLB (Set.range (fun x => B-f x)) (B-U) := by
  constructor
  · rintro v ⟨x, rfl⟩
    exact sub_le_sub_left (h.1 (Set.mem_range_self x)) B
  · intro l hl
    have hu : U ≤ B-l := h.2 (by
      rintro v ⟨x, rfl⟩
      have hx := hl (Set.mem_range_self (f := fun x => B-f x) x)
      linarith)
    linarith

/-- The full R4(b) sup/inf identity on an arbitrary source carrier.
All suprema are finite real least upper bounds; no maximizer is assumed. -/
theorem join_slack_of_lubs (f : I → X → ℝ) (M : I → ℝ) (U : ℝ)
    (hm : ∀ i, IsLUB (Set.range (f i)) (M i))
    (hu : IsLUB (Set.range (fun x => ∑ i, f i x)) U) :
    0 ≤ (∑ i, M i)-U ∧
      IsGLB (Set.range (fun x => ∑ i, (M i-f i x))) ((∑ i, M i)-U) := by
  have hb : ∀ i x, f i x ≤ M i := fun i x => (hm i).1 (Set.mem_range_self x)
  constructor
  · apply sub_nonneg.mpr
    apply hu.2
    rintro v ⟨x, rfl⟩
    exact joint_bound f M hb x
  · have h := lub_to_deficit_glb (fun x => ∑ i, f i x) U (∑ i, M i) hu
    simpa only [sum_sub_distrib] using h

theorem dual_slack (F : X → ℝ) (G : I → X → ℝ) (lam : I → ℝ)
    (U : ℝ) (x : X) :
    U - F x = (U - (F x + ∑ i, lam i * G i x)) + ∑ i, lam i * G i x := by
  ring

theorem weak_duality (F : X → ℝ) (G : I → X → ℝ) (lam : I → ℝ)
    (U : ℝ) (x : X) (hl : ∀ i, 0 ≤ lam i) (hg : ∀ i, 0 ≤ G i x)
    (hu : F x + ∑ i, lam i * G i x ≤ U) :
    F x ≤ U ∧ 0 ≤ U - (F x + ∑ i, lam i * G i x) ∧
    0 ≤ ∑ i, lam i * G i x := by
  have hp : 0 ≤ ∑ i, lam i * G i x := sum_nonneg (fun i _ => mul_nonneg (hl i) (hg i))
  exact ⟨by linarith, by linarith, hp⟩

theorem supremum_weak_duality (F : X → ℝ) (G : I → X → ℝ) (lam : I → ℝ)
    (U : ℝ) (x : X) (hl : ∀ i, 0 ≤ lam i) (hg : ∀ i, 0 ≤ G i x)
    (hu : IsLUB (Set.range (fun y => F y + ∑ i, lam i * G i y)) U) : F x ≤ U :=
  (weak_duality F G lam U x hl hg (hu.1 (Set.mem_range_self x))).1

/-- Corrected N6: the radius is nonnegative. -/
theorem square_radius {v J r : ℝ} (hr : 0 ≤ r) (h : (v-J)^2 ≤ r^2) :
    J-r ≤ v ∧ v ≤ J+r := by
  constructor <;> nlinarith [sq_nonneg (v-J-r), sq_nonneg (v-J+r)]

end VerificationKernel.Mechanics.Recovered.GeneralLawExtrema

end

section

/-!
## Weak-duality certificates for linear bounds

Assistant-level encoding of three recovered-computation units of the
2026-10-31 reconciliation (`reviews/recovered-computation-2026-10-31/`;
formalization queue item 5), over any linearly ordered field (`ℚ` in every use,
dyadic replay included):

* `RC-G-POLY-SUPPORT` — the support calculus.  (i) The box support
  `H(r) = ∑ (r_j⁺ l_j - r_j⁻ u_j)`, equal to `∑ min(r_j l_j, r_j u_j)` and to
  `r·l - (u - l)·(-r)₊` on a box with `l ≤ u`, with its exact slack
  (`box_exact_slack`), the bound (`boxSupport_le`), attainment at a vertex
  (`boxSupport_attained`) and the resulting iff for an affine read of a box
  (`box_lower_iff`, which is (vii)'s row test); (ii)–(iii) a convex combination
  reads at least the least vertex read (`convex_weights_inf_le`,
  `hull_read_inf_le`); (iv) supports add over a Minkowski sum and scale by a
  nonnegative factor (`isLeast_image_add`, `isLeast_image_smul`); (vi) the width
  ceiling (`width_ceiling_lower`, `width_ceiling_upper`).
* `RC-G-PRICED-DUAL` — priced-row weak duality on a box in the exact-slack form
  (`priced_exact_slack`, `priced_weak_duality`): for ANY signed prices `w`,
  `a·x = Φ(w) + (nonnegative slacks)` with `Φ(w) = B(w) + H(a - wM)`.  The
  feasibility hypotheses are sign-conditional, so a row (or coordinate) with an
  infinite side carries a price only of the finite side's sign, as the
  reconciliation states; `w = 0` is always valid (`pricedBound_zero`).  The
  one-variable certificate is `lower_envelope_le_certificate`.
* `RC-G-BOX-SUM` — the box-and-sum polytope.  (a) the threshold identity
  `∑ a_s P_s = B_θ(S) + σ_θ(P)` for every `θ` with `σ_θ ≥ 0`
  (`threshold_exact_slack`, `threshold_le`); (b) strong duality: some threshold
  `θ` and some feasible `P` have `σ_θ(P) = 0` (`threshold_attained`), so
  `max_θ B_θ(S) = min a·P` whenever `∑ l ≤ S ≤ ∑ u`.  The proof picks the least
  coefficient value whose filled capacity reaches `S` and spreads the remainder
  over its ties, the greedy fill in closed form.

Parts not encoded here: POLY-SUPPORT (v) (class totals) and BOX-SUM (c)–(d)
(the weighted change of variables and the min-plus recursion).
-/

namespace VerificationKernel.Mechanics.Recovered

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section Coordinate

/-- **One coordinate's exact slack**: `r x = (r⁺ l - r⁻ u) + r⁺ (x - l) + r⁻ (u - x)`. -/
theorem coord_split (r x l u : K) :
    r * x = (max r 0 * l - max (-r) 0 * u) + max r 0 * (x - l) + max (-r) 0 * (u - x) := by
  calc
    r * x = (max r 0 - max (-r) 0) * x :=
      congrArg (fun z : K => z * x) (posPart_sub_negPart r).symm
    _ = _ := by ring

/-- The two slack terms of a coordinate are nonnegative when the coordinate
respects the side its coefficient's sign selects. -/
theorem coord_slack_nonneg {r x l u : K} (hlo : 0 < r → l ≤ x) (hhi : r < 0 → x ≤ u) :
    0 ≤ max r 0 * (x - l) + max (-r) 0 * (u - x) := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.2 h.le)]
    nlinarith [sub_nonneg.2 (hhi h)]
  · subst h; simp
  · rw [max_eq_left h.le, max_eq_right (neg_nonpos.2 h.le)]
    nlinarith [sub_nonneg.2 (hlo h)]

/-- Reading the coordinate split at the lower endpoint gives the anchored support form. -/
theorem coord_support_eq_sub (r l u : K) :
    max r 0 * l - max (-r) 0 * u = r * l - (u-l) * max (-r) 0 := by
  apply eq_sub_iff_add_eq.mpr
  simpa only [sub_self, mul_zero, add_zero, mul_comm (u-l)] using (coord_split r l l u).symm

/-- On a coordinate interval `l ≤ u` the selected endpoint value is the
smaller endpoint product. -/
theorem coord_support_eq_min (r : K) {l u : K} (hlu : l ≤ u) :
    max r 0 * l - max (-r) 0 * u = min (r * l) (r * u) := by
  rcases le_total 0 r with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h),
      min_eq_left (mul_le_mul_of_nonneg_left hlu h)]; ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h),
      min_eq_right (mul_le_mul_of_nonpos_left hlu h)]; ring

end Coordinate

section Box

variable {ι : Type*}

/-- **The box support** `H(r) = ∑_j (r_j⁺ l_j - r_j⁻ u_j)` (`RC-G-POLY-SUPPORT`
(i)): the least value of `r · x` on the box `l ≤ x ≤ u`. -/
def boxSupport (s : Finset ι) (r l u : ι → K) : K :=
  ∑ j ∈ s, (max (r j) 0 * l j - max (-r j) 0 * u j)

theorem boxSupport_eq_sum_min (s : Finset ι) (r : ι → K) {l u : ι → K}
    (hlu : ∀ j ∈ s, l j ≤ u j) :
    boxSupport s r l u = ∑ j ∈ s, min (r j * l j) (r j * u j) :=
  Finset.sum_congr rfl fun j hj => coord_support_eq_min (r j) (hlu j hj)

/-- The support's second form, `r · l - (u - l) · (-r)₊`. -/
theorem boxSupport_eq_sub (s : Finset ι) (r l u : ι → K) :
    boxSupport s r l u = ∑ j ∈ s, r j * l j - ∑ j ∈ s, (u j - l j) * max (-r j) 0 := by
  rw [boxSupport, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => coord_support_eq_sub (r j) (l j) (u j)

/-- **The box's exact slack** (`RC-G-POLY-SUPPORT` (i)). -/
theorem box_exact_slack (s : Finset ι) (r x l u : ι → K) :
    ∑ j ∈ s, r j * x j =
      boxSupport s r l u + ∑ j ∈ s, (max (r j) 0 * (x j - l j) + max (-r j) 0 * (u j - x j)) := by
  rw [boxSupport, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [coord_split (r j) (x j) (l j) (u j)]; ring

/-- **The box support bounds the read** under sign-conditional feasibility: a
coordinate need only respect the side its coefficient's sign selects (so the
other side may be infinite). -/
theorem boxSupport_le {s : Finset ι} {r x l u : ι → K}
    (hlo : ∀ j ∈ s, 0 < r j → l j ≤ x j) (hhi : ∀ j ∈ s, r j < 0 → x j ≤ u j) :
    boxSupport s r l u ≤ ∑ j ∈ s, r j * x j := by
  rw [box_exact_slack s r x l u]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => coord_slack_nonneg (hlo j hj) (hhi j hj))

/-- **The box support is attained** at the vertex choosing `l_j` where
`r_j ≥ 0` and `u_j` where `r_j < 0`. -/
theorem boxSupport_attained (s : Finset ι) (r l u : ι → K) :
    ∑ j ∈ s, r j * (if 0 ≤ r j then l j else u j) = boxSupport s r l u := by
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  · rw [not_le] at h
    rw [max_eq_right h.le, max_eq_left (neg_nonneg.2 h.le)]; ring

/-- **An affine read of a box is bounded below by `c` iff its support is**
(`RC-G-POLY-SUPPORT` (i) and (vii)'s row test). -/
theorem box_lower_iff (s : Finset ι) (r : ι → K) {l u : ι → K} (hlu : ∀ j ∈ s, l j ≤ u j)
    (a c : K) :
    (∀ x : ι → K, (∀ j ∈ s, l j ≤ x j ∧ x j ≤ u j) → c ≤ a + ∑ j ∈ s, r j * x j) ↔
      c ≤ a + boxSupport s r l u := by
  constructor
  · intro h
    have hv := h (fun j => if 0 ≤ r j then l j else u j) fun j hj => by
      split_ifs
      · exact ⟨le_rfl, hlu j hj⟩
      · exact ⟨hlu j hj, le_rfl⟩
    rwa [boxSupport_attained] at hv
  · intro h x hx
    have := boxSupport_le (r := r) (fun j hj _ => (hx j hj).1) (fun j hj _ => (hx j hj).2)
    linarith

/-- **A convex combination reads at least its least read** (`RC-G-POLY-SUPPORT`
(ii): the simplex's support is the least coordinate, attained at a vertex). -/
theorem convex_weights_inf_le {s : Finset ι} (hs : s.Nonempty) (w q : ι → K)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    s.inf' hs q ≤ ∑ i ∈ s, w i * q i := by
  calc s.inf' hs q = ∑ i ∈ s, w i * s.inf' hs q := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ ∑ i ∈ s, w i * q i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Finset.inf'_le q hi) (hw i hi)

/-- The upper form: a convex combination reads at most its greatest read. -/
theorem convex_weights_le_sup {s : Finset ι} (hs : s.Nonempty) (w q : ι → K)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * q i ≤ s.sup' hs q := by
  calc ∑ i ∈ s, w i * q i ≤ ∑ i ∈ s, w i * s.sup' hs q :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Finset.le_sup' q hi) (hw i hi)
    _ = s.sup' hs q := by rw [← Finset.sum_mul, h1, one_mul]

/-- **The hull of finitely many points** (`RC-G-POLY-SUPPORT` (iii)): a read
of a convex combination of the points `v_i` is at least the least read
`min_i q · v_i`. -/
theorem hull_read_inf_le {n : Type*} [Fintype n] {s : Finset ι} (hs : s.Nonempty)
    (v : ι → n → K) (q : n → K) (w : ι → K) (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    s.inf' hs (fun i => q ⬝ᵥ v i) ≤ q ⬝ᵥ ∑ i ∈ s, w i • v i := by
  rw [dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  exact convex_weights_inf_le hs w _ hw h1

/-- **The width ceiling, lower endpoint** (`RC-G-POLY-SUPPORT` (vi)): replacing
the summand interval `[L_k, U_k]` of a sum of intervals by a nonempty
subinterval `[L', U']` raises the sum's lower endpoint by at most `U_k - L_k`. -/
theorem width_ceiling_lower [DecidableEq ι] {s : Finset ι} {k : ι} (hk : k ∈ s) (L U : ι → K)
    {L' U' : K} (hL : L k ≤ L') (hLU : L' ≤ U') (hU : U' ≤ U k) :
    0 ≤ ∑ j ∈ s, Function.update L k L' j - ∑ j ∈ s, L j ∧
      ∑ j ∈ s, Function.update L k L' j - ∑ j ∈ s, L j ≤ U k - L k := by
  have e : ∑ j ∈ s, Function.update L k L' j - ∑ j ∈ s, L j = L' - L k := by
    rw [Finset.sum_update_of_mem hk, Finset.sdiff_singleton_eq_erase,
      ← Finset.add_sum_erase s L hk]
    ring
  rw [e]
  constructor <;> linarith

/-- **The width ceiling, upper endpoint**: the sum's upper endpoint falls by at
most `U_k - L_k`. -/
theorem width_ceiling_upper [DecidableEq ι] {s : Finset ι} {k : ι} (hk : k ∈ s) (L U : ι → K)
    {L' U' : K} (hL : L k ≤ L') (hLU : L' ≤ U') (hU : U' ≤ U k) :
    -(U k - L k) ≤ ∑ j ∈ s, Function.update U k U' j - ∑ j ∈ s, U j ∧
      ∑ j ∈ s, Function.update U k U' j - ∑ j ∈ s, U j ≤ 0 := by
  have e : ∑ j ∈ s, Function.update U k U' j - ∑ j ∈ s, U j = U' - U k := by
    rw [Finset.sum_update_of_mem hk, Finset.sdiff_singleton_eq_erase,
      ← Finset.add_sum_erase s U hk]
    ring
  rw [e]
  constructor <;> linarith

end Box

section Minkowski

open Pointwise

variable {V : Type*} [AddCommGroup V] [Module K V]

omit [Module K V] in
/-- **Supports add over a Minkowski sum** (`RC-G-POLY-SUPPORT` (iv),
`h_{A+B} = h_A + h_B`), for any additive read `f`. -/
theorem isLeast_image_add (f : V →+ K) {A B : Set V} {m m' : K} (hA : IsLeast (f '' A) m)
    (hB : IsLeast (f '' B) m') : IsLeast (f '' (A + B)) (m + m') := by
  obtain ⟨⟨a, ha, rfl⟩, hAl⟩ := hA
  obtain ⟨⟨b, hb, rfl⟩, hBl⟩ := hB
  refine ⟨⟨a + b, Set.add_mem_add ha hb, map_add f a b⟩, ?_⟩
  rintro _ ⟨z, ⟨a', ha', b', hb', rfl⟩, rfl⟩
  rw [map_add]
  exact add_le_add (hAl ⟨a', ha', rfl⟩) (hBl ⟨b', hb', rfl⟩)

/-- **Supports scale by a nonnegative factor** (`h_{λA} = λ h_A`, `λ ≥ 0`). -/
theorem isLeast_image_smul (f : V →ₗ[K] K) {A : Set V} {m t : K} (ht : 0 ≤ t)
    (hA : IsLeast (f '' A) m) : IsLeast (f '' (t • A)) (t * m) := by
  obtain ⟨⟨a, ha, rfl⟩, hAl⟩ := hA
  refine ⟨⟨t • a, Set.smul_mem_smul_set ha, by rw [map_smul, smul_eq_mul]⟩, ?_⟩
  rintro _ ⟨z, ⟨a', ha', rfl⟩, rfl⟩
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hAl ⟨a', ha', rfl⟩) ht

end Minkowski

section Priced

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The rows' part of the priced bound, `B(w) = ∑_{w_i ≥ 0} w_i L_i + ∑_{w_i < 0} w_i U_i`. -/
def rowBound (w L U : m → K) : K :=
  ∑ i, (max (w i) 0 * L i - max (-w i) 0 * U i)

/-- **The priced bound** `Φ(w) = B(w) + H(a - w M)` (`RC-G-PRICED-DUAL`). -/
def pricedBound (M : Matrix m n K) (a : n → K) (w L U : m → K) (l u : n → K) : K :=
  rowBound w L U + boxSupport univ (a - Matrix.vecMul w M) l u

/-- **Priced-row exact slack** (`RC-G-PRICED-DUAL`).  For ANY signed prices
`w` and `r = a - w M`, `a · x` is the priced bound plus the row slacks
`w_i⁺ (M_i x - L_i) + w_i⁻ (U_i - M_i x)` plus the box slacks
`r_j⁺ (x_j - l_j) + r_j⁻ (u_j - x_j)`. -/
theorem priced_exact_slack (M : Matrix m n K) (a : n → K) (w L U : m → K) (l u x : n → K) :
    a ⬝ᵥ x = pricedBound M a w L U l u +
      ∑ i, (max (w i) 0 * ((M *ᵥ x) i - L i) + max (-w i) 0 * (U i - (M *ᵥ x) i)) +
      ∑ j, (max ((a - Matrix.vecMul w M) j) 0 * (x j - l j) +
        max (-(a - Matrix.vecMul w M) j) 0 * (u j - x j)) := by
  have hsplit : a ⬝ᵥ x = w ⬝ᵥ (M *ᵥ x) + (a - Matrix.vecMul w M) ⬝ᵥ x := by
    rw [sub_dotProduct, Matrix.dotProduct_mulVec]
    ring
  have hrow : w ⬝ᵥ (M *ᵥ x) = rowBound w L U +
      ∑ i, (max (w i) 0 * ((M *ᵥ x) i - L i) + max (-w i) 0 * (U i - (M *ᵥ x) i)) := by
    rw [rowBound, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [coord_split (w i) ((M *ᵥ x) i) (L i) (U i)]; ring
  have hbox := box_exact_slack univ (a - Matrix.vecMul w M) x l u
  rw [hsplit, hrow, pricedBound, dotProduct, hbox]
  ring

/-- **Priced-row weak duality** (`RC-G-PRICED-DUAL`).  If each row respects the
side its price's sign selects and each coordinate the side its reduced
coefficient's sign selects, then `Φ(w) ≤ a · x`.  A two-sided feasible point
(`L ≤ M x ≤ U`, `l ≤ x ≤ u`) satisfies the hypotheses for every `w`. -/
theorem priced_weak_duality {M : Matrix m n K} {a : n → K} {w L U : m → K} {l u x : n → K}
    (hrlo : ∀ i, 0 < w i → L i ≤ (M *ᵥ x) i) (hrhi : ∀ i, w i < 0 → (M *ᵥ x) i ≤ U i)
    (hblo : ∀ j, 0 < (a - Matrix.vecMul w M) j → l j ≤ x j)
    (hbhi : ∀ j, (a - Matrix.vecMul w M) j < 0 → x j ≤ u j) :
    pricedBound M a w L U l u ≤ a ⬝ᵥ x := by
  rw [priced_exact_slack M a w L U l u x, add_assoc]
  refine le_add_of_nonneg_right (add_nonneg ?_ ?_)
  · refine Finset.sum_nonneg fun i _ => ?_
    have h := coord_slack_nonneg (r := w i) (x := (M *ᵥ x) i) (hrlo i) (hrhi i)
    exact h
  · exact Finset.sum_nonneg fun j _ => coord_slack_nonneg (hblo j) (hbhi j)

/-- The two-sided form: on `L ≤ M x ≤ U`, `l ≤ x ≤ u`, every price gives a
valid bound. -/
theorem priced_weak_duality_of_mem {M : Matrix m n K} {a : n → K} {L U : m → K} {l u x : n → K}
    (hrow : ∀ i, L i ≤ (M *ᵥ x) i ∧ (M *ᵥ x) i ≤ U i) (hbox : ∀ j, l j ≤ x j ∧ x j ≤ u j)
    (w : m → K) : pricedBound M a w L U l u ≤ a ⬝ᵥ x :=
  priced_weak_duality (fun i _ => (hrow i).1) (fun i _ => (hrow i).2)
    (fun j _ => (hbox j).1) (fun j _ => (hbox j).2)

omit [IsStrictOrderedRing K] in
/-- The zero price is always valid: `Φ(0) = H(a)`. -/
theorem pricedBound_zero (M : Matrix m n K) (a : n → K) (L U : m → K) (l u : n → K) :
    pricedBound M a 0 L U l u = boxSupport univ a l u := by
  simp [pricedBound, rowBound]

end Priced

/-- **The one-variable certificate** (`RC-G-PRICED-DUAL`).  If convex weights
`c` annihilate the slopes, `∑ c_r m_r = 0`, then every value `y` below the
lower envelope `min_r (m_r λ + b_r)` at any `λ` is at most `∑ c_r b_r`; so
`max_λ min_r (m_r λ + b_r) ≤ ∑ c_r b_r`. -/
theorem lower_envelope_le_certificate {ι : Type*} (s : Finset ι) (mr b c : ι → K)
    (hc : ∀ r ∈ s, 0 ≤ c r) (hc1 : ∑ r ∈ s, c r = 1) (hm : ∑ r ∈ s, c r * mr r = 0)
    (t y : K) (hy : ∀ r ∈ s, y ≤ mr r * t + b r) : y ≤ ∑ r ∈ s, c r * b r := by
  calc y = ∑ r ∈ s, c r * y := by rw [← Finset.sum_mul, hc1, one_mul]
    _ ≤ ∑ r ∈ s, c r * (mr r * t + b r) :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hy r hr) (hc r hr)
    _ = t * ∑ r ∈ s, c r * mr r + ∑ r ∈ s, c r * b r := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ r ∈ s, c r * b r := by rw [hm, mul_zero, zero_add]

section BoxSum

variable {ι : Type*}

/-- **The threshold bound** `B_θ(S) = θ S + H(a - θ)` of the box-and-sum
polytope (`RC-G-BOX-SUM`). -/
def thresholdBound (s : Finset ι) (a l u : ι → K) (θ S : K) : K :=
  θ * S + boxSupport s (fun i => a i - θ) l u

/-- The threshold slack `σ_θ(P)`. -/
def thresholdSlack (s : Finset ι) (a l u P : ι → K) (θ : K) : K :=
  ∑ i ∈ s, (max (a i - θ) 0 * (P i - l i) + max (-(a i - θ)) 0 * (u i - P i))

/-- **The threshold identity** (`RC-G-BOX-SUM` (a)): on `∑ P = S`, for every
`θ`, `∑ a_s P_s = B_θ(S) + σ_θ(P)`. -/
theorem threshold_exact_slack (s : Finset ι) (a l u P : ι → K) (θ : K) {S : K}
    (hS : ∑ i ∈ s, P i = S) :
    ∑ i ∈ s, a i * P i = thresholdBound s a l u θ S + thresholdSlack s a l u P θ := by
  have h1 : ∑ i ∈ s, a i * P i = θ * ∑ i ∈ s, P i + ∑ i ∈ s, (a i - θ) * P i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, hS, box_exact_slack s (fun i => a i - θ) P l u, thresholdBound, thresholdSlack]
  ring

/-- **Every threshold bounds the box-and-sum read** (`RC-G-BOX-SUM` (a)). -/
theorem threshold_le {s : Finset ι} {a l u P : ι → K} {S : K}
    (hbox : ∀ i ∈ s, l i ≤ P i ∧ P i ≤ u i) (hS : ∑ i ∈ s, P i = S) (θ : K) :
    thresholdBound s a l u θ S ≤ ∑ i ∈ s, a i * P i := by
  rw [threshold_exact_slack s a l u P θ hS]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i hi =>
    coord_slack_nonneg (fun _ => (hbox i hi).1) (fun _ => (hbox i hi).2))

/-- Some coefficient value brackets `S` between the capacity filled strictly
below it and the capacity filled up to it. -/
theorem exists_threshold_bracket (s : Finset ι) (a l u : ι → K) {S : K}
    (hS1 : ∑ i ∈ s, l i ≤ S) (hS2 : S ≤ ∑ i ∈ s, u i) :
    ∃ θ : K, ∑ i ∈ s, (if a i < θ then u i else l i) ≤ S ∧
      S ≤ ∑ i ∈ s, (if a i ≤ θ then u i else l i) := by
  classical
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs
    simp only [Finset.sum_empty] at hS1 hS2 ⊢
    exact ⟨0, hS1, hS2⟩
  set high : K → K := fun θ => ∑ i ∈ s, (if a i ≤ θ then u i else l i) with hhigh
  set V := s.image a
  have hVne : V.Nonempty := hs.image a
  set G := V.filter fun θ => S ≤ high θ
  have hGne : G.Nonempty := by
    refine ⟨V.max' hVne, Finset.mem_filter.2 ⟨V.max'_mem hVne, ?_⟩⟩
    have : high (V.max' hVne) = ∑ i ∈ s, u i :=
      Finset.sum_congr rfl fun i hi => by
        rw [if_pos (V.le_max' (a i) (Finset.mem_image_of_mem a hi))]
    rw [this]
    exact hS2
  set θ := G.min' hGne
  have hθG := G.min'_mem hGne
  have hθhigh : S ≤ high θ := (Finset.mem_filter.1 hθG).2
  refine ⟨θ, ?_, hθhigh⟩
  by_contra hlow
  rw [not_le] at hlow
  set A := s.filter fun i => a i < θ
  rcases A.eq_empty_or_nonempty with hA | hA
  · have : ∑ i ∈ s, (if a i < θ then u i else l i) = ∑ i ∈ s, l i :=
      Finset.sum_congr rfl fun i hi => by
        have : ¬ a i < θ := fun h => by
          have : i ∈ A := Finset.mem_filter.2 ⟨hi, h⟩
          rw [hA] at this
          simp at this
        rw [if_neg this]
    linarith
  · set θ' := (A.image a).max' (hA.image a)
    have hθ'mem : θ' ∈ A.image a := (A.image a).max'_mem _
    obtain ⟨j, hjA, hjθ'⟩ := Finset.mem_image.1 hθ'mem
    have hjs := (Finset.mem_filter.1 hjA).1
    have hθ'lt : θ' < θ := hjθ' ▸ (Finset.mem_filter.1 hjA).2
    have hiff : ∀ i ∈ s, (a i ≤ θ' ↔ a i < θ) := fun i hi =>
      ⟨fun h => h.trans_lt hθ'lt, fun h =>
        (A.image a).le_max' (a i) (Finset.mem_image_of_mem a (Finset.mem_filter.2 ⟨hi, h⟩))⟩
    have heq : high θ' = ∑ i ∈ s, (if a i < θ then u i else l i) :=
      Finset.sum_congr rfl fun i hi => by rw [if_congr (hiff i hi) rfl rfl]
    have hθ'G : θ' ∈ G :=
      Finset.mem_filter.2 ⟨hjθ' ▸ Finset.mem_image_of_mem a hjs, by rw [heq]; exact hlow.le⟩
    exact absurd (G.min'_le θ' hθ'G) (not_le.2 hθ'lt)

/-- **Strong duality on the box-and-sum polytope** (`RC-G-BOX-SUM` (b)).  If
`l ≤ u` and `∑ l ≤ S ≤ ∑ u`, some threshold `θ` and some feasible `P` have
zero threshold slack, so `B_θ(S) = ∑ a_s P_s`: with `threshold_le`,
`max_θ B_θ(S) = min_P a · P`, both attained. -/
theorem threshold_attained (s : Finset ι) (a : ι → K) {l u : ι → K} {S : K}
    (hlu : ∀ i ∈ s, l i ≤ u i) (hS1 : ∑ i ∈ s, l i ≤ S) (hS2 : S ≤ ∑ i ∈ s, u i) :
    ∃ θ : K, ∃ P : ι → K, (∀ i ∈ s, l i ≤ P i ∧ P i ≤ u i) ∧ ∑ i ∈ s, P i = S ∧
      thresholdSlack s a l u P θ = 0 ∧ ∑ i ∈ s, a i * P i = thresholdBound s a l u θ S := by
  classical
  obtain ⟨θ, hlow, hhigh⟩ := exists_threshold_bracket s a l u hS1 hS2
  set low := ∑ i ∈ s, (if a i < θ then u i else l i)
  set W := ∑ i ∈ s, (if a i = θ then u i - l i else 0)
  have hW : ∑ i ∈ s, (if a i ≤ θ then u i else l i) = low + W := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (a i) θ with h | h | h
    · rw [if_pos h.le, if_pos h, if_neg h.ne]; ring
    · rw [if_pos h.le, if_neg (not_lt.2 h.ge), if_pos h]; ring
    · rw [if_neg (not_le.2 h), if_neg (not_lt.2 h.le), if_neg h.ne']; ring
  have hR0 : 0 ≤ S - low := sub_nonneg.2 hlow
  have hRW : S - low ≤ W := by linarith
  set t : K := if W = 0 then 0 else (S - low) / W
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i hi => by
    split_ifs
    · exact sub_nonneg.2 (hlu i hi)
    · exact le_rfl
  have ht0 : 0 ≤ t := by
    simp only [t]; split_ifs
    · exact le_rfl
    · exact div_nonneg hR0 hW0
  have ht1 : t ≤ 1 := by
    simp only [t]; split_ifs with h
    · exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne hW0 (Ne.symm h))).2 hRW
  have htW : t * W = S - low := by
    simp only [t]; split_ifs with h
    · rw [h] at hRW; rw [zero_mul]; linarith
    · field_simp
  set P : ι → K := fun i => (if a i < θ then u i else l i) + (if a i = θ then t * (u i - l i) else 0)
  have hbox : ∀ i ∈ s, l i ≤ P i ∧ P i ≤ u i := by
    intro i hi
    have hli := hlu i hi
    simp only [P]
    rcases lt_trichotomy (a i) θ with h | h | h
    · rw [if_pos h, if_neg h.ne]; constructor <;> linarith
    · rw [if_neg (not_lt.2 h.ge), if_pos h]
      constructor <;> nlinarith [mul_nonneg ht0 (sub_nonneg.2 hli),
        mul_le_mul_of_nonneg_right ht1 (sub_nonneg.2 hli)]
    · rw [if_neg (not_lt.2 h.le), if_neg h.ne']; constructor <;> linarith
  have hsum : ∑ i ∈ s, P i = S := by
    simp only [P]
    rw [Finset.sum_add_distrib]
    have : ∑ i ∈ s, (if a i = θ then t * (u i - l i) else 0) = t * W := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [this, htW]
    ring
  have hslack : thresholdSlack s a l u P θ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [P]
    rcases lt_trichotomy (a i) θ with h | h | h
    · rw [if_pos h, if_neg h.ne, max_eq_right (sub_nonpos.2 h.le)]; ring
    · rw [h]; simp
    · rw [if_neg (not_lt.2 h.le), if_neg h.ne', max_eq_right (by linarith : -(a i - θ) ≤ 0)]
      ring
  refine ⟨θ, P, hbox, hsum, hslack, ?_⟩
  rw [threshold_exact_slack s a l u P θ hsum, hslack, add_zero]

end BoxSum

end VerificationKernel.Mechanics.Recovered

end

namespace VerificationKernel.Mechanics.Recovered.DirectSourceResidual

theorem signed_price (w l x h : ℝ) (lo : l≤x) (hi : x≤h) :
    min (w*l) (w*h)≤w*x ∧ w*x≤max (w*l) (w*h) := by
  change w*x ∈ Set.uIcc (w*l) (w*h)
  rw [← Set.image_const_mul_uIcc]
  exact ⟨x, Set.Icc_subset_uIcc ⟨lo, hi⟩, rfl⟩

end VerificationKernel.Mechanics.Recovered.DirectSourceResidual
