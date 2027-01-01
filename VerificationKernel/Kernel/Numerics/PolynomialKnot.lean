import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Knot

Conditions for the one-parameter polynomial family and its oriented knot test.
-/

section

/-!
## The one-parameter knot test

Assistant-level encoding of the recovered-computation unit `RC-G-PQ`
(`reviews/recovered-computation-2026-10-31/lemmas_reconciled.json`; the
formalization queue's item 3), over any linearly ordered field (`ℚ` in every
use, dyadic replay included).

A function of one shared parameter that is affine on every subinterval of
`[l, u]` free of the knots `T` attains its minimum and its maximum at a point of
`{l, u} ∪ (T ∩ [l, u])` (`knot_min`, `knot_max`, `knot_min_attained`).  So a
bound `c ≤ φ` (or `φ ≤ c`) holds on all of `[l, u]` exactly when it holds there
(`knot_test`, `knot_test_upper`).  The knots need no ordering and continuity is
not a separate hypothesis: two affine pieces meeting at a knot agree there
because both describe `φ`.  With quadratic pieces the candidate set adds the
interior stationary points (`quadratic_piece_min`, `knot_min_quadratic`).

The signed-hinge corollary covers the census's one-hinge instances (U1, B6,
RG-D): `a x + b + ∑ c_i (k_i + P_i x)₊` is affine between the hinge roots
`-k_i / P_i`, so its bound is tested at `l`, `u` and the roots inside
(`hingeSum_knot_test`); `one_hinge_test` is the census form
`q max(x, 0) - p x - β ≥ 0` on `[l, u]` iff at `l`, `0`, `u`.  Evaluating the
sum jointly on the shared parameter is what makes this exact; summing per-term
extrema is the loose separate bound of `RC-G-JOIN`.
-/

namespace VerificationKernel.Mechanics.Recovered

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section Piece

/-- An affine function on `[p, q]` is at least its smaller endpoint value. -/
theorem affine_endpoint_le {a b p q x : K} (hpx : p ≤ x) (hxq : x ≤ q) :
    min (a * p + b) (a * q + b) ≤ a * x + b := by
  rcases le_total 0 a with ha | ha
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

/-- An affine function on `[p, q]` is at most its larger endpoint value. -/
theorem affine_le_endpoint {a b p q x : K} (hpx : p ≤ x) (hxq : x ≤ q) :
    a * x + b ≤ max (a * p + b) (a * q + b) := by
  rcases le_total 0 a with ha | ha
  · exact (by nlinarith : a * x + b ≤ a * q + b).trans (le_max_right _ _)
  · exact (by nlinarith : a * x + b ≤ a * p + b).trans (le_max_left _ _)

/-- **A quadratic piece attains its minimum at an endpoint or an interior
stationary point.**  For `x ∈ [p, q]` some `y` that is `p`, `q`, or an interior
zero of the derivative `2 a y + b` has a value at most the value at `x`. -/
theorem quadratic_piece_min {a b c p q x : K} (hpx : p ≤ x) (hxq : x ≤ q) :
    ∃ y, (y = p ∨ y = q ∨ (p < y ∧ y < q ∧ 2 * a * y + b = 0)) ∧
      a * y ^ 2 + b * y + c ≤ a * x ^ 2 + b * x + c := by
  rcases le_or_gt a 0 with ha | ha
  · -- concave piece: the chord lies below
    have key : (q - p) * (a * x ^ 2 + b * x + c) =
        (q - x) * (a * p ^ 2 + b * p + c) + (x - p) * (a * q ^ 2 + b * q + c) -
          a * (q - p) * (x - p) * (q - x) := by ring
    have hxp := sub_nonneg.2 hpx
    have hqx := sub_nonneg.2 hxq
    have hcurv : 0 ≤ -a * (q - p) * (x - p) * (q - x) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.2 ha) (add_nonneg hxp hqx)) hxp) hqx
      nlinarith
    rcases eq_or_lt_of_le (hpx.trans hxq) with hpq | hpq
    · refine ⟨p, Or.inl rfl, ?_⟩
      have : x = p := le_antisymm (hxq.trans hpq.symm.le) hpx
      rw [this]
    · have hqp : 0 < q - p := sub_pos.2 hpq
      rcases le_total (a * p ^ 2 + b * p + c) (a * q ^ 2 + b * q + c) with h | h
      · refine ⟨p, Or.inl rfl, le_of_mul_le_mul_left ?_ hqp⟩
        nlinarith
      · refine ⟨q, Or.inr (Or.inl rfl), le_of_mul_le_mul_left ?_ hqp⟩
        nlinarith
  · -- convex piece: the vertex `v` or the endpoint nearer to it
    set v := -b / (2 * a) with hv_def
    have hb : b = -2 * a * v := by rw [hv_def]; field_simp
    by_cases h1 : v ≤ p
    · refine ⟨p, Or.inl rfl, ?_⟩
      have e : a * x ^ 2 + b * x + c - (a * p ^ 2 + b * p + c) = (x - p) * (a * (x + p) + b) := by
        ring
      have : 0 ≤ a * (x + p) + b := by rw [hb]; nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 hpx) this]
    · by_cases h2 : q ≤ v
      · refine ⟨q, Or.inr (Or.inl rfl), ?_⟩
        have e : a * x ^ 2 + b * x + c - (a * q ^ 2 + b * q + c) =
            (x - q) * (a * (x + q) + b) := by ring
        have : a * (x + q) + b ≤ 0 := by rw [hb]; nlinarith
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hxq) this]
      · rw [not_le] at h1 h2
        refine ⟨v, Or.inr (Or.inr ⟨h1, h2, by rw [hb]; ring⟩), ?_⟩
        have e : a * x ^ 2 + b * x + c - (a * v ^ 2 + b * v + c) = a * (x - v) ^ 2 := by
          rw [hb]; ring
        nlinarith [mul_nonneg ha.le (sq_nonneg (x - v))]

end Piece

section Knots

/-- The test points of the knot test: the interval's endpoints and the knots
inside it. -/
def knotCandidates (T : Finset K) (l u : K) : Finset K :=
  insert l (insert u (T.filter fun t => l ≤ t ∧ t ≤ u))

/-- `φ` is affine on every subinterval of `[l, u]` with no knot of `T` in its
interior. -/
def AffineBetweenKnots (T : Finset K) (l u : K) (φ : K → K) : Prop :=
  ∀ p q, l ≤ p → p ≤ q → q ≤ u → (∀ t ∈ T, ¬ (p < t ∧ t < q)) →
    ∃ a b : K, ∀ x, p ≤ x → x ≤ q → φ x = a * x + b

/-- `φ` is quadratic on every subinterval of `[l, u]` with no knot of `T` in
its interior. -/
def QuadraticBetweenKnots (T : Finset K) (l u : K) (φ : K → K) : Prop :=
  ∀ p q, l ≤ p → p ≤ q → q ≤ u → (∀ t ∈ T, ¬ (p < t ∧ t < q)) →
    ∃ a b c : K, ∀ x, p ≤ x → x ≤ q → φ x = a * x ^ 2 + b * x + c

omit [Field K] [IsStrictOrderedRing K] in
theorem mem_knotCandidates_bounds {T : Finset K} {l u y : K} (hlu : l ≤ u)
    (hy : y ∈ knotCandidates T l u) : l ≤ y ∧ y ≤ u := by
  simp only [knotCandidates, mem_insert, mem_filter] at hy
  rcases hy with rfl | rfl | ⟨_, h⟩
  · exact ⟨le_rfl, hlu⟩
  · exact ⟨hlu, le_rfl⟩
  · exact h

omit [Field K] [IsStrictOrderedRing K] in
/-- Every `x ∈ [l, u]` lies in a knot-free bracket `[p, q]` whose ends are
test points. -/
theorem exists_knot_bracket (T : Finset K) {l u x : K} (hlx : l ≤ x) (hxu : x ≤ u) :
    ∃ p ∈ knotCandidates T l u, ∃ q ∈ knotCandidates T l u,
      l ≤ p ∧ p ≤ x ∧ x ≤ q ∧ q ≤ u ∧ ∀ t ∈ T, ¬ (p < t ∧ t < q) := by
  set P := insert l (T.filter fun t => l ≤ t ∧ t ≤ x) with hP
  set Q := insert u (T.filter fun t => x ≤ t ∧ t ≤ u) with hQ
  have hPne : P.Nonempty := ⟨l, mem_insert_self _ _⟩
  have hQne : Q.Nonempty := ⟨u, mem_insert_self _ _⟩
  set p := P.max' hPne
  set q := Q.min' hQne
  have hlp : l ≤ p := P.le_max' l (mem_insert_self _ _)
  have hpx : p ≤ x := P.max'_le hPne x fun y hy => by
    simp only [hP, mem_insert, mem_filter] at hy
    rcases hy with rfl | ⟨_, _, h⟩
    · exact hlx
    · exact h
  have hqu : q ≤ u := Q.min'_le u (mem_insert_self _ _)
  have hxq : x ≤ q := Q.le_min' hQne x fun y hy => by
    simp only [hQ, mem_insert, mem_filter] at hy
    rcases hy with rfl | ⟨_, h, _⟩
    · exact hxu
    · exact h
  have hpc : p ∈ knotCandidates T l u := by
    have hmem := P.max'_mem hPne
    simp only [hP, mem_insert, mem_filter] at hmem
    simp only [knotCandidates, mem_insert, mem_filter]
    rcases hmem with h | ⟨hT, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hT, h1, h2.trans hxu⟩)
  have hqc : q ∈ knotCandidates T l u := by
    have hmem := Q.min'_mem hQne
    simp only [hQ, mem_insert, mem_filter] at hmem
    simp only [knotCandidates, mem_insert, mem_filter]
    rcases hmem with h | ⟨hT, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hT, hlx.trans h1, h2⟩)
  refine ⟨p, hpc, q, hqc, hlp, hpx, hxq, hqu, fun t ht ⟨hpt, htq⟩ => ?_⟩
  rcases le_total t x with htx | hxt
  · have : t ≤ p := P.le_max' t (mem_insert_of_mem (mem_filter.2 ⟨ht, hlp.trans hpt.le, htx⟩))
    exact absurd hpt (not_lt.2 this)
  · have : q ≤ t := Q.min'_le t (mem_insert_of_mem (mem_filter.2 ⟨ht, hxt, htq.le.trans hqu⟩))
    exact absurd htq (not_lt.2 this)

variable {T : Finset K} {l u : K} {φ : K → K}

/-- **The knot test, minimum form** (`RC-G-PQ`).  Every value of `φ` on
`[l, u]` is at least its value at some test point. -/
theorem knot_min (hφ : AffineBetweenKnots T l u φ) {x : K} (hlx : l ≤ x) (hxu : x ≤ u) :
    ∃ y ∈ knotCandidates T l u, φ y ≤ φ x := by
  obtain ⟨p, hp, q, hq, hlp, hpx, hxq, hqu, hfree⟩ := exists_knot_bracket T hlx hxu
  obtain ⟨a, b, hab⟩ := hφ p q hlp (hpx.trans hxq) hqu hfree
  have h := affine_endpoint_le (a := a) (b := b) hpx hxq
  rw [← hab p le_rfl (hpx.trans hxq), ← hab q (hpx.trans hxq) le_rfl, ← hab x hpx hxq] at h
  rcases min_choice (φ p) (φ q) with hm | hm
  · exact ⟨p, hp, hm ▸ h⟩
  · exact ⟨q, hq, hm ▸ h⟩

/-- **The knot test, maximum form.** -/
theorem knot_max (hφ : AffineBetweenKnots T l u φ) {x : K} (hlx : l ≤ x) (hxu : x ≤ u) :
    ∃ y ∈ knotCandidates T l u, φ x ≤ φ y := by
  obtain ⟨p, hp, q, hq, hlp, hpx, hxq, hqu, hfree⟩ := exists_knot_bracket T hlx hxu
  obtain ⟨a, b, hab⟩ := hφ p q hlp (hpx.trans hxq) hqu hfree
  have h := affine_le_endpoint (a := a) (b := b) hpx hxq
  rw [← hab p le_rfl (hpx.trans hxq), ← hab q (hpx.trans hxq) le_rfl, ← hab x hpx hxq] at h
  rcases max_choice (φ p) (φ q) with hm | hm
  · exact ⟨p, hp, hm ▸ h⟩
  · exact ⟨q, hq, hm ▸ h⟩

/-- The minimum over `[l, u]` exists and is attained at a test point. -/
theorem knot_min_attained (hφ : AffineBetweenKnots T l u φ) :
    ∃ y ∈ knotCandidates T l u, ∀ x, l ≤ x → x ≤ u → φ y ≤ φ x := by
  obtain ⟨y, hy, hmin⟩ := (knotCandidates T l u).exists_min_image φ ⟨l, mem_insert_self _ _⟩
  refine ⟨y, hy, fun x hlx hxu => ?_⟩
  obtain ⟨z, hz, hzx⟩ := knot_min hφ hlx hxu
  exact (hmin z hz).trans hzx

/-- **The knot test** (`RC-G-PQ`): a lower bound holds on `[l, u]` iff it holds
at the endpoints and the knots inside. -/
theorem knot_test (hφ : AffineBetweenKnots T l u φ) (hlu : l ≤ u) (c : K) :
    (∀ x, l ≤ x → x ≤ u → c ≤ φ x) ↔ ∀ y ∈ knotCandidates T l u, c ≤ φ y := by
  constructor
  · intro h y hy
    obtain ⟨h1, h2⟩ := mem_knotCandidates_bounds hlu hy
    exact h y h1 h2
  · intro h x hlx hxu
    obtain ⟨y, hy, hyx⟩ := knot_min hφ hlx hxu
    exact (h y hy).trans hyx

/-- **The knot test, upper form.** -/
theorem knot_test_upper (hφ : AffineBetweenKnots T l u φ) (hlu : l ≤ u) (c : K) :
    (∀ x, l ≤ x → x ≤ u → φ x ≤ c) ↔ ∀ y ∈ knotCandidates T l u, φ y ≤ c := by
  constructor
  · intro h y hy
    obtain ⟨h1, h2⟩ := mem_knotCandidates_bounds hlu hy
    exact h y h1 h2
  · intro h x hlx hxu
    obtain ⟨y, hy, hxy⟩ := knot_max hφ hlx hxu
    exact hxy.trans (h y hy)

/-- **The knot test with quadratic pieces** (`RC-G-PQ`).  The minimum over
`[l, u]` is bounded below by the value at a test point or at an interior
stationary point of a quadratic piece. -/
theorem knot_min_quadratic (hφ : QuadraticBetweenKnots T l u φ) {x : K} (hlx : l ≤ x)
    (hxu : x ≤ u) :
    ∃ y, l ≤ y ∧ y ≤ u ∧ φ y ≤ φ x ∧
      (y ∈ knotCandidates T l u ∨
        ∃ a b c p q : K, p < y ∧ y < q ∧ (∀ z, p ≤ z → z ≤ q → φ z = a * z ^ 2 + b * z + c) ∧
          2 * a * y + b = 0) := by
  obtain ⟨p, hp, q, hq, hlp, hpx, hxq, hqu, hfree⟩ := exists_knot_bracket T hlx hxu
  obtain ⟨a, b, c, habc⟩ := hφ p q hlp (hpx.trans hxq) hqu hfree
  obtain ⟨y, hy, hyx⟩ := quadratic_piece_min (a := a) (b := b) (c := c) hpx hxq
  rcases hy with rfl | rfl | ⟨hpy, hyq, hst⟩
  · refine ⟨y, hlp, (hpx.trans hxq).trans hqu, ?_, Or.inl hp⟩
    rwa [habc y le_rfl (hpx.trans hxq), habc x hpx hxq]
  · refine ⟨y, hlp.trans (hpx.trans hxq), hqu, ?_, Or.inl hq⟩
    rwa [habc y (hpx.trans hxq) le_rfl, habc x hpx hxq]
  · refine ⟨y, hlp.trans hpy.le, hyq.le.trans hqu, ?_,
      Or.inr ⟨a, b, c, p, q, hpy, hyq, habc, hst⟩⟩
    rwa [habc y hpy.le hyq.le, habc x hpx hxq]

end Knots

section Hinge

/-- A signed hinge `(k + P x)₊` is affine on any `[p, q]` that does not hold its
root `-k / P` in its interior. -/
theorem hinge_affine_on {k P p q : K} (hpq : p ≤ q)
    (hfree : ¬ (P ≠ 0 ∧ p < -k / P ∧ -k / P < q)) :
    ∃ α β : K, ∀ x, p ≤ x → x ≤ q → max (k + P * x) 0 = α * x + β := by
  by_cases h1 : 0 ≤ k + P * p ∧ 0 ≤ k + P * q
  · refine ⟨P, k, fun x hpx hxq => ?_⟩
    have := affine_endpoint_le (a := P) (b := k) hpx hxq
    have hge : 0 ≤ k + P * x := by
      have hm : 0 ≤ min (P * p + k) (P * q + k) := le_min (by linarith [h1.1]) (by linarith [h1.2])
      linarith
    rw [max_eq_left hge]
    ring
  by_cases h2 : k + P * p ≤ 0 ∧ k + P * q ≤ 0
  · refine ⟨0, 0, fun x hpx hxq => ?_⟩
    have := affine_le_endpoint (a := P) (b := k) hpx hxq
    have hle : k + P * x ≤ 0 := by
      have hm : max (P * p + k) (P * q + k) ≤ 0 := max_le (by linarith [h2.1]) (by linarith [h2.2])
      linarith
    rw [max_eq_right hle]
    ring
  exfalso
  apply hfree
  rw [not_and_or, not_le, not_le] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd h1 (not_lt.2 h2.le)
  · -- root crossed upward: P > 0
    have hP : 0 < P := by nlinarith
    refine ⟨hP.ne', ?_, ?_⟩
    · rw [lt_div_iff₀ hP]; linarith
    · rw [div_lt_iff₀ hP]; linarith
  · -- root crossed downward: P < 0
    have hP : P < 0 := by nlinarith
    refine ⟨hP.ne, ?_, ?_⟩
    · rw [lt_div_iff_of_neg hP]; linarith
    · rw [div_lt_iff_of_neg hP]; linarith
  · exact absurd h1 (not_lt.2 h2.le)

variable {ι : Type*}

/-- A sum of signed hinges on one shared parameter with an affine part. -/
def hingeSum (s : Finset ι) (c k P : ι → K) (a b x : K) : K :=
  a * x + b + ∑ i ∈ s, c i * max (k i + P i * x) 0

/-- The hinge roots `-k_i / P_i` of the nonconstant hinges. -/
def hingeKnots [DecidableEq K] (s : Finset ι) (k P : ι → K) : Finset K :=
  (s.filter fun i => P i ≠ 0).image fun i => -k i / P i

/-- A hinge sum is affine between its hinge roots. -/
theorem hingeSum_affineBetweenKnots [DecidableEq K] (s : Finset ι) (c k P : ι → K) (a b l u : K) :
    AffineBetweenKnots (hingeKnots s k P) l u (hingeSum s c k P a b) := by
  intro p q _ hpq _ hfree
  have h : ∀ i ∈ s, ∃ αβ : K × K, ∀ x, p ≤ x → x ≤ q →
      max (k i + P i * x) 0 = αβ.1 * x + αβ.2 := by
    intro i hi
    obtain ⟨α, β, hαβ⟩ := hinge_affine_on (k := k i) (P := P i) hpq (by
      rintro ⟨hP, h1, h2⟩
      exact hfree (-k i / P i) (mem_image.2 ⟨i, mem_filter.2 ⟨hi, hP⟩, rfl⟩) ⟨h1, h2⟩)
    exact ⟨(α, β), hαβ⟩
  choose! f hf using h
  refine ⟨a + ∑ i ∈ s, c i * (f i).1, b + ∑ i ∈ s, c i * (f i).2, fun x hpx hxq => ?_⟩
  unfold hingeSum
  rw [Finset.sum_congr rfl fun i hi => by rw [hf i hi x hpx hxq]]
  have hsplit : ∑ i ∈ s, c i * ((f i).1 * x + (f i).2) =
      (∑ i ∈ s, c i * (f i).1) * x + ∑ i ∈ s, c i * (f i).2 := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  ring

/-- **The hinge knot test** (`RC-G-PQ`'s one-hinge corollaries, any number of
hinges): a lower bound on a hinge sum holds on `[l, u]` iff it holds at `l`,
`u` and the hinge roots inside. -/
theorem hingeSum_knot_test [DecidableEq K] (s : Finset ι) (c k P : ι → K) {a b l u : K}
    (hlu : l ≤ u) (m : K) :
    (∀ x, l ≤ x → x ≤ u → m ≤ hingeSum s c k P a b x) ↔
      ∀ y ∈ knotCandidates (hingeKnots s k P) l u, m ≤ hingeSum s c k P a b y :=
  knot_test (hingeSum_affineBetweenKnots s c k P a b l u) hlu m

/-- The upper form of the hinge knot test. -/
theorem hingeSum_knot_test_upper [DecidableEq K] (s : Finset ι) (c k P : ι → K) {a b l u : K}
    (hlu : l ≤ u) (m : K) :
    (∀ x, l ≤ x → x ≤ u → hingeSum s c k P a b x ≤ m) ↔
      ∀ y ∈ knotCandidates (hingeKnots s k P) l u, hingeSum s c k P a b y ≤ m :=
  knot_test_upper (hingeSum_affineBetweenKnots s c k P a b l u) hlu m

/-- **The one-hinge test** in the census's form: with `l ≤ 0 ≤ u`,
`q max(x, 0) - p x - β ≥ 0` on `[l, u]` iff it holds at `l`, `0` and `u`. -/
theorem one_hinge_test {q p β l u : K} (hl : l ≤ 0) (hu : 0 ≤ u) :
    (∀ x, l ≤ x → x ≤ u → 0 ≤ q * max x 0 - p * x - β) ↔
      (0 ≤ q * max l 0 - p * l - β ∧ 0 ≤ q * max 0 0 - p * 0 - β ∧
        0 ≤ q * max u 0 - p * u - β) := by
  have hφ : AffineBetweenKnots {0} l u fun x => q * max x 0 - p * x - β := by
    intro p' q' _ _ _ hfree
    have h0 := hfree 0 (mem_singleton_self 0)
    rw [not_and_or, not_lt, not_lt] at h0
    rcases h0 with h0 | h0
    · exact ⟨q - p, -β, fun x hpx _ => by dsimp only; rw [max_eq_left (h0.trans hpx)]; ring⟩
    · exact ⟨-p, -β, fun x _ hxq => by dsimp only; rw [max_eq_right (hxq.trans h0)]; ring⟩
  rw [knot_test hφ (hl.trans hu) 0]
  simp only [knotCandidates, filter_singleton, hl, hu, and_self, if_true, mem_insert,
    mem_singleton, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2⟩

end Hinge

end VerificationKernel.Mechanics.Recovered

end
