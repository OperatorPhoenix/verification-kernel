import VerificationKernel.Kernel.Numerics.NativeAlgebra
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Set.Prod
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Convex Enclosures

Convex hulls, Bernstein coefficients, capacity cones and certified sign covers bound their specified domains.
-/

section

/-!
## The Bernstein convex-hull property

Assistant-level encoding of the recovered-computation unit `RC-G-BERN`
(`developments/RECOVERED_COMPUTATION_FORMALIZATION.md`): on `[0, 1]` a
polynomial written in the degree-`n` Bernstein basis lies between its least and
greatest coefficients.  The certificate kernel's `polynomial_enclosure`
(the companion Python certificate engine) computes the coefficients exactly after the
affine change of variable from `[a, b]`; this file proves the property it relies
on.  The rational enclosure `RC-G-RAT` combines it with `ratio_lower_bound` and
`ratio_upper_bound` of `NativeAlgebra.lean`.
-/

namespace VerificationKernel.Mechanics.Recovered

open Finset Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every Bernstein basis polynomial is nonnegative on `[0, 1]`. -/
theorem bernstein_eval_nonneg (n k : ℕ) {x : K} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ (bernsteinPolynomial K n k).eval x := by
  have h1' : 0 ≤ 1 - x := sub_nonneg.mpr h1
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
  positivity

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The degree-`n` Bernstein basis sums to one at every point. -/
theorem bernstein_eval_sum (n : ℕ) (x : K) :
    ∑ k ∈ range (n + 1), (bernsteinPolynomial K n k).eval x = 1 := by
  rw [← eval_finsetSum, bernsteinPolynomial.sum, eval_one]

/-- **The Bernstein convex-hull property** (`RC-G-BERN`).  If every coefficient
lies in `[m, M]`, so does the polynomial `∑ b_k B_{n,k}(x)` at every `x ∈ [0, 1]`. -/
theorem bernstein_hull (n : ℕ) (b : ℕ → K) {m M : K}
    (hb : ∀ k ∈ range (n + 1), m ≤ b k ∧ b k ≤ M) {x : K} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    m ≤ ∑ k ∈ range (n + 1), b k * (bernsteinPolynomial K n k).eval x ∧
      ∑ k ∈ range (n + 1), b k * (bernsteinPolynomial K n k).eval x ≤ M := by
  have hw : ∀ k ∈ range (n + 1), 0 ≤ (bernsteinPolynomial K n k).eval x :=
    fun k _ => bernstein_eval_nonneg n k h0 h1
  constructor
  · calc m = ∑ k ∈ range (n + 1), m * (bernsteinPolynomial K n k).eval x := by
          rw [← Finset.mul_sum, bernstein_eval_sum, mul_one]
      _ ≤ ∑ k ∈ range (n + 1), b k * (bernsteinPolynomial K n k).eval x :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hb k hk).1 (hw k hk)
  · calc ∑ k ∈ range (n + 1), b k * (bernsteinPolynomial K n k).eval x
          ≤ ∑ k ∈ range (n + 1), M * (bernsteinPolynomial K n k).eval x :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hb k hk).2 (hw k hk)
      _ = M := by rw [← Finset.mul_sum, bernstein_eval_sum, mul_one]

end VerificationKernel.Mechanics.Recovered

end

section

/-!
## Hull and convexification loss

Assistant-level encoding of the recovered-computation unit `RC-G-HULL`
(`registry/RECOVERED_COMPUTATION_UNITS.json`; the 2026-10-31 reconciliation's
formalization queue, item 2): separable or per-coordinate hulls contain joint
points no state realizes, so any bound built from them holds on the joint
carrier but is loose by that loss.  The post-release ORC obstruction is an
instance.

The general half is an inclusion: a joint carrier lies in the product of its
projections, and its convex hull in the product of the projections' hulls (two
blocks, or any family of coordinates).  A bound proved on the larger set
therefore holds on the joint one (`bound_of_separable`, `max_le_of_separable`).
The strict half is a witness, the companion of `joint_strict_witness`
(`RC-G-JOIN`, `NativeAlgebra.lean`): the two states `(0, 0)` and `(1, 1)` have
the point `(1, 0)` in the product of their coordinate hulls, which no convex
combination of states realizes, and the read `x - y` gains `1` there over its
joint maximum `0`.
-/

namespace VerificationKernel.Mechanics.Recovered

open Set

section Separable

variable {α β : Type*}

/-- **A joint carrier lies in the product of its projections** (`RC-G-HULL`). -/
theorem joint_subset_projections (S : Set (α × β)) :
    S ⊆ (Prod.fst '' S) ×ˢ (Prod.snd '' S) :=
  Set.subset_prod

/-- The per-coordinate form: a joint carrier lies in the product of its
coordinate images. -/
theorem joint_subset_coordinates {ι : Type*} {X : ι → Type*} (S : Set (∀ i, X i)) :
    S ⊆ (univ : Set ι).pi fun i => (fun x => x i) '' S :=
  fun x hx _ _ => ⟨x, hx, rfl⟩

/-- A bound valid on a separable relaxation `P ⊇ S` is valid on the joint
carrier `S`. -/
theorem bound_of_separable {γ : Type*} [Preorder γ] {S P : Set α} (hSP : S ⊆ P) (f : α → γ)
    {c : γ} (h : ∀ p ∈ P, f p ≤ c) : ∀ p ∈ S, f p ≤ c :=
  fun p hp => h p (hSP hp)

/-- **The relaxation's maximum dominates the joint maximum**; the difference
`b - a` is the convexification loss. -/
theorem max_le_of_separable {γ : Type*} [Preorder γ] {S P : Set α} (hSP : S ⊆ P) (f : α → γ)
    {a b : γ} (ha : IsGreatest (f '' S) a) (hb : IsGreatest (f '' P) b) : a ≤ b := by
  obtain ⟨p, hp, rfl⟩ := ha.1
  exact hb.2 ⟨p, hSP hp, rfl⟩

end Separable

section Hull

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **The joint hull lies in the product of the coordinate hulls**
(`RC-G-HULL`, two blocks). -/
theorem convexHull_subset_prod_hulls {E F : Type*} [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (S : Set (E × F)) :
    convexHull 𝕜 S ⊆ convexHull 𝕜 (Prod.fst '' S) ×ˢ convexHull 𝕜 (Prod.snd '' S) := by
  rw [← convexHull_prod]
  exact convexHull_mono Set.subset_prod

omit [IsStrictOrderedRing 𝕜] in
/-- **The joint hull lies in the product of the per-coordinate hulls**
(`RC-G-HULL`, any family of coordinates). -/
theorem convexHull_subset_pi_hulls {ι : Type*} {X : ι → Type*} [∀ i, AddCommGroup (X i)]
    [∀ i, Module 𝕜 (X i)] (S : Set (∀ i, X i)) :
    convexHull 𝕜 S ⊆ (univ : Set ι).pi fun i => convexHull 𝕜 ((fun x => x i) '' S) :=
  convexHull_min (fun x hx _ _ => subset_convexHull 𝕜 _ ⟨x, hx, rfl⟩)
    (convex_pi fun _ _ => convex_convexHull 𝕜 _)

end Hull

/-- **The convexification loss is strict** (`RC-G-HULL`'s witness).  For the
two states `(0, 0)` and `(1, 1)`, the point `(1, 0)` lies in the product of the
coordinate hulls but not in the joint hull, and the read `x - y` is at most `0`
on the joint hull while it is `1` at that point. -/
theorem hull_strict_witness :
    ((1 : ℚ), (0 : ℚ)) ∈ convexHull ℚ (Prod.fst '' ({(0, 0), (1, 1)} : Set (ℚ × ℚ))) ×ˢ
        convexHull ℚ (Prod.snd '' ({(0, 0), (1, 1)} : Set (ℚ × ℚ))) ∧
      ((1 : ℚ), (0 : ℚ)) ∉ convexHull ℚ ({(0, 0), (1, 1)} : Set (ℚ × ℚ)) ∧
      (∀ p ∈ convexHull ℚ ({(0, 0), (1, 1)} : Set (ℚ × ℚ)), p.1 - p.2 ≤ 0) ∧
      ((1 : ℚ) - 0 = 1) := by
  have hconv : Convex ℚ {p : ℚ × ℚ | p.1 = p.2} := by
    intro p hp q hq a b _ _ _
    simp only [mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hp hq ⊢
    rw [hp, hq]
  have hdiag : convexHull ℚ ({(0, 0), (1, 1)} : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | p.1 = p.2} :=
    convexHull_min (by rintro p (rfl | rfl) <;> simp) hconv
  refine ⟨⟨subset_convexHull ℚ _ ⟨(1, 1), by simp, rfl⟩,
      subset_convexHull ℚ _ ⟨(0, 0), by simp, rfl⟩⟩, fun h => ?_, fun p hp => ?_, by norm_num⟩
  · have := hdiag h
    simp at this
  · have : p.1 = p.2 := hdiag hp
    rw [this, sub_self]

end VerificationKernel.Mechanics.Recovered

end

section

/-! Kernel part of a finite exact sign cover. Root isolation and actual
coverage are explicit premises; this is not an extracted root isolator. -/
namespace VerificationKernel.Mechanics.Recovered.PolynomialSignCover
noncomputable section

def SameSign (a b : ℝ) : Prop := (0≤a ↔ 0≤b) ∧ (0<a ↔ 0<b)

theorem root_free_sign {s : Set ℝ} {f : ℝ → ℝ}
    (hs : IsPreconnected s) (hf : ContinuousOn f s)
    (hn : ∀ x∈s, f x≠0) {x y : ℝ} (hx : x∈s) (hy : y∈s) :
    SameSign (f x) (f y) := by
  rcases hs.mapsTo_Ioi_or_Iio hf hn with hp | hm
  · have hxp : 0<f x := hp hx
    have hyp : 0<f y := hp hy
    exact ⟨iff_of_true hxp.le hyp.le, iff_of_true hxp hyp⟩
  · have hxn : f x<0 := hm hx
    have hyn : f y<0 := hm hy
    exact ⟨iff_of_false (not_le_of_gt hxn) (not_le_of_gt hyn),
      iff_of_false (not_lt_of_ge hxn.le) (not_lt_of_ge hyn.le)⟩

theorem cell_sign {s : Set ℝ} {f : ℝ → ℝ}
    (hs : IsPreconnected s) (hf : ContinuousOn f s)
    (hz : (∀ x∈s, f x=0) ∨ (∀ x∈s, f x≠0))
    {x y : ℝ} (hx : x∈s) (hy : y∈s) : SameSign (f x) (f y) := by
  rcases hz with hz | hn
  · rw [hz x hx, hz y hy]; exact ⟨Iff.rfl, Iff.rfl⟩
  · exact root_free_sign hs hf hn hx hy

/-- A sign-determined predicate on a complete finite cover is exactly its
representative conjunction. Root singleton cells retain equality points. -/
theorem finite_cover {C I : Type*} [Fintype C] [Fintype I]
    (domain : Set ℝ) (cell : C → Set ℝ) (sample : C → ℝ)
    (f : I → ℝ → ℝ) (p : ℝ → Prop)
    (hcover : ∀ x∈domain, ∃ c, x∈cell c)
    (hsub : ∀ c, cell c⊆domain) (hmem : ∀ c, sample c∈cell c)
    (hconn : ∀ c, IsPreconnected (cell c))
    (hcont : ∀ c i, ContinuousOn (f i) (cell c))
    (hzero : ∀ c i, (∀ x∈cell c, f i x=0) ∨ (∀ x∈cell c, f i x≠0))
    (hdec : ∀ x y, (∀ i, SameSign (f i x) (f i y)) → (p x↔p y)) :
    (∀ x∈domain, p x) ↔ ∀ c, p (sample c) := by
  constructor
  · intro h c; exact h (sample c) (hsub c (hmem c))
  · intro h x hx
    obtain ⟨c,hc⟩ := hcover x hx
    apply (hdec x (sample c) (fun i =>
      cell_sign (hconn c) (hcont c i) (hzero c i) hc (hmem c))).mpr
    exact h c

end
end VerificationKernel.Mechanics.Recovered.PolynomialSignCover

end

section

/-!
## The capacity cone and the anchored range it closes

Assistant-level encoding of the recovered-computation unit `RC-G-ELL`
(`reviews/recovered-computation-2026-10-31/lemmas_reconciled.json`): a value
certificate `(δ - J)² ≤ 4 K F` with `F ≥ 0`, `K > 0` is equivalent to the
family of linear certificates `|δ - J| ≤ ρ F + K / ρ`, one for every `ρ > 0`.
The forward direction uses the square completion `cone_square_completion`
(`RC-G-SLACK`, `NativeAlgebra.lean`).  The converse needs no square root: the
witness `ρ = 2 K / |δ - J|` is a field element, so the equivalence holds over
every linearly ordered field (`ℚ` in every use, dyadic replay included).

The anchored-range corollary closes the release's anchor-closed value: a
cone around the anchor shift `J`, with `|J|` and the cone radius inside a
budget `D`, keeps the value within `D` of its anchor, hence inside any range
that holds the anchor with margin `D`.
-/

namespace VerificationKernel.Mechanics.Recovered

open Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The capacity cone as a family of linear certificates** (`RC-G-ELL`).
With `F ≥ 0` and `K > 0`, `(δ - J)² ≤ 4 K F` holds exactly when
`|δ - J| ≤ ρ F + K / ρ` for every `ρ > 0`. -/
theorem cone_iff_forall_rho {δ J F Kc : K} (hF : 0 ≤ F) (hK : 0 < Kc) :
    (δ - J) ^ 2 ≤ 4 * Kc * F ↔ ∀ ρ : K, 0 < ρ → |δ - J| ≤ ρ * F + Kc / ρ := by
  constructor
  · intro hc ρ hρ
    have hsq := cone_square_completion ρ F Kc hρ.ne'
    have hle : (δ - J) ^ 2 ≤ (ρ * F + Kc / ρ) ^ 2 := by
      nlinarith [sq_nonneg (ρ * F - Kc / ρ)]
    exact abs_le_of_sq_le_sq hle (by positivity)
  · intro H
    by_contra hlt
    rw [not_le] at hlt
    have hKF : 0 ≤ 4 * Kc * F := by positivity
    have hne : δ - J ≠ 0 := by
      intro h
      rw [h] at hlt
      linarith [show (0 : K) ^ 2 = 0 by ring]
    have hd : 0 < |δ - J| := abs_pos.mpr hne
    have hd2 : |δ - J| ^ 2 = (δ - J) ^ 2 := sq_abs _
    have h := H (2 * Kc / |δ - J|) (by positivity)
    have e1 : 2 * Kc / |δ - J| * F + Kc / (2 * Kc / |δ - J|) =
        (4 * Kc * F + |δ - J| ^ 2) / (2 * |δ - J|) := by
      field_simp
      ring
    rw [e1, le_div_iff₀ (by positivity)] at h
    nlinarith

/-- The forward direction alone, as the certificate is used: inside the cone,
every `ρ > 0` bounds the deviation by `ρ F + K / ρ`. -/
theorem cone_abs_le {δ J F Kc ρ : K} (hF : 0 ≤ F) (hK : 0 < Kc) (hρ : 0 < ρ)
    (hc : (δ - J) ^ 2 ≤ 4 * Kc * F) : |δ - J| ≤ ρ * F + Kc / ρ :=
  (cone_iff_forall_rho hF hK).1 hc ρ hρ

/-- **The anchored range** (`RC-G-ELL`'s consequence).  If the value's shift
from its anchor lies in the cone around `J`, `|J| ≤ D` and the cone's squared
radius `4 K F` is at most `(D - |J|)²`, the value is within `D` of its anchor.
No sign hypothesis on `K` or `F` is needed. -/
theorem anchored_abs_le {v v₀ J F Kc D : K} (hc : (v - v₀ - J) ^ 2 ≤ 4 * Kc * F)
    (hJ : |J| ≤ D) (hD : 4 * Kc * F ≤ (D - |J|) ^ 2) : |v - v₀| ≤ D := by
  have h1 : |v - v₀ - J| ≤ D - |J| := abs_le_of_sq_le_sq (hc.trans hD) (sub_nonneg.mpr hJ)
  calc |v - v₀| = |(v - v₀ - J) + J| := by rw [sub_add_cancel]
    _ ≤ |v - v₀ - J| + |J| := abs_add_le _ _
    _ ≤ D := by linarith

/-- With the budget inside the anchor's margins, `D ≤ min (v₀ - L) (U - v₀)`,
both the anchor and the value lie in `[L, U]`. -/
theorem anchored_mem_Icc {v v₀ J F Kc D L U : K} (hc : (v - v₀ - J) ^ 2 ≤ 4 * Kc * F)
    (hJ : |J| ≤ D) (hD : 4 * Kc * F ≤ (D - |J|) ^ 2) (hL : D ≤ v₀ - L) (hU : D ≤ U - v₀) :
    v₀ ∈ Icc L U ∧ v ∈ Icc L U := by
  have h := abs_le.1 (anchored_abs_le hc hJ hD)
  have hD0 : 0 ≤ D := (abs_nonneg J).trans hJ
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end VerificationKernel.Mechanics.Recovered

end
