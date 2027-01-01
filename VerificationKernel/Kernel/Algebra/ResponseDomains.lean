import VerificationKernel.Kernel.Numerics.NativeAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Response Domains

Signed responses, mean aggregation and the declared admission domain.
-/

section

/-! Range descent from the owned joint-exclusive-routing law. Independent
branch enclosures need not be added when the common guards are exclusive. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentSelection
open scoped BigOperators
variable {J : Type*} [DecidableEq J]

theorem exclusive_attains (s : Finset J) (g : J → Prop) [DecidablePred g]
    (v : J → ℝ) (exclusive : ∀ i ∈ s, ∀ j ∈ s, g i → g j → i=j)
    (cover : ∃ i ∈ s, g i) :
    ∃ i ∈ s, g i ∧ (∑ j ∈ s, if g j then v j else 0) = v i := by
  obtain ⟨i,hi,hg⟩ := cover
  refine ⟨i,hi,hg,?_⟩
  rw [Finset.sum_eq_single i]
  · simp [hg]
  · intro j hj hji
    have hn : ¬ g j := fun h => hji (exclusive j hj i hi h hg)
    simp [hn]
  · intro hn
    exact False.elim (hn hi)

theorem exclusive_range (s : Finset J) (g : J → Prop) [DecidablePred g]
    (v : J → ℝ) (lo hi : ℝ)
    (exclusive : ∀ i ∈ s, ∀ j ∈ s, g i → g j → i=j)
    (cover : ∃ i ∈ s, g i)
    (bounds : ∀ i ∈ s, lo ≤ v i ∧ v i ≤ hi) :
    lo ≤ (∑ j ∈ s, if g j then v j else 0) ∧
      (∑ j ∈ s, if g j then v j else 0) ≤ hi := by
  obtain ⟨i,his,_,he⟩ := exclusive_attains s g v exclusive cover
  rw [he]
  exact bounds i his

theorem exclusive_or_zero (s : Finset J) (g : J → Prop) [DecidablePred g]
    (v : J → ℝ) (exclusive : ∀ i ∈ s, ∀ j ∈ s, g i → g j → i=j) :
    (∑ j ∈ s, if g j then v j else 0) = 0 ∨
      ∃ i ∈ s, g i ∧ (∑ j ∈ s, if g j then v j else 0) = v i := by
  by_cases hc : ∃ i ∈ s, g i
  · exact Or.inr (exclusive_attains s g v exclusive hc)
  · left
    apply Finset.sum_eq_zero
    intro j hj
    have hn : ¬ g j := fun h => hc ⟨j,hj,h⟩
    simp [hn]

def firstTrue (branches : List (Bool × ℝ)) (fallback : ℝ) : ℝ :=
  branches.foldr (fun p rest => if p.1 then p.2 else rest) fallback

theorem priority_range (branches : List (Bool × ℝ)) (fallback lo hi : ℝ)
    (hd : lo ≤ fallback ∧ fallback ≤ hi)
    (hb : ∀ p ∈ branches, lo ≤ p.2 ∧ p.2 ≤ hi) :
    lo ≤ firstTrue branches fallback ∧ firstTrue branches fallback ≤ hi := by
  induction branches with
  | nil => simpa [firstTrue] using hd
  | cons p rest ih =>
    have hp := hb p (by simp)
    have hr := ih (fun q hq => hb q (by simp [hq]))
    simp only [firstTrue,List.foldr_cons]
    cases p.1 <;> simp_all [firstTrue]

end VerificationKernel.Mechanics.Recovered.ComponentSelection

end

section

/-! Exact functional contracts of the owned full-lift sign construction.
The rounding map's monotonicity/fixed-point/subtraction premises remain native
premises; this file does not purport to formalize IEEE-754. Source admission
checks the dyadic powers, complete stage incidence and active range separately.
-/
namespace VerificationKernel.Mechanics.Recovered.ComponentSign

def nativeCap (round : ℝ → ℝ) (y limit : ℝ) : ℝ :=
  round (max (round y) 0 - max (round (y-limit)) 0)

theorem native_cap (round : ℝ → ℝ) (y limit : ℝ)
    (mono : Monotone round) (zero : round 0 = 0)
    (hy : round y = y) (hl : round limit = limit) (hn : 0 ≤ limit)
    (active : limit ≤ y → round (y-limit) = y-limit) :
    nativeCap round y limit = min limit (max y 0) := by
  unfold nativeCap
  rw [hy]
  by_cases h : limit ≤ y
  · rw [active h, max_eq_left (by linarith : 0 ≤ y-limit), max_eq_left (by linarith : 0 ≤ y)]
    have he : y-(y-limit) = limit := by ring
    rw [he,hl,min_eq_left h]
  · have hs : round (y-limit) ≤ 0 := by simpa [zero] using mono (by linarith : y-limit ≤ 0)
    rw [max_eq_right hs,sub_zero]
    by_cases hp : 0 ≤ y
    · rw [max_eq_left hp,hy,min_eq_right (by linarith)]
    · rw [max_eq_right (by linarith : y ≤ 0),zero,min_eq_right hn]

theorem cap_zero (a limit : ℝ) (h : 0 ≤ limit) : min limit (a*0) = 0 := by simp [h]

theorem cap_lower (a limit z m : ℝ) (ha : 0 ≤ a) (hz : m ≤ z) :
    min limit (a*m) ≤ min limit (a*z) := min_le_min_left _ (mul_le_mul_of_nonneg_left hz ha)

theorem cap_positive (a limit z : ℝ) (ha : 0<a) (hl : 0<limit) (hz : 0<z) :
    0 < min limit (a*z) := lt_min hl (mul_pos ha hz)

theorem separated_nonpositive (d z a m : ℝ) (ha : 0 ≤ a)
    (zero : d ≤ 0 → z=0) (positive : 0<d → m ≤ z) (separated : 1 ≤ a*m) :
    max (1-a*z) 0 = if d ≤ 0 then 1 else 0 := by
  split_ifs with h
  · rw [zero h]; norm_num
  · have hp := positive (by linarith)
    have hprod := mul_le_mul_of_nonneg_left hp ha
    exact max_eq_right (by linarith)

theorem separated_bit (d z a m : ℝ) (ha : 0 ≤ a)
    (zero : d ≤ 0 → z=0) (positive : 0<d → m ≤ z) (separated : 1 ≤ a*m) :
    max (1-a*z) 0 = 0 ∨ max (1-a*z) 0 = 1 := by
  rw [separated_nonpositive d z a m ha zero positive separated]
  split_ifs <;> simp

end VerificationKernel.Mechanics.Recovered.ComponentSign

end

section

/-! R5 contacts for continuous source composition. These are consequences of
explicit primitive contacts, not a Lean model of IEEE-754 or a zero-width claim.
The product uses the already owned exact one-sided transport identity. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentArithmetic

theorem sum_contact (a a' b b' ea eb : ℝ)
    (ha : |a'-a| ≤ ea) (hb : |b'-b| ≤ eb) :
    |(a'+b')-(a+b)| ≤ ea+eb := by
  calc
    |(a'+b')-(a+b)| = |(a'-a)+(b'-b)| := by congr 1 <;> ring
    _ ≤ |a'-a|+|b'-b| := abs_add_le _ _
    _ ≤ ea+eb := add_le_add ha hb

theorem rounded_contact (a a' rounded e rho : ℝ)
    (h : |a'-a| ≤ e) (round : |rounded-a'| ≤ rho) :
    |rounded-a| ≤ e+rho := by
  calc
    |rounded-a| = |(a'-a)+(rounded-a')| := by congr 1 <;> ring
    _ ≤ |a'-a|+|rounded-a'| := abs_add_le _ _
    _ ≤ e+rho := add_le_add h round

theorem rectification_contact (a a' e : ℝ) (h : |a'-a| ≤ e) :
    |max a' 0-max a 0| ≤ e :=
  (abs_max_sub_max_le_abs a' a 0).trans h

theorem product_contact (a a' b b' A B ea eb : ℝ)
    (ha : |a'-a| ≤ ea) (hb : |b'-b| ≤ eb)
    (hA : |a'| ≤ A) (hB : |b'| ≤ B) :
    |a'*b'-a*b| ≤ A*eb+(B+eb)*ea := by
  have hea : 0 ≤ ea := (abs_nonneg _).trans ha
  have heb : 0 ≤ eb := (abs_nonneg _).trans hb
  have hAn : 0 ≤ A := (abs_nonneg _).trans hA
  have hBn : 0 ≤ B := (abs_nonneg _).trans hB
  have hb₀ : |b| ≤ B+eb := by
    calc
      |b| = |b'+(b-b')| := by congr 1 <;> ring
      _ ≤ |b'|+|b-b'| := abs_add_le _ _
      _ ≤ B+eb := add_le_add hB (by simpa only [abs_sub_comm] using hb)
  rw [one_sided_product a a' b b']
  calc
    |a'*(b'-b)+(a'-a)*b| ≤ |a'*(b'-b)|+|(a'-a)*b| := abs_add_le _ _
    _ = |a'| * |b'-b| + |b| * |a'-a| := by rw [abs_mul, abs_mul]; ring
    _ ≤ A*eb+(B+eb)*ea := add_le_add
      (mul_le_mul hA hb (abs_nonneg _) hAn)
      (mul_le_mul hb₀ ha (abs_nonneg _) (by positivity))

theorem comparison_contact (a a' b b' ea eb : ℝ)
    (ha : |a'-a| ≤ ea) (hb : |b'-b| ≤ eb) :
    a-b-(ea+eb) ≤ a'-b' := by
  have ah := (abs_le.mp ha).1
  have bh := (abs_le.mp hb).2
  linarith

end VerificationKernel.Mechanics.Recovered.ComponentArithmetic

end

section

/-! A shared-membership normalized consumer. Numerator and count refer to the
same finite set; native reciprocal and reduction widths remain separate. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentMean
open scoped BigOperators
variable {I : Type*}

noncomputable def mean (s : Finset I) (x : I → ℝ) : ℝ := (∑ i ∈ s, x i) / (s.card : ℝ)

theorem empty (x : I → ℝ) : mean ∅ x = 0 := by simp [mean]

theorem bounds (s : Finset I) (x : I → ℝ) (a b : ℝ) (hs : s.Nonempty)
    (h : ∀ i ∈ s, a ≤ x i ∧ x i ≤ b) : a ≤ mean s x ∧ mean s x ≤ b := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have lo : (s.card : ℝ) * a ≤ ∑ i ∈ s, x i := by
    simpa using Finset.sum_le_sum (fun i hi => (h i hi).1)
  have hi : ∑ i ∈ s, x i ≤ (s.card : ℝ) * b := by
    simpa using Finset.sum_le_sum (fun i hi => (h i hi).2)
  constructor
  · apply (le_div_iff₀ hc).mpr
    simpa [mul_comm] using lo
  · apply (div_le_iff₀ hc).mpr
    simpa [mul_comm] using hi

theorem native_contact (numerator actual reciprocal denominator output A B eN eR rho : ℝ)
    (hn : |actual-numerator| ≤ eN) (hr : |reciprocal-1/denominator| ≤ eR)
    (hA : |actual| ≤ A) (hB : |reciprocal| ≤ B)
    (hp : |output-actual*reciprocal| ≤ rho) :
    |output-numerator/denominator| ≤ A*eR+(B+eR)*eN+rho := by
  have h := ComponentArithmetic.product_contact numerator actual (1/denominator) reciprocal A B eN eR hn hr hA hB
  have hf := ComponentArithmetic.rounded_contact (numerator*(1/denominator)) (actual*reciprocal)
    output (A*eR+(B+eR)*eN) rho h hp
  simpa [div_eq_mul_inv] using hf

end VerificationKernel.Mechanics.Recovered.ComponentMean

end

section

/-! Domain facts are premises of a source read, including constant inputs.
A Boolean abstraction that forgets a singleton domain may conservatively
refuse a valid cover; restore the owned exact fact before testing coverage. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentDomain

theorem singleton_value (x c : ℝ) (lo : c ≤ x) (hi : x ≤ c) : x = c :=
  le_antisymm hi lo

theorem fixed_one_covers {I : Type} (read : I → ℝ)
    (lo : ∀ i, 1 ≤ read i) (hi : ∀ i, read i ≤ 1) : ∀ i, read i = 1 :=
  fun i => singleton_value (read i) 1 (lo i) (hi i)

def preflight {A B : Type} (admitted : A → Prop) [DecidablePred admitted]
    (f : A → B) (a : A) : Option B := if admitted a then some (f a) else none

/-- Moving an existing input premise before a possibly empty execution does
not change any observation or successor on its already-declared domain. -/
theorem admitted_preflight {A B : Type} (admitted : A → Prop) [DecidablePred admitted]
    (f : A → B) (a : A) (ha : admitted a) : preflight admitted f a = some (f a) := by
  simp [preflight, ha]

theorem refused_preflight {A B : Type} (admitted : A → Prop) [DecidablePred admitted]
    (f : A → B) (a : A) (ha : ¬ admitted a) : preflight admitted f a = none := by
  simp [preflight, ha]

end VerificationKernel.Mechanics.Recovered.ComponentDomain

end
