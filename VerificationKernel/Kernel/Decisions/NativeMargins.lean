import VerificationKernel.Kernel.Algebra.Extrema
import VerificationKernel.Kernel.Decisions.Coupling
import VerificationKernel.Kernel.Decisions.Grain
import VerificationKernel.Kernel.Semantics.Simulation

/-!
# Native Margins

Combine joint support, native contacts and grouping slack on an original region before applying the complete rival comparison.
-/

section

/-! Conditional native contacts: contract the actual common error assignment before taking support. -/

namespace VerificationKernel.Mechanics.Recovered.DecidingComposition

open Finset
noncomputable section

variable {J : Type*} {K : Type*}

/-- The contact equation is supplied by a source/runtime correspondence account. -/
theorem native_margin_lower (s : Finset J) (row error lo hi : J → ℝ) (ideal native : ℝ)
    (contact : native = ideal + ∑ j ∈ s, row j * error j)
    (hlo : ∀ j ∈ s, 0 < row j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, row j < 0 → error j ≤ hi j) :
    ideal + boxSupport s row lo hi ≤ native := by
  rw [contact]
  exact add_le_add (le_refl ideal) (boxSupport_le hlo hhi)

theorem native_margin_positive (s : Finset J) (row error lo hi : J → ℝ)
    (ideal native threshold : ℝ)
    (contact : native = ideal + ∑ j ∈ s, row j * error j)
    (hlo : ∀ j ∈ s, 0 < row j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, row j < 0 → error j ≤ hi j)
    (margin : threshold < ideal + boxSupport s row lo hi) : threshold < native :=
  lt_of_lt_of_le margin (native_margin_lower s row error lo hi ideal native contact hlo hhi)

/-- A strict all-rival certificate with one shared error assignment. Ties are deliberately excluded. -/
theorem native_all_rivals (s : Finset J) (winner : K) (score ideal : K → ℝ)
    (row : K → J → ℝ) (error lo hi : J → ℝ)
    (contact : ∀ k, k ≠ winner → score winner - score k = ideal k + ∑ j ∈ s, row k j * error j)
    (hlo : ∀ k, k ≠ winner → ∀ j ∈ s, 0 < row k j → lo j ≤ error j)
    (hhi : ∀ k, k ≠ winner → ∀ j ∈ s, row k j < 0 → error j ≤ hi j)
    (margin : ∀ k, k ≠ winner → 0 < ideal k + boxSupport s (row k) lo hi) :
    ∀ k, k ≠ winner → score k < score winner := by
  intro k hk
  have h := native_margin_positive s (row k) error lo hi (ideal k)
    (score winner - score k) 0 (contact k hk) (hlo k hk) (hhi k hk) (margin k hk)
  exact sub_pos.mp h

/-- Shared-error contraction is at least as strong as adding separately supported rows. -/
theorem shared_support_superadditive (s : Finset J) (r t lo hi : J → ℝ)
    (hbox : ∀ j ∈ s, lo j ≤ hi j) :
    boxSupport s r lo hi + boxSupport s t lo hi ≤
      boxSupport s (fun j => r j + t j) lo hi := by
  have h := (box_lower_iff s (fun j => r j + t j) hbox 0
    (boxSupport s r lo hi + boxSupport s t lo hi)).mp ?_
  · simpa using h
  · intro e he
    have hr := boxSupport_le (r := r) (fun j hj _ => (he j hj).1) (fun j hj _ => (he j hj).2)
    have ht := boxSupport_le (r := t) (fun j hj _ => (he j hj).1) (fun j hj _ => (he j hj).2)
    simp only [add_mul, sum_add_distrib, zero_add]
    exact add_le_add hr ht

end
end VerificationKernel.Mechanics.Recovered.DecidingComposition

end

section

/-! Reuse the native shared-error support on the exact coupling law.
Source/runtime contacts remain supplied premises; strict decisions exclude ties. -/
namespace VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling
open Finset Deciding
noncomputable section
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : ι → Type*}
  {J : Type*}

/-- Exact identity, before either a coupling bound or a numerical support bound. -/
theorem native_coupling_contact (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι)
    (s : Finset J) (row error : J → ℝ) (native : ℝ)
    (contact : native = f b + ∑ j ∈ s, row j * error j) :
    native = anchoredAssembly f c S b - contextModulation f c S b +
      ∑ j ∈ s, row j * error j := by
  rw [contact, exact_coupling_decomposition f c b S]

theorem native_coupling_lower (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι)
    (s : Finset J) (row error lo hi : J → ℝ) (native : ℝ)
    (contact : native = f b + ∑ j ∈ s, row j * error j)
    (hlo : ∀ j ∈ s, 0 < row j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, row j < 0 → error j ≤ hi j) :
    anchoredAssembly f c S b - contextModulation f c S b +
      boxSupport s row lo hi ≤ native := by
  have h := native_margin_lower s row error lo hi (f b) native contact hlo hhi
  rwa [exact_coupling_decomposition f c b S] at h

/-- The coupling allowance is one-sided; no absolute state/score error is inferred. -/
theorem native_coupling_bounded_lower (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) (s : Finset J) (row error lo hi : J → ℝ)
    (native ε : ℝ) (contact : native = f b + ∑ j ∈ s, row j * error j)
    (hlo : ∀ j ∈ s, 0 < row j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, row j < 0 → error j ≤ hi j)
    (hmod : contextModulation f c S b ≤ ε) :
    anchoredAssembly f c S b - ε + boxSupport s row lo hi ≤ native := by
  have h := native_coupling_lower f c b S s row error lo hi native contact hlo hhi
  linarith

theorem native_coupling_positive (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) (s : Finset J) (row error lo hi : J → ℝ)
    (native ε threshold : ℝ) (contact : native = f b + ∑ j ∈ s, row j * error j)
    (hlo : ∀ j ∈ s, 0 < row j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, row j < 0 → error j ≤ hi j)
    (hmod : contextModulation f c S b ≤ ε)
    (margin : threshold < anchoredAssembly f c S b - ε + boxSupport s row lo hi) :
    threshold < native :=
  lt_of_lt_of_le margin
    (native_coupling_bounded_lower f c b S s row error lo hi native ε contact hlo hhi hmod)

/-- One original assignment and one error assignment are shared by every rival. -/
theorem native_coupling_all_rivals {R : Type*} (fs : R → (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) (s : Finset J) (winner : R)
    (score ε : R → ℝ) (row : R → J → ℝ) (error lo hi : J → ℝ)
    (contact : ∀ k, k ≠ winner →
      score winner - score k = fs k b + ∑ j ∈ s, row k j * error j)
    (hlo : ∀ k, k ≠ winner → ∀ j ∈ s, 0 < row k j → lo j ≤ error j)
    (hhi : ∀ k, k ≠ winner → ∀ j ∈ s, row k j < 0 → error j ≤ hi j)
    (hmod : ∀ k, k ≠ winner → contextModulation (fs k) c S b ≤ ε k)
    (margin : ∀ k, k ≠ winner →
      0 < anchoredAssembly (fs k) c S b - ε k + boxSupport s (row k) lo hi) :
    ∀ k, k ≠ winner → score k < score winner := by
  apply native_all_rivals s winner score (fun k => fs k b) row error lo hi contact hlo hhi
  intro k hk
  have he := exact_coupling_decomposition (fs k) c b S
  have hm := hmod k hk
  have hp := margin k hk
  linarith

/-- Both the signed coupling and the native row are contracted at their common
assignment before support. The complete contact, including addition errors,
is supplied by the source/runtime account. -/
theorem native_collective_lower {K : Type*} (t : Finset K)
    (fs : K → (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι)
    (s : Finset J) (rows : K → J → ℝ) (error lo hi : J → ℝ) (native E : ℝ)
    (contact : native = (∑ k ∈ t, fs k b) +
      ∑ j ∈ s, (∑ k ∈ t, rows k j) * error j)
    (hlo : ∀ j ∈ s, 0 < ∑ k ∈ t, rows k j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, (∑ k ∈ t, rows k j) < 0 → error j ≤ hi j)
    (hmod : (∑ k ∈ t, contextModulation (fs k) c S b) ≤ E) :
    (∑ k ∈ t, anchoredAssembly (fs k) c S b) - E +
      boxSupport s (fun j => ∑ k ∈ t, rows k j) lo hi ≤ native := by
  have hm : contextModulation (fun x => ∑ k ∈ t, fs k x) c S b ≤ E := by
    simpa only [modulation_sum] using hmod
  have h := native_coupling_bounded_lower (fun x => ∑ k ∈ t, fs k x) c b S s
    (fun j => ∑ k ∈ t, rows k j) error lo hi native E contact hlo hhi hm
  rwa [anchoredAssembly_sum] at h

/-- The finite grouping budget discharges the actual modulation premise.
It is not inferred from a scalar zero-gap certificate. -/
theorem native_grouped_lower [∀ i, Fintype (A i)] {K G : Type*}
    [Fintype K] [Fintype G] [DecidableEq G] (π : K → G)
    (fs : K → (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι)
    (s : Finset J) (rows : K → J → ℝ) (error lo hi : J → ℝ) (native : ℝ)
    (contact : native = (∑ k, fs k b) + ∑ j ∈ s, (∑ k, rows k j) * error j)
    (hlo : ∀ j ∈ s, 0 < ∑ k, rows k j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, (∑ k, rows k j) < 0 → error j ≤ hi j) :
    (∑ k, anchoredAssembly (fs k) c S b) -
      groupingBudget π (fun k => contextModulation (fs k) c S) c +
      boxSupport s (fun j => ∑ k, rows k j) lo hi ≤ native := by
  apply native_collective_lower univ fs c b S s rows error lo hi native
    (groupingBudget π (fun k => contextModulation (fs k) c S) c) contact hlo hhi
  have h := modulation_sum_le_groupingBudget π fs c b S
  rwa [modulation_sum] at h

end
end VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling

end

section

/-! Exact accounting of support, grouping, uniform-source and native slack.
All extrema use one nonempty finite carrier; no maxima are acquired here. -/
namespace VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling
open Finset Deciding
noncomputable section
variable {G X : Type*} [Fintype G] [Fintype X]

def supportSlack (fields : G → X → ℝ) (E : G → ℝ) (base : X) : ℝ :=
  ∑ g, (E g - finiteMaximum base (fields g))

/-- Keep a read of the SAME finite source carrier instead of replacing the
whole field by a constant. The slope is arbitrary; its residual is supported
over the complete carrier. No optimum or source attainment is inferred. -/
theorem finite_centered_minorant (base : X) (coordinate lower : X → ℝ)
    (slope anchor : ℝ) (x : X) :
    slope*(coordinate x-anchor)+
      finiteMinimum base (fun y => lower y-slope*(coordinate y-anchor)) ≤ lower x := by
  have h := finiteMinimum_le base (fun y => lower y-slope*(coordinate y-anchor)) x
  linarith

/-- Conditional field bounds compose on ONE original assignment. The finite
carrier can overapproximate each original image; no reverse decoder from
its independent words is assumed. Every source contact is retained. -/
theorem joined_centered_native_lower {T : Type*} {A : G → Type*}
    [∀ g, Fintype (A g)] (D : Set T)
    (base : ∀ g,A g) (word : ∀ g,T → A g) (coordinate lower : ∀ g,A g → ℝ)
    (slope anchor : G → ℝ) (error : G → T → ℝ) (ideal native : T → ℝ)
    (encloses : ∀ t ∈ D, ∀ g, lower g (word g t) ≤ error g t)
    (contact : ∀ t ∈ D, native t=ideal t+∑ g,error g t)
    (t : T) (ht : t ∈ D) :
    ideal t+∑ g,(slope g*(coordinate g (word g t)-anchor g)+
      finiteMinimum (base g) (fun x => lower g x-slope g*(coordinate g x-anchor g))) ≤ native t := by
  rw [contact t ht]
  apply add_le_add (le_refl _)
  exact sum_le_sum fun g _ =>
    (finite_centered_minorant (base g) (coordinate g) (lower g) (slope g) (anchor g) (word g t)).trans
      (encloses t ht g)

def groupingSlack (fields : G → X → ℝ) (base : X) : ℝ :=
  (∑ g, finiteMaximum base (fields g)) - finiteMaximum base (fun x => ∑ g, fields g x)

def sourceReserve (fields : G → X → ℝ) (base b : X) : ℝ :=
  finiteMaximum base (fun x => ∑ g, fields g x) - ∑ g, fields g b

theorem joint_max_le_sum_max (fields : G → X → ℝ) (base : X) :
    finiteMaximum base (fun x => ∑ g, fields g x) ≤ ∑ g, finiteMaximum base (fields g) := by
  apply (finiteMaximum_le_iff base _ _).mpr
  intro x
  exact sum_le_sum (fun g _ => le_finiteMaximum base (fields g) x)

theorem groupingSlack_nonneg (fields : G → X → ℝ) (base : X) :
    0 ≤ groupingSlack fields base :=
  sub_nonneg.mpr (joint_max_le_sum_max fields base)

theorem groupingSlack_eq_minimum_deficit (fields : G → X → ℝ) (base : X) :
    groupingSlack fields base =
      finiteMinimum base (fun x => ∑ g, (finiteMaximum base (fields g) - fields g x)) := by
  simp only [sum_sub_distrib]
  exact (finiteMinimum_sub_maximum base (fun x => ∑ g, fields g x)
    (∑ g, finiteMaximum base (fields g))).symm

/-- Simultaneous attainment, not merely separate or pairwise attainment. -/
theorem common_maximizer_iff (fields : G → X → ℝ) (base : X) :
    groupingSlack fields base = 0 ↔ ∃ x, ∀ g, fields g x = finiteMaximum base (fields g) := by
  let total := fun x => ∑ g, fields g x
  obtain ⟨x, hx⟩ := finiteMaximum_attained base total
  rw [groupingSlack, hx]
  exact GeneralLawExtrema.attained_join_zero_iff fields _ (fun g y => le_finiteMaximum base (fields g) y)
    x (fun y => (le_finiteMaximum base total y).trans_eq hx)

theorem no_common_maximizer_iff_positive (fields : G → X → ℝ) (base : X) :
    (¬∃ x, ∀ g, fields g x = finiteMaximum base (fields g)) ↔ 0 < groupingSlack fields base := by
  rw [← common_maximizer_iff]
  have h := groupingSlack_nonneg fields base
  constructor
  · intro hn
    exact lt_of_le_of_ne h (Ne.symm hn)
  · intro hp hz
    linarith

theorem grouped_common_maximizer {K : Type*} [Fintype K] [DecidableEq G]
    (π : K → G) (fields : K → X → ℝ) (base : X) :
    groupingBudget π fields base - finiteMaximum base (fun x => ∑ j, fields j x) = 0 ↔
      ∃ x, ∀ g, groupedField π fields g x = finiteMaximum base (groupedField π fields g) := by
  have htotal : (fun x => ∑ g, groupedField π fields g x) = (fun x => ∑ j, fields j x) :=
    funext (groupedField_total π fields)
  simpa only [groupingSlack, groupingBudget, htotal] using
    common_maximizer_iff (groupedField π fields) base

variable {J : Type*}

/-- This is slack in the arithmetic lower support, not the arithmetic discrepancy itself. -/
def nativeSupportSlack (s : Finset J) (row error lo hi : J → ℝ) : ℝ :=
  (∑ j ∈ s, row j * error j) - boxSupport s row lo hi

theorem nativeSupportSlack_expansion (s : Finset J) (row error lo hi : J → ℝ) :
    nativeSupportSlack s row error lo hi =
      ∑ j ∈ s, (max (row j) 0 * (error j - lo j) +
        max (-row j) 0 * (hi j - error j)) := by
  have h := box_exact_slack s row error lo hi
  unfold nativeSupportSlack
  linarith

theorem native_slack_identity (fields : G → X → ℝ) (E : G → ℝ) (base b : X)
    (s : Finset J) (row error lo hi : J → ℝ) (assembly native : ℝ)
    (contact : native = assembly - (∑ g, fields g b) + ∑ j ∈ s, row j * error j) :
    native - (assembly - (∑ g, E g) + boxSupport s row lo hi) =
      supportSlack fields E base + groupingSlack fields base + sourceReserve fields base b +
        nativeSupportSlack s row error lo hi := by
  unfold supportSlack groupingSlack sourceReserve nativeSupportSlack
  rw [contact, sum_sub_distrib]
  ring

theorem native_slack_terms_nonnegative (fields : G → X → ℝ) (E : G → ℝ) (base b : X)
    (s : Finset J) (row error lo hi : J → ℝ)
    (hE : ∀ g, finiteMaximum base (fields g) ≤ E g)
    (hlo : ∀ j ∈ s, 0 < row j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, row j < 0 → error j ≤ hi j) :
    0 ≤ supportSlack fields E base ∧ 0 ≤ groupingSlack fields base ∧
      0 ≤ sourceReserve fields base b ∧ 0 ≤ nativeSupportSlack s row error lo hi :=
  ⟨sum_nonneg (fun g _ => sub_nonneg.mpr (hE g)), groupingSlack_nonneg fields base,
    sub_nonneg.mpr (le_finiteMaximum base (fun x => ∑ g, fields g x) b),
    sub_nonneg.mpr (boxSupport_le hlo hhi)⟩

theorem native_bound_from_slack (fields : G → X → ℝ) (E : G → ℝ) (base b : X)
    (s : Finset J) (row error lo hi : J → ℝ) (assembly native : ℝ)
    (contact : native = assembly - (∑ g, fields g b) + ∑ j ∈ s, row j * error j)
    (hE : ∀ g, finiteMaximum base (fields g) ≤ E g)
    (hlo : ∀ j ∈ s, 0 < row j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, row j < 0 → error j ≤ hi j) :
    assembly - (∑ g, E g) + boxSupport s row lo hi ≤ native := by
  have he := native_slack_identity fields E base b s row error lo hi assembly native contact
  obtain ⟨h1, h2, h3, h4⟩ := native_slack_terms_nonnegative fields E base b s row error lo hi hE hlo hhi
  linarith

theorem native_bound_sharp_iff (fields : G → X → ℝ) (E : G → ℝ) (base b : X)
    (s : Finset J) (row error lo hi : J → ℝ) (assembly native : ℝ)
    (contact : native = assembly - (∑ g, fields g b) + ∑ j ∈ s, row j * error j)
    (hE : ∀ g, finiteMaximum base (fields g) ≤ E g)
    (hlo : ∀ j ∈ s, 0 < row j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, row j < 0 → error j ≤ hi j) :
    native = assembly - (∑ g, E g) + boxSupport s row lo hi ↔
      supportSlack fields E base = 0 ∧ groupingSlack fields base = 0 ∧
      sourceReserve fields base b = 0 ∧ nativeSupportSlack s row error lo hi = 0 := by
  have he := native_slack_identity fields E base b s row error lo hi assembly native contact
  obtain ⟨h1, h2, h3, h4⟩ := native_slack_terms_nonnegative fields E base b s row error lo hi hE hlo hhi
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1z, h2z, h3z, h4z⟩
    linarith

/-- A supplied relaxation level separates witness slack from source relaxation. -/
theorem supportSlack_relaxation_split (fields : G → X → ℝ) (E P : G → ℝ) (base : X)
    (hP : ∀ g, finiteMaximum base (fields g) ≤ P g) (hE : ∀ g, P g ≤ E g) :
    supportSlack fields E base =
      (∑ g, (E g - P g)) + ∑ g, (P g - finiteMaximum base (fields g)) ∧
    0 ≤ ∑ g, (E g - P g) ∧ 0 ≤ ∑ g, (P g - finiteMaximum base (fields g)) := by
  refine ⟨?_, sum_nonneg (fun g _ => sub_nonneg.mpr (hE g)),
    sum_nonneg (fun g _ => sub_nonneg.mpr (hP g))⟩
  simp only [supportSlack, sum_sub_distrib]
  ring

end
end VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling

end

section

/-! Supports on genuine original regions. A member witnesses nonemptiness;
no value is assigned to an empty maximum. Covers may overlap. -/
namespace VerificationKernel.Mechanics.Recovered.ConditionedSupport
open Finset DecidingComposition.SourceCeiling
noncomputable section
variable {X : Type*} [Fintype X]

def regionMaximum (D : Set X) (base : D) (f : X → ℝ) : ℝ := by
  classical
  exact finiteMaximum base (fun x : D => f x)

theorem le_regionMaximum (D : Set X) (base : D) (f : X → ℝ) (x : X) (hx : x ∈ D) :
    f x ≤ regionMaximum D base f := by
  classical
  exact le_finiteMaximum base (fun x : D => f x) ⟨x, hx⟩

theorem regionMaximum_le_iff (D : Set X) (base : D) (f : X → ℝ) (u : ℝ) :
    regionMaximum D base f ≤ u ↔ ∀ x ∈ D, f x ≤ u := by
  classical
  constructor
  · intro h x hx
    exact (le_regionMaximum D base f x hx).trans h
  · intro h
    exact (finiteMaximum_le_iff base (fun x : D => f x) u).mpr
      (fun x => h x x.property)

theorem regionMaximum_attained (D : Set X) (base : D) (f : X → ℝ) :
    ∃ x ∈ D, regionMaximum D base f = f x := by
  classical
  obtain ⟨x, hx⟩ := finiteMaximum_attained base (fun x : D => f x)
  exact ⟨x, x.property, hx⟩

theorem regionMaximum_mono (D E : Set X) (d : D) (e : E) (f : X → ℝ)
    (hDE : D ⊆ E) : regionMaximum D d f ≤ regionMaximum E e f :=
  (regionMaximum_le_iff D d f _).mpr (fun x hx => le_regionMaximum E e f x (hDE hx))

theorem regionMaximum_le_global (D : Set X) (d : D) (base : X) (f : X → ℝ) :
    regionMaximum D d f ≤ finiteMaximum base f :=
  (regionMaximum_le_iff D d f _).mpr (fun x _ => le_finiteMaximum base f x)

@[simp] theorem regionMaximum_const (D : Set X) (base : D) (v : ℝ) :
    regionMaximum D base (fun _ => v) = v := by
  classical
  exact finiteMaximum_const base v

theorem regionMaximum_singleton (x : X) (base : ({x} : Set X)) (f : X → ℝ) :
    regionMaximum {x} base f = f x := by
  apply le_antisymm
  · apply (regionMaximum_le_iff {x} base f _).mpr
    intro y hy
    have he : y = x := Set.mem_singleton_iff.mp hy
    rw [he]
  · exact le_regionMaximum {x} base f x (by simp)

variable {K : Type*} [Fintype K]

theorem complete_cover_maximum (D : K → Set X) (base : ∀ k, D k)
    (x0 : X) (k0 : K) (f : X → ℝ) (cover : ∀ x, ∃ k, x ∈ D k) :
    finiteMaximum x0 f = finiteMaximum k0 (fun k => regionMaximum (D k) (base k) f) := by
  apply le_antisymm
  · apply (finiteMaximum_le_iff x0 f _).mpr
    intro x
    obtain ⟨k, hx⟩ := cover x
    exact (le_regionMaximum (D k) (base k) f x hx).trans
      (le_finiteMaximum k0 (fun k => regionMaximum (D k) (base k) f) k)
  · apply (finiteMaximum_le_iff k0 _ _).mpr
    intro k
    exact regionMaximum_le_global (D k) (base k) x0 f

variable {G : Type*} [Fintype G]

def regionProfile (D : K → Set X) (base : ∀ k, D k) (fields : G → X → ℝ) (g : G) (k : K) : ℝ :=
  regionMaximum (D k) (base k) (fields g)

def conditionedBudget (D : K → Set X) (base : ∀ k, D k)
    (fields : G → X → ℝ) (k0 : K) : ℝ :=
  finiteMaximum k0 (fun k => ∑ g, regionProfile D base fields g k)

def withinRegionSlack (D : Set X) (base : D) (fields : G → X → ℝ) : ℝ := by
  classical
  exact groupingSlack (fun g (x : D) => fields g x) base

theorem withinRegionSlack_expansion (D : Set X) (base : D) (fields : G → X → ℝ) :
    withinRegionSlack D base fields =
      (∑ g, regionMaximum D base (fields g)) - regionMaximum D base (fun x => ∑ g, fields g x) := by
  classical
  rfl

theorem withinRegionSlack_nonneg (D : Set X) (base : D) (fields : G → X → ℝ) :
    0 ≤ withinRegionSlack D base fields := by
  classical
  exact groupingSlack_nonneg (fun g (x : D) => fields g x) base

theorem withinRegionSlack_zero_iff (D : Set X) (base : D) (fields : G → X → ℝ) :
    withinRegionSlack D base fields = 0 ↔
      ∃ x ∈ D, ∀ g, fields g x = regionMaximum D base (fields g) := by
  classical
  change groupingSlack (fun g (x : D) => fields g x) base = 0 ↔ _
  rw [common_maximizer_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, x.property, hx⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, hx⟩, h⟩

theorem joint_max_le_conditioned (D : K → Set X) (base : ∀ k, D k)
    (fields : G → X → ℝ) (x0 : X) (k0 : K) (cover : ∀ x, ∃ k, x ∈ D k) :
    finiteMaximum x0 (fun x => ∑ g, fields g x) ≤ conditionedBudget D base fields k0 := by
  apply (finiteMaximum_le_iff x0 _ _).mpr
  intro x
  obtain ⟨k, hx⟩ := cover x
  calc
    _ ≤ ∑ g, regionProfile D base fields g k :=
      sum_le_sum (fun g _ => le_regionMaximum (D k) (base k) (fields g) x hx)
    _ ≤ _ := le_finiteMaximum k0 (fun k => ∑ g, regionProfile D base fields g k) k

theorem conditioned_le_forgotten (D : K → Set X) (base : ∀ k, D k)
    (fields : G → X → ℝ) (x0 : X) (k0 : K) :
    conditionedBudget D base fields k0 ≤ ∑ g, finiteMaximum x0 (fields g) := by
  apply (finiteMaximum_le_iff k0 _ _).mpr
  intro k
  exact sum_le_sum (fun g _ => regionMaximum_le_global (D k) (base k) x0 (fields g))

theorem region_information_loss (D : K → Set X) (base : ∀ k, D k)
    (fields : G → X → ℝ) (x0 : X) (k0 : K) (cover : ∀ x, ∃ k, x ∈ D k) :
    (∑ g, finiteMaximum x0 (fields g)) - conditionedBudget D base fields k0 =
      groupingSlack (regionProfile D base fields) k0 := by
  have hm (g : G) : finiteMaximum k0 (regionProfile D base fields g) =
      finiteMaximum x0 (fields g) :=
    (complete_cover_maximum D base x0 k0 (fields g) cover).symm
  simp only [groupingSlack, conditionedBudget, hm]

/-- A common best region need not contain a common best original member. -/
theorem region_information_loss_zero_iff (D : K → Set X) (base : ∀ k, D k)
    (fields : G → X → ℝ) (x0 : X) (k0 : K) (cover : ∀ x, ∃ k, x ∈ D k) :
    (∑ g, finiteMaximum x0 (fields g)) - conditionedBudget D base fields k0 = 0 ↔
      ∃ k, ∀ g, regionProfile D base fields g k = finiteMaximum x0 (fields g) := by
  rw [region_information_loss D base fields x0 k0 cover, common_maximizer_iff]
  have hm (g : G) : finiteMaximum k0 (regionProfile D base fields g) =
      finiteMaximum x0 (fields g) :=
    (complete_cover_maximum D base x0 k0 (fields g) cover).symm
  simp only [hm]

theorem conditioned_residual_le_within (D : K → Set X) (base : ∀ k, D k)
    (fields : G → X → ℝ) (x0 : X) (k0 : K) :
    conditionedBudget D base fields k0 - finiteMaximum x0 (fun x => ∑ g, fields g x) ≤
      finiteMaximum k0 (fun k => withinRegionSlack (D k) (base k) fields) := by
  have hupper : conditionedBudget D base fields k0 ≤
      finiteMaximum x0 (fun x => ∑ g, fields g x) +
        finiteMaximum k0 (fun k => withinRegionSlack (D k) (base k) fields) := by
    apply (finiteMaximum_le_iff k0 _ _).mpr
    intro k
    have hs := le_finiteMaximum k0 (fun k => withinRegionSlack (D k) (base k) fields) k
    rw [withinRegionSlack_expansion] at hs
    have hm := regionMaximum_le_global (D k) (base k) x0 (fun x => ∑ g, fields g x)
    simp only [regionProfile]
    linarith
  linarith

theorem singleton_regions_exact (fields : G → X → ℝ) (x0 : X) :
    conditionedBudget (fun x => ({x} : Set X)) (fun x => ⟨x, by simp⟩) fields x0 =
      finiteMaximum x0 (fun x => ∑ g, fields g x) := by
  unfold conditionedBudget
  congr 1
  funext x
  apply sum_congr rfl
  intro g _
  exact regionMaximum_singleton x _ (fields g)

end
end VerificationKernel.Mechanics.Recovered.ConditionedSupport

end

section

/-! The exact hierarchy, grouping loss and native margin belong to one source
account. Extrema require finite values; pointwise identities and uniform
conditional decision bridges do not. -/
namespace VerificationKernel.Mechanics.Recovered.CouplingHierarchy
open Finset Deciding DecidingComposition DecidingComposition.SourceCeiling
noncomputable section
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : ι → Type*}
  {G J : Type*} [Fintype G] [DecidableEq G]

def groupFields (t : Tree ι univ) (f : (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (S : Finset ι) (π : Component t → G) : G → (∀ i, A i) → ℝ :=
  groupedField π (fun k => contextModulation (componentField t f c k) c S)

theorem groupFields_total (t : Tree ι univ) (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) (π : Component t → G) :
    (∑ g, groupFields t f c S π g b) = contextModulation f c S b := by
  rw [groupFields, groupedField_total]
  exact (complete_source_modulation t f c b S).symm

theorem modulation_le_groupBounds (t : Tree ι univ) (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) (π : Component t → G) (E : G → ℝ)
    (hE : ∀ g, groupFields t f c S π g b ≤ E g) :
    contextModulation f c S b ≤ ∑ g, E g := by
  rw [← groupFields_total t f c b S π]
  exact sum_le_sum (fun g _ => hE g)

theorem hierarchy_native_contact (t : Tree ι univ) (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) (π : Component t → G)
    (s : Finset J) (row error : J → ℝ) (native : ℝ)
    (contact : native = f b + ∑ j ∈ s, row j * error j) :
    native = anchoredAssembly f c S b - (∑ g, groupFields t f c S π g b) +
      ∑ j ∈ s, row j * error j := by
  rw [groupFields_total]
  exact native_coupling_contact f c b S s row error native contact

/-- Uniform source bounds, shared source and error assignment; no finite value
domain or claim of acquiring those bounds is needed for this conditional law. -/
theorem hierarchy_native_lower (t : Tree ι univ) (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) (π : Component t → G)
    (E : G → ℝ) (s : Finset J) (row error lo hi : J → ℝ) (native : ℝ)
    (contact : native = f b + ∑ j ∈ s, row j * error j)
    (hE : ∀ x g, groupFields t f c S π g x ≤ E g)
    (hlo : ∀ j ∈ s, 0 < row j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, row j < 0 → error j ≤ hi j) :
    anchoredAssembly f c S b - (∑ g, E g) + boxSupport s row lo hi ≤ native :=
  native_coupling_bounded_lower f c b S s row error lo hi native (∑ g, E g)
    contact hlo hhi (modulation_le_groupBounds t f c b S π E (hE b))

/-- Every rival is required. Strictness is intentional and does not infer a
tie rule, future closure or stopping from present-decision preservation. -/
theorem hierarchy_all_rivals {R : Type*} (t : Tree ι univ)
    (fs : R → (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι)
    (π : Component t → G) (E : R → G → ℝ) (s : Finset J) (winner : R)
    (score : R → ℝ) (row : R → J → ℝ) (error lo hi : J → ℝ)
    (contact : ∀ k, k ≠ winner →
      score winner - score k = fs k b + ∑ j ∈ s, row k j * error j)
    (hE : ∀ k, k ≠ winner → ∀ x g, groupFields t (fs k) c S π g x ≤ E k g)
    (hlo : ∀ k, k ≠ winner → ∀ j ∈ s, 0 < row k j → lo j ≤ error j)
    (hhi : ∀ k, k ≠ winner → ∀ j ∈ s, row k j < 0 → error j ≤ hi j)
    (margin : ∀ k, k ≠ winner →
      0 < anchoredAssembly (fs k) c S b - (∑ g, E k g) + boxSupport s (row k) lo hi) :
    ∀ k, k ≠ winner → score k < score winner := by
  apply native_coupling_all_rivals fs c b S s winner score (fun k => ∑ g, E k g)
    row error lo hi contact hlo hhi
  · intro k hk
    exact modulation_le_groupBounds t (fs k) c b S π (E k) (hE k hk b)
  · exact margin

section FiniteValues
variable [∀ i, Fintype (A i)]

theorem hierarchy_grouping_loss (t : Tree ι univ) (f : (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (S : Finset ι) (π : Component t → G) :
    groupingSlack (groupFields t f c S π) c =
      (∑ g, finiteMaximum c (groupFields t f c S π g)) -
        finiteMaximum c (contextModulation f c S) := by
  have hf : (fun x => ∑ g, groupFields t f c S π g x) = contextModulation f c S :=
    funext (fun x => groupFields_total t f c x S π)
  simp only [groupingSlack, hf]

theorem hierarchy_common_maximizer (t : Tree ι univ) (f : (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (S : Finset ι) (π : Component t → G) :
    groupingSlack (groupFields t f c S π) c = 0 ↔
      ∃ x, ∀ g, groupFields t f c S π g x = finiteMaximum c (groupFields t f c S π g) :=
  common_maximizer_iff (groupFields t f c S π) c

/-- Exact account of the complete original source's native margin. -/
theorem hierarchy_native_slack (t : Tree ι univ) (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) (π : Component t → G) (E : G → ℝ)
    (s : Finset J) (row error lo hi : J → ℝ) (native : ℝ)
    (contact : native = f b + ∑ j ∈ s, row j * error j) :
    native - (anchoredAssembly f c S b - (∑ g, E g) + boxSupport s row lo hi) =
      supportSlack (groupFields t f c S π) E c +
      groupingSlack (groupFields t f c S π) c +
      sourceReserve (groupFields t f c S π) c b +
      nativeSupportSlack s row error lo hi :=
  native_slack_identity (groupFields t f c S π) E c b s row error lo hi
    (anchoredAssembly f c S b) native
    (hierarchy_native_contact t f c b S π s row error native contact)

theorem hierarchy_native_sharp_iff (t : Tree ι univ) (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) (π : Component t → G) (E : G → ℝ)
    (s : Finset J) (row error lo hi : J → ℝ) (native : ℝ)
    (contact : native = f b + ∑ j ∈ s, row j * error j)
    (hE : ∀ g, finiteMaximum c (groupFields t f c S π g) ≤ E g)
    (hlo : ∀ j ∈ s, 0 < row j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, row j < 0 → error j ≤ hi j) :
    native = anchoredAssembly f c S b - (∑ g, E g) + boxSupport s row lo hi ↔
      supportSlack (groupFields t f c S π) E c = 0 ∧
      groupingSlack (groupFields t f c S π) c = 0 ∧
      sourceReserve (groupFields t f c S π) c b = 0 ∧
      nativeSupportSlack s row error lo hi = 0 :=
  native_bound_sharp_iff (groupFields t f c S π) E c b s row error lo hi
    (anchoredAssembly f c S b) native
    (hierarchy_native_contact t f c b S π s row error native contact) hE hlo hhi

end FiniteValues
end
end VerificationKernel.Mechanics.Recovered.CouplingHierarchy

end

section

/-! Conditional decisions use original-source guards and complete native
contacts. Overlaps share one score function and one actual error assignment. -/
namespace VerificationKernel.Mechanics.Recovered.ConditionedDecision
open Finset Deciding DecidingComposition DecidingComposition.SourceCeiling
open CouplingHierarchy ConditionedSupport
noncomputable section
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : ι → Type*}
  {G J R K : Type*} [Fintype G] [DecidableEq G]

theorem conditioned_hierarchy_lower (t : Tree ι univ) (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) (π : Component t → G)
    (D : Set (∀ i, A i)) (hb : b ∈ D) (E : G → ℝ)
    (s : Finset J) (row error lo hi : J → ℝ) (native : ℝ)
    (contact : native = f b + ∑ j ∈ s, row j * error j)
    (hE : ∀ x ∈ D, ∀ g, groupFields t f c S π g x ≤ E g)
    (hlo : ∀ j ∈ s, 0 < row j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, row j < 0 → error j ≤ hi j) :
    anchoredAssembly f c S b - (∑ g, E g) + boxSupport s row lo hi ≤ native :=
  native_coupling_bounded_lower f c b S s row error lo hi native (∑ g, E g)
    contact hlo hhi (modulation_le_groupBounds t f c b S π E (hE b hb))

/-- Conditional maxima bind the actual grouped hierarchy fields. -/
theorem region_maximum_hierarchy_lower [∀ i, Fintype (A i)]
    (t : Tree ι univ) (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι)
    (π : Component t → G) (D : Set (∀ i, A i)) (b : D)
    (s : Finset J) (row error lo hi : J → ℝ) (native : ℝ)
    (contact : native = f b + ∑ j ∈ s, row j * error j)
    (hlo : ∀ j ∈ s, 0 < row j → lo j ≤ error j)
    (hhi : ∀ j ∈ s, row j < 0 → error j ≤ hi j) :
    anchoredAssembly f c S b -
      (∑ g, regionMaximum D b (groupFields t f c S π g)) +
      boxSupport s row lo hi ≤ native := by
  apply conditioned_hierarchy_lower t f c b S π D b.property _ s row error lo hi native
    contact _ hlo hhi
  intro x hx g
  exact le_regionMaximum D b (groupFields t f c S π g) x hx

theorem region_hierarchy_all_rivals (t : Tree ι univ)
    (fs : R → (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι)
    (π : Component t → G) (D : Set (∀ i, A i)) (hb : b ∈ D)
    (E : R → G → ℝ) (s : Finset J) (winner : R)
    (score : R → ℝ) (row : R → J → ℝ) (error lo hi : J → ℝ)
    (contact : ∀ r, r ≠ winner →
      score winner - score r = fs r b + ∑ j ∈ s, row r j * error j)
    (hE : ∀ r, r ≠ winner → ∀ x ∈ D, ∀ g, groupFields t (fs r) c S π g x ≤ E r g)
    (hlo : ∀ r, r ≠ winner → ∀ j ∈ s, 0 < row r j → lo j ≤ error j)
    (hhi : ∀ r, r ≠ winner → ∀ j ∈ s, row r j < 0 → error j ≤ hi j)
    (margin : ∀ r, r ≠ winner →
      0 < anchoredAssembly (fs r) c S b - (∑ g, E r g) + boxSupport s (row r) lo hi) :
    ∀ r, r ≠ winner → score r < score winner := by
  apply native_coupling_all_rivals fs c b S s winner score (fun r => ∑ g, E r g)
    row error lo hi contact hlo hhi
  · intro r hr
    exact modulation_le_groupBounds t (fs r) c b S π (E r) (hE r hr b hb)
  · exact margin

omit [DecidableEq ι] [Fintype ι] [Fintype G] [DecidableEq G] in
theorem strict_winner_unique (score : R → ℝ) (a b : R)
    (ha : ∀ r, r ≠ a → score r < score a)
    (hb : ∀ r, r ≠ b → score r < score b) : a = b := by
  by_contra h
  exact lt_asymm (ha b (Ne.symm h)) (hb a h)

omit [DecidableEq ι] [Fintype ι] [Fintype G] [DecidableEq G] in
theorem overlapping_labels_agree {X : Type*} (D : K → Set X) (x : X)
    (winner : K → R) (score : R → ℝ)
    (cert : ∀ k, x ∈ D k → ∀ r, r ≠ winner k → score r < score (winner k))
    (i j : K) (hi : x ∈ D i) (hj : x ∈ D j) : winner i = winner j :=
  strict_winner_unique score (winner i) (winner j) (cert i hi) (cert j hj)

/-- A complete conditional cover at this original input supplies a unique
strict native decision. It does not acquire the cover or establish successors. -/
theorem covered_hierarchy_decision (t : Tree ι univ)
    (D : K → Set (∀ i, A i)) (b : ∀ i, A i) (cover : ∃ k, b ∈ D k)
    (fs : K → R → (∀ i, A i) → ℝ) (c : K → ∀ i, A i) (S : Finset ι)
    (π : Component t → G) (E : K → R → G → ℝ) (s : Finset J)
    (winner : K → R) (score : R → ℝ) (row : K → R → J → ℝ)
    (error : J → ℝ) (lo hi : K → J → ℝ)
    (contact : ∀ k, b ∈ D k → ∀ r, r ≠ winner k →
      score (winner k) - score r = fs k r b + ∑ j ∈ s, row k r j * error j)
    (hE : ∀ k, ∀ r, r ≠ winner k → ∀ x ∈ D k, ∀ g,
      groupFields t (fs k r) (c k) S π g x ≤ E k r g)
    (hlo : ∀ k, b ∈ D k → ∀ r, r ≠ winner k → ∀ j ∈ s,
      0 < row k r j → lo k j ≤ error j)
    (hhi : ∀ k, b ∈ D k → ∀ r, r ≠ winner k → ∀ j ∈ s,
      row k r j < 0 → error j ≤ hi k j)
    (margin : ∀ k, b ∈ D k → ∀ r, r ≠ winner k →
      0 < anchoredAssembly (fs k r) (c k) S b - (∑ g, E k r g) +
        boxSupport s (row k r) (lo k) (hi k)) :
    ∃! w, ∀ r, r ≠ w → score r < score w := by
  obtain ⟨k, hk⟩ := cover
  have cert := region_hierarchy_all_rivals t (fs k) (c k) b S π (D k) hk
    (E k) s (winner k) score (row k) error (lo k) (hi k)
    (contact k hk) (hE k) (hlo k hk) (hhi k hk) (margin k hk)
  exact ⟨winner k, cert, fun w hw => strict_winner_unique score w (winner k) hw cert⟩

end
end VerificationKernel.Mechanics.Recovered.ConditionedDecision

end

section

/-! Strict complete native certificates identify an actual maximizing selector.
Eligibility, arithmetic contacts and source guards remain explicit. -/
namespace VerificationKernel.Mechanics.Recovered.NativeSelection

variable {E X Q K : Type*}

theorem maximal_choice_eq (score : E → ℝ) (eligible : E → Prop) (selected winner : E)
    (hselected : eligible selected) (hwinner : eligible winner)
    (hmax : ∀ r, eligible r → score r ≤ score selected)
    (hstrict : ∀ r, eligible r → r ≠ winner → score r < score winner) :
    selected = winner := by
  by_contra h
  exact (not_lt_of_ge (hmax winner hwinner)) (hstrict selected hselected h)

theorem all_rivals_choice_eq (score : E → ℝ) (selected winner : E)
    (hmax : ∀ r, score r ≤ score selected)
    (hstrict : ∀ r, r ≠ winner → score r < score winner) : selected = winner :=
  maximal_choice_eq score (fun _ => True) selected winner True.intro True.intro
    (fun r _ => hmax r) (fun r _ => hstrict r)

/-- This uses the owned selector, including its empty-roster and tie semantics. -/
theorem firstMax_eq_of_strict [LinearOrder E] (score : E → ℝ) (L : Finset E) (winner : E)
    (hwinner : winner ∈ L)
    (hstrict : ∀ r ∈ L, r ≠ winner → score r < score winner) :
    firstMax score L = some winner := by
  cases h : firstMax score L with
  | none =>
      have he := firstMax_eq_none_iff.mp h
      rw [he] at hwinner
      exact (Finset.notMem_empty winner hwinner).elim
  | some selected =>
      obtain ⟨hs, hm, _⟩ := firstMax_spec h
      exact congrArg some (maximal_choice_eq score (fun r => r ∈ L) selected winner
        hs hwinner hm hstrict)

/-- An executable region choice must actually admit the original input. -/
theorem guarded_choice_eq (score : X → E → ℝ) (selected : X → E)
    (I : Set X) (q : X → Q) (chooseRegion : Q → K) (D : K → Set X) (label : K → E)
    (hmax : ∀ x ∈ I, ∀ r, score x r ≤ score x (selected x))
    (hadmit : ∀ x ∈ I, x ∈ D (chooseRegion (q x)))
    (hcert : ∀ k, ∀ x ∈ I, x ∈ D k →
      ∀ r, r ≠ label k → score x r < score x (label k)) (x : X) (hx : x ∈ I) :
    selected x = label (chooseRegion (q x)) :=
  all_rivals_choice_eq (score x) (selected x) _ (hmax x hx)
    (hcert _ x hx (hadmit x hx))

section Hierarchy
open Finset Deciding DecidingComposition DecidingComposition.SourceCeiling CouplingHierarchy
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : ι → Type*}
  {G J R : Type*} [Fintype G] [DecidableEq G]

/-- Direct connection from the complete conditioned hierarchy/native account
to an actual maximizing source choice. No recovered-score equality is required. -/
theorem conditioned_hierarchy_choice_eq (t : Tree ι univ)
    (fs : R → (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι)
    (π : Component t → G) (D : Set (∀ i, A i)) (hb : b ∈ D)
    (E : R → G → ℝ) (s : Finset J) (selected winner : R)
    (score : R → ℝ) (row : R → J → ℝ) (error lo hi : J → ℝ)
    (hmax : ∀ r, score r ≤ score selected)
    (contact : ∀ r, r ≠ winner →
      score winner - score r = fs r b + ∑ j ∈ s, row r j * error j)
    (hE : ∀ r, r ≠ winner → ∀ x ∈ D, ∀ g, groupFields t (fs r) c S π g x ≤ E r g)
    (hlo : ∀ r, r ≠ winner → ∀ j ∈ s, 0 < row r j → lo j ≤ error j)
    (hhi : ∀ r, r ≠ winner → ∀ j ∈ s, row r j < 0 → error j ≤ hi j)
    (margin : ∀ r, r ≠ winner →
      0 < anchoredAssembly (fs r) c S b - (∑ g, E r g) + boxSupport s (row r) lo hi) :
    selected = winner :=
  all_rivals_choice_eq score selected winner hmax
    (ConditionedDecision.region_hierarchy_all_rivals t fs c b S π D hb E s winner
      score row error lo hi contact hE hlo hhi margin)

end Hierarchy
end VerificationKernel.Mechanics.Recovered.NativeSelection

end
