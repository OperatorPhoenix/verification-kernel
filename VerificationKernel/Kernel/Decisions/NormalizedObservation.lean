import VerificationKernel.Kernel.Decisions.NativeMargins
import VerificationKernel.Kernel.Decisions.NormalizedPolynomial
import VerificationKernel.Kernel.Decisions.NormalizedRead
import Mathlib.Data.Finset.Max

/-!
# Normalized Observation

Carry normalized-read bounds to the complete selected decision or protected set with the original tie rules.
-/

section

/-! Set observations retain every unsafe competitor and the actual tie contract.
The shared-state failure formula is an equivalence, not a mixture relaxation. -/
namespace VerificationKernel.Mechanics.Recovered.NormalizedSetDecision
noncomputable section
open NormalizedRegionLift
variable {J X E : Type*} [Fintype J] [Nonempty J]

def AllSafe (f : J → ℝ) (S : Set J) : Prop := ∀ j, Maximizes f j → j ∈ S
def SomeSafe (f : J → ℝ) (S : Set J) : Prop := ∃ j ∈ S, Maximizes f j

theorem exists_maximizer (f : J → ℝ) : ∃ j, Maximizes f j := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨j,fun k => hj k (Finset.mem_univ k)⟩

theorem all_safe_iff (f : J → ℝ) (S : Set J) :
    AllSafe f S ↔ ∀ j, j ∉ S → ∃ s ∈ S, f j < f s := by
  constructor
  · intro h j hj
    obtain ⟨k,hk⟩ := exists_maximizer f
    have hks := h k hk
    refine ⟨k,hks,lt_of_le_of_ne (hk j) ?_⟩
    intro he
    have hjm : Maximizes f j := by intro r; rw [he]; exact hk r
    exact hj (h j hjm)
  · intro h j hj
    by_contra hjs
    obtain ⟨s,_,hs⟩ := h j hjs
    exact (not_lt_of_ge (hj s)) hs

theorem unsafe_cell_iff (f : J → ℝ) (S : Set J) :
    ¬ AllSafe f S ↔ ∃ j, j ∉ S ∧ ∀ s ∈ S, f s ≤ f j := by
  rw [all_safe_iff]
  push Not
  rfl

theorem some_safe_iff (f : J → ℝ) (S : Set J) :
    SomeSafe f S ↔ ∀ j, j ∉ S → ∃ s ∈ S, f j ≤ f s := by
  constructor
  · rintro ⟨s,hs,hm⟩ j _
    exact ⟨s,hs,hm j⟩
  · intro h
    obtain ⟨j,hj⟩ := exists_maximizer f
    by_cases hs : j ∈ S
    · exact ⟨j,hs,hj⟩
    · obtain ⟨s,hs,hjs⟩ := h j hs
      exact ⟨s,hs,fun k => le_trans (hj k) hjs⟩

theorem weak_unsafe_cell_iff (f : J → ℝ) (S : Set J) :
    ¬ SomeSafe f S ↔ ∃ j, j ∉ S ∧ ∀ s ∈ S, f s < f j := by
  rw [some_safe_iff f S]
  push Not
  rfl

omit [Fintype J] [Nonempty J] in
/-- This bridge uses complete native scores; no particular safe row is fixed. -/
theorem native_set_choice (realScore nativeScore : J → ℝ) (S : Set J)
    (delta : J → J → ℝ) (selected : J)
    (hmax : Maximizes nativeScore selected)
    (hcontact : ∀ s ∈ S, ∀ j, j ∉ S →
      realScore s-realScore j-delta s j ≤ nativeScore s-nativeScore j)
    (hgap : ∀ j, j ∉ S → ∃ s ∈ S, delta s j < realScore s-realScore j) :
    selected ∈ S := by
  by_contra hs
  obtain ⟨s,hss,hg⟩ := hgap selected hs
  have hc := hcontact s hss selected hs
  have hm := hmax s
  linarith

omit [Fintype J] [Nonempty J] in
theorem route_pullback (f : X → J → ℝ) (S : Set J) (R : Set X)
    {U : Type*} (domain : Set U) (route : U → X)
    (hland : ∀ u ∈ domain, route u ∈ R)
    (hsafe : ∀ x ∈ R, AllSafe (f x) S) :
    ∀ u ∈ domain, AllSafe (f (route u)) S :=
  fun u hu => hsafe (route u) (hland u hu)

omit [Fintype J] [Nonempty J] in
/-- A downstream observation may consume the set only if it is constant on it. -/
theorem set_observation {Y : Type*} (f : J → ℝ) (S : Set J) (obs : J → Y)
    (y : Y) (j : J) (hsafe : AllSafe f S) (hmax : Maximizes f j)
    (hobs : ∀ s ∈ S, obs s = y) : obs j = y := hobs j (hsafe j hmax)

/- `Maximizes`, `FirstMax`, `first_max_of_gap_bounds` and the roster bridge
`firstMax_eq_some_iff_roster` stand in `Semantics/Simulation.lean` (section `DecisionSelector`, this
namespace), upstream of the fidelity law's decision theorems, which are proved from them (A8, lane
SEAM2).  Their names and statements are unchanged. -/

omit [Fintype J] [Nonempty J] in
theorem first_max_unique [LinearOrder J] (f : J → ℝ) (j k : J)
    (hj : FirstMax f j) (hk : FirstMax f k) : j=k := by
  rcases lt_trichotomy j k with h|h|h
  · exact False.elim ((not_lt_of_ge (hj.1 k)) (hk.2 j h))
  · exact h
  · exact False.elim ((not_lt_of_ge (hk.1 j)) (hj.2 k h))

/-- The complete ordered cells form a disjoint exhaustive implicit cover.
This does not enumerate connected cells or realize free internal coordinates. -/
theorem first_max_exists_unique [LinearOrder J] (f : J → ℝ) :
    ∃! j, FirstMax f j := by
  classical
  cases hs : firstMax f Finset.univ with
  | none =>
      exact False.elim (Finset.univ_nonempty.ne_empty (firstMax_eq_none_iff.mp hs))
  | some j =>
      obtain ⟨_, hm, ht⟩ := firstMax_spec hs
      have first : FirstMax f j := ⟨fun k => hm k (Finset.mem_univ k), fun k hk =>
        lt_of_le_of_ne (hm k (Finset.mem_univ k))
          (fun he => (not_le_of_gt hk) (ht k (Finset.mem_univ k) he))⟩
      exact ⟨j, first, fun i hi => first_max_unique f i j hi first⟩

omit [Nonempty J] in
/-- **C1 on a whole finite index type**: the function over the full roster is the predicate (the
direction `first_max_exists_unique` uses, and its converse). -/
theorem firstMax_univ_eq_some_iff [LinearOrder J] (f : J → ℝ) (j : J) :
    firstMax f Finset.univ = some j ↔ FirstMax f j := by
  rw [firstMax_eq_some_iff_beats]
  constructor
  · rintro ⟨-, hmax, hearly⟩
    exact ⟨fun k => hmax k (Finset.mem_univ k), fun k hk => hearly k (Finset.mem_univ k) hk⟩
  · rintro ⟨hmax, hearly⟩
    exact ⟨Finset.mem_univ j, fun b _ => hmax b, fun b _ hlt => hearly b hlt⟩

/-- The two first maxima and the decision theorem inhabited (A8, lanes SEAM and SEAM2): two
candidates, the later the ideal winner by `1`; the realized gap moved by a half against a band of a
half on the earlier rival.  The fidelity law's `firstMax_stable_of_rival_gaps`, whose one proof is
this root row's `first_max_of_gap_bounds` (through `firstMax_eq_some_of_gap_bounds`), keeps the
winner, and the root row's predicate holds of it. -/
example : firstMax (fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) Finset.univ = some true ∧
    FirstMax (fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) true := by
  have hσ : firstMax (fun b : Bool => if b then (1 : ℝ) else 0) Finset.univ = some true := by
    rw [firstMax_eq_some_iff_beats]
    refine ⟨Finset.mem_univ _, fun b _ => ?_, fun b _ hb => ?_⟩
    · cases b <;> norm_num
    · cases b
      · norm_num
      · exact absurd hb (lt_irrefl _)
  have h := firstMax_stable_of_rival_gaps (W := fun _ => 1 / 2)
    (τ := fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) hσ
    (fun b _ hb => by
      cases b
      · norm_num
      · exact absurd rfl hb)
    (fun b _ hb => by
      cases b
      · exact ⟨fun _ => by norm_num, fun h => absurd h (by decide)⟩
      · exact absurd rfl hb)
  exact ⟨h, (firstMax_univ_eq_some_iff _ _).1 h⟩

omit [Fintype J] [Nonempty J] in
/-- Every other rival strictly below both members of a pair: the complete first-maximum choice
is the pair comparison, the earlier member owning the tie (A1 P2's draft; A2 SLICE, 2026-11-08). -/
theorem first_max_pair_iff [LinearOrder J] (f : J → ℝ) (a b : J) (hab : a < b)
    (others : ∀ k, k ≠ a → k ≠ b → f k < f a ∧ f k < f b) :
    (FirstMax f a ↔ f b ≤ f a) ∧ (FirstMax f b ↔ f a < f b) := by
  refine ⟨⟨fun h => h.1 b, fun h => ⟨fun k => ?_, fun k hk => ?_⟩⟩,
          ⟨fun h => h.2 a hab, fun h => ⟨fun k => ?_, fun k hk => ?_⟩⟩⟩
  · rcases eq_or_ne k a with rfl | ka
    · exact le_rfl
    rcases eq_or_ne k b with rfl | kb
    · exact h
    exact (others k ka kb).1.le
  · exact (others k (ne_of_lt hk) (ne_of_lt (hk.trans hab))).1
  · rcases eq_or_ne k b with rfl | kb
    · exact le_rfl
    rcases eq_or_ne k a with rfl | ka
    · exact h.le
    exact (others k ka kb).2.le
  · rcases eq_or_ne k a with rfl | ka
    · exact h
    exact (others k ka (ne_of_lt hk)).2

omit [Fintype J] [Nonempty J] in
theorem first_max_positive_scale [LinearOrder J] (f : J → ℝ) (j : J)
    (t : ℝ) (ht : 0<t) : FirstMax f j ↔ FirstMax (fun k => f k*t) j := by
  simp only [FirstMax,Maximizes,mul_le_mul_iff_left₀ ht,mul_lt_mul_iff_left₀ ht]

section Normalized
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype J] [Nonempty J] in
theorem first_max_normalized_iff [LinearOrder J] (D eps : ℝ) (a : J → E)
    (c : J → ℝ) (x : E) (t : ℝ) (j : J)
    (hD : 0<D) (heps : 0<eps) (hg : Graph D eps x t) :
    FirstMax (fun k => read D eps (a k) (c k) x) j ↔
    FirstMax (fun k => inner ℝ (a k) x + c k*t) j := by
  have he : (fun k => read D eps (a k) (c k) x*t) =
      (fun k => inner ℝ (a k) x+c k*t) :=
    funext (fun k => read_scaled D eps (a k) x (c k) t hD heps hg)
  rw [← he]
  exact first_max_positive_scale _ j t hg.1

theorem region_unsafe_iff (D eps : ℝ) (a : J → E) (c : J → ℝ)
    (S : Set J) (R : Set E) (hD : 0 < D) (heps : 0 < eps) :
    (∃ x ∈ R, ¬ AllSafe (fun j => read D eps (a j) (c j) x) S) ↔
    ∃ x ∈ R, ∃ t, Graph D eps x t ∧
      ∃ j, j ∉ S ∧ ∀ s ∈ S, comparison (a s) (a j) (c s) (c j) 0 t x ≤ 0 := by
  constructor
  · rintro ⟨x,hx,hbad⟩
    obtain ⟨j,hj,hall⟩ := (unsafe_cell_iff _ S).mp hbad
    refine ⟨x,hx,scale D eps x,graph_scale D eps x hD heps,j,hj,?_⟩
    intro s hs
    have h := strict_margin_iff D eps (a s) (a j) x (c s) (c j) 0
      (scale D eps x) hD heps (graph_scale D eps x hD heps)
    have hn : ¬ (0 < read D eps (a s) (c s) x-read D eps (a j) (c j) x) := by
      have hh := hall s hs
      linarith
    exact le_of_not_gt (fun hp => hn (h.mpr hp))
  · rintro ⟨x,hx,t,hg,j,hj,hall⟩
    refine ⟨x,hx,(unsafe_cell_iff _ S).mpr ⟨j,hj,?_⟩⟩
    intro s hs
    have h := strict_margin_iff D eps (a s) (a j) x (c s) (c j) 0 t hD heps hg
    have hn : ¬ (0 < read D eps (a s) (c s) x-read D eps (a j) (c j) x) :=
      fun hp => (not_lt_of_ge (hall s hs)) (h.mp hp)
    linarith

end Normalized
end
end VerificationKernel.Mechanics.Recovered.NormalizedSetDecision

end

section

/-! The joint final-consumer law through the existing actual-choice bridge.
Every rival retains the same original x/x0/r and its native contact. -/
namespace VerificationKernel.Mechanics.Recovered.NormalizedReadDecision
open NormalizedReadSlice NormalizedReadBall
noncomputable section
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Zero folded rows use a constant branch; no unit direction is required. -/
theorem constant_read (D eps b : ℝ) (e x : E) : read D eps 0 b e x=b := by
  simp [NormalizedReadBall.read]

theorem native_choice (D eps r : ℝ) (x x0 : E) (A b mu contact : J → ℝ)
    (e v : J → E) (nativeScore : J → ℝ) (selected winner : J)
    (hD : 0 < D) (heps : 0 < eps)
    (hball : ‖x-x0‖^2 ≤ r^2)
    (hA : ∀ j, j ≠ winner → 0 ≤ A j)
    (he : ∀ j, j ≠ winner → ‖e j‖=1)
    (hv : ∀ j, j ≠ winner → inner ℝ (e j) (v j)=0)
    (hshared : ∀ j, j ≠ winner → x0=mu j • e j+v j)
    (hcontact : ∀ j, j ≠ winner →
      read D eps (A j) (b j) (e j) x - contact j ≤ nativeScore winner-nativeScore j)
    (hmax : ∀ j, nativeScore j ≤ nativeScore selected)
    (hcert : ∀ j, j ≠ winner → ∀ t, (t-mu j)^2 ≤ r^2 →
      contact j < envelope D eps (A j) (b j) r (mu j) ‖v j‖ t) :
    selected=winner := by
  apply NativeSelection.all_rivals_choice_eq nativeScore selected winner hmax
  intro j hj
  let t := inner ℝ (e j) x
  let w := x-t • e j
  obtain ⟨hw, hrep⟩ := chart (e j) x (he j hj)
  have hb : ‖(t-mu j) • e j+(w-v j)‖^2 ≤ r^2 := by
    rw [← sub_chart, hrep, ← hshared j hj]
    exact hball
  have ha := source_admitted (e j) (v j) w t (mu j) r (he j hj) (hv j hj) hw hb
  have hc := lt_of_lt_of_le (hcert j hj t (slice_bounds r (mu j) ‖v j‖ t ‖w‖ ha).1)
    (complete_lower D eps (A j) (b j) r (mu j) ‖v j‖ t ‖w‖ hD heps (hA j hj) ha)
  have hr : read D eps (A j) (b j) (e j) x = score D eps (A j) (b j) t ‖w‖ := by
    rw [← hrep, read_chart D eps (A j) (b j) t (e j) w (he j hj) hw]
  have hn := hcontact j hj
  rw [hr] at hn
  linarith

end
end VerificationKernel.Mechanics.Recovered.NormalizedReadDecision

end

section

namespace VerificationKernel.Mechanics.Recovered.NormalizedQuarticBall
open NormalizedQuarticCore NormalizedQuarticRule
noncomputable section

theorem variable_cover (A r mu : ℝ) (hA : 0<A) (p : ℝ → Prop) :
    (∀ t, (t-mu)^2≤r^2 → p (A*t)) ↔
      (∀ z, 0≤A^2*r^2-(z-A*mu)^2 → p z) := by
  have hA0 : A≠0 := ne_of_gt hA
  have hAA : 0<A^2 := sq_pos_of_pos hA
  constructor
  · intro h z hz
    have ha : A*(z/A)=z := mul_div_cancel₀ z hA0
    have hid : A^2*((z/A-mu)^2-r^2)=(z-A*mu)^2-A^2*r^2 := by
      calc
        _ = (A*(z/A)-A*mu)^2-A^2*r^2 := by ring
        _ = _ := by rw [ha]
    have ht : (z/A-mu)^2≤r^2 := by nlinarith
    simpa only [ha] using h (z/A) ht
  · intro h t ht
    apply h
    have hid : A^2*r^2-(A*t-A*mu)^2=A^2*(r^2-(t-mu)^2) := by ring
    rw [hid]
    exact mul_nonneg hAA.le (sub_nonneg.mpr ht)

theorem slice_weak (D eps A b r mu beta c : ℝ)
    (hD : 0<D) (he : 0<eps) (hA : 0<A) (hb : 0≤beta) :
    (∀ t, (t-mu)^2≤r^2 → c≤NormalizedReadSlice.envelope D eps A b r mu beta t) ↔
      (∀ z, 0≤A^2*r^2-(z-A*mu)^2 →
        Weak (D*A^2) eps z ((A*beta)^2) (A^2*r^2-(z-A*mu)^2) (c-b)) := by
  rw [← variable_cover A r mu hA]
  apply forall_congr'
  intro t
  constructor
  · intro h ht
    have hq := (source_weak D eps A b r mu beta t c hD he hA hb).mp (h ht)
    rwa [radius_polynomial A r mu t ht] at hq
  · intro h ht
    apply (source_weak D eps A b r mu beta t c hD he hA hb).mpr
    rw [radius_polynomial A r mu t ht]
    exact h ht

theorem slice_strict (D eps A b r mu beta c : ℝ)
    (hD : 0<D) (he : 0<eps) (hA : 0<A) (hb : 0≤beta) :
    (∀ t, (t-mu)^2≤r^2 → c<NormalizedReadSlice.envelope D eps A b r mu beta t) ↔
      (∀ z, 0≤A^2*r^2-(z-A*mu)^2 →
        Strict (D*A^2) eps z ((A*beta)^2) (A^2*r^2-(z-A*mu)^2) (c-b)) := by
  rw [← variable_cover A r mu hA]
  apply forall_congr'
  intro t
  constructor
  · intro h ht
    have hq := (source_strict D eps A b r mu beta t c hD he hA hb).mp (h ht)
    rwa [radius_polynomial A r mu t ht] at hq
  · intro h ht
    apply (source_strict D eps A b r mu beta t c hD he hA hb).mpr
    rw [radius_polynomial A r mu t ht]
    exact h ht

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ball_weak (D eps A b r mu c : ℝ) (e v u : E)
    (hD : 0<D) (heps : 0<eps) (hA : 0<A)
    (he : ‖e‖=1) (hv : inner ℝ e v=0) (hu : ‖u‖=1) (heu : inner ℝ e u=0) :
    (∀ x : E, ‖x-(mu • e+v)‖^2≤r^2 → c≤NormalizedReadBall.read D eps A b e x) ↔
      (∀ z, 0≤A^2*r^2-(z-A*mu)^2 →
        Weak (D*A^2) eps z ((A*‖v‖)^2) (A^2*r^2-(z-A*mu)^2) (c-b)) := by
  exact (NormalizedReadBall.threshold_iff D eps A b r mu c e v u hD heps hA.le
    he hv hu heu).trans (slice_weak D eps A b r mu ‖v‖ c hD heps hA (norm_nonneg _))

theorem ball_strict (D eps A b r mu c : ℝ) (e v u : E)
    (hD : 0<D) (heps : 0<eps) (hA : 0<A)
    (he : ‖e‖=1) (hv : inner ℝ e v=0) (hu : ‖u‖=1) (heu : inner ℝ e u=0) :
    (∀ x : E, ‖x-(mu • e+v)‖^2≤r^2 → c<NormalizedReadBall.read D eps A b e x) ↔
      (∀ z, 0≤A^2*r^2-(z-A*mu)^2 →
        Strict (D*A^2) eps z ((A*‖v‖)^2) (A^2*r^2-(z-A*mu)^2) (c-b)) := by
  exact (NormalizedReadBall.strict_threshold_iff D eps A b r mu c e v u hD heps hA.le
    he hv hu heu).trans (slice_strict D eps A b r mu ‖v‖ c hD heps hA (norm_nonneg _))

theorem gram_binding (A mu beta : ℝ) :
    A^2*(mu^2+beta^2)-(A*mu)^2=(A*beta)^2 := by ring

variable {J : Type*}

theorem native_choice (D eps r : ℝ) (x x0 : E) (A b mu contact : J → ℝ)
    (e v : J → E) (nativeScore : J → ℝ) (selected winner : J)
    (hD : 0<D) (heps : 0<eps) (hball : ‖x-x0‖^2≤r^2)
    (hA : ∀ j, j≠winner → 0≤A j)
    (he : ∀ j, j≠winner → ‖e j‖=1)
    (hv : ∀ j, j≠winner → inner ℝ (e j) (v j)=0)
    (hshared : ∀ j, j≠winner → x0=mu j • e j+v j)
    (hcontact : ∀ j, j≠winner → NormalizedReadBall.read D eps (A j) (b j) (e j) x
      - contact j ≤ nativeScore winner-nativeScore j)
    (hmax : ∀ j, nativeScore j≤nativeScore selected)
    (hcert : ∀ j, j≠winner → if A j=0 then contact j<b j else
      ∀ z, 0≤(A j)^2*r^2-(z-A j*mu j)^2 →
        Strict (D*(A j)^2) eps z ((A j*‖v j‖)^2)
          ((A j)^2*r^2-(z-A j*mu j)^2) (contact j-b j)) : selected=winner := by
  apply NormalizedReadDecision.native_choice D eps r x x0 A b mu contact e v
    nativeScore selected winner hD heps hball hA
    he hv hshared hcontact hmax
  intro j hj
  have hc := hcert j hj
  by_cases hz : A j=0
  · simp only [if_pos hz] at hc
    intro t _
    simpa [NormalizedReadSlice.envelope, NormalizedReadSlice.score, hz] using hc
  · simp only [if_neg hz] at hc
    exact (slice_strict D eps (A j) (b j) r (mu j) ‖v j‖ (contact j)
      hD heps (lt_of_le_of_ne (hA j hj) (Ne.symm hz)) (norm_nonneg _)).mpr hc

end
end VerificationKernel.Mechanics.Recovered.NormalizedQuarticBall

namespace VerificationKernel.Mechanics.Recovered.ScoreOrderObservation
noncomputable section
open NormalizedSetDecision

/-- Complete weak order, including ties. Absolute scores and normalized
probabilities are different observations and need their own contracts. -/
def SameOrder {I : Type*} (s t : I → ℝ) : Prop :=
  ∀ i j, s i ≤ s j ↔ t i ≤ t j

/-- The earlier member owns a tie in this two-entry ordered roster. -/
def pairFirst {I : Type*} (s : I → ℝ) (i j : I) : I :=
  if s j ≤ s i then i else j

theorem pair_first_eq_left {I : Type*} (s : I → ℝ) (i j : I) (distinct : i ≠ j) :
    pairFirst s i j = i ↔ s j ≤ s i := by
  by_cases h : s j ≤ s i
  · simp [pairFirst, h]
  · simp [pairFirst, h, Ne.symm distinct]

/-- All ordered pairs determine exactly the same decision-only quotient as
all score comparisons. This says nothing about original attainability. -/
theorem same_order_iff_pairs {I : Type*} (s t : I → ℝ) :
    SameOrder s t ↔ ∀ i j, pairFirst s i j = pairFirst t i j := by
  constructor
  · intro h i j
    by_cases hs : s j ≤ s i
    · simp [pairFirst, hs, (h j i).mp hs]
    · have ht : ¬ t j ≤ t i := fun ht => hs ((h j i).mpr ht)
      simp [pairFirst, hs, ht]
  · intro h i j
    by_cases same : i=j
    · subst j; simp
    · calc
        s i ≤ s j ↔ pairFirst s j i = j := (pair_first_eq_left s j i (Ne.symm same)).symm
        _ ↔ pairFirst t j i = j := by rw [h j i]
        _ ↔ t i ≤ t j := pair_first_eq_left t j i (Ne.symm same)

/-- The signature transports the complete ordered first-max condition on
ANY roster. Its source binding must keep that roster independent of scores. -/
theorem first_max_transport {I J : Type*} [LinearOrder J]
    (s t : I → ℝ) (menu : J → I) (chosen : J) (order : SameOrder s t) :
    FirstMax (s ∘ menu) chosen ↔ FirstMax (t ∘ menu) chosen := by
  constructor
  · rintro ⟨maximum, earlier⟩
    refine ⟨fun j => (order (menu j) (menu chosen)).mp (maximum j), ?_⟩
    intro j hj
    apply lt_of_not_ge
    intro bad
    exact (not_le_of_gt (earlier j hj)) ((order (menu chosen) (menu j)).mpr bad)
  · rintro ⟨maximum, earlier⟩
    refine ⟨fun j => (order (menu j) (menu chosen)).mpr (maximum j), ?_⟩
    intro j hj
    apply lt_of_not_ge
    intro bad
    exact (not_le_of_gt (earlier j hj)) ((order (menu chosen) (menu j)).mp bad)

/-- A changed comparison supplies a concrete separating two-entry roster.
It is a new eligible set, not permission to drop rivals from an old claim. -/
theorem pair_witness_of_order_difference {I : Type*} (s t : I → ℝ)
    (different : ¬ SameOrder s t) :
    ∃ i j, i ≠ j ∧ pairFirst s i j ≠ pairFirst t i j := by
  classical
  have bad : ¬ ∀ i j, pairFirst s i j = pairFirst t i j :=
    fun h => different ((same_order_iff_pairs s t).mpr h)
  push Not at bad
  obtain ⟨i,j,h⟩ := bad
  refine ⟨i,j,?_,h⟩
  intro same
  subst j
  simp [pairFirst] at h

/-- Strictly separated groups let every roster discard all lower groups.
The retained group still owes its complete first-max and earlier-tie checks. -/
theorem grouped_first_max {J G : Type*} [LinearOrder J] [LinearOrder G]
    (f : J → ℝ) (group : J → G) (chosen : J)
    (separated : ∀ i j, group i < group j → f i < f j) :
    FirstMax f chosen ↔
      (∀ j, group j ≤ group chosen) ∧
      (∀ j, group j = group chosen → f j ≤ f chosen) ∧
      (∀ j, j < chosen → group j = group chosen → f j < f chosen) := by
  constructor
  · intro h
    refine ⟨?_,fun j _ => h.1 j,fun j hj _ => h.2 j hj⟩
    intro j
    by_contra bad
    exact (not_lt_of_ge (h.1 j)) (separated chosen j (lt_of_not_ge bad))
  · rintro ⟨top,maximum,earlier⟩
    constructor
    · intro j
      rcases lt_or_eq_of_le (top j) with lower|same
      · exact le_of_lt (separated j chosen lower)
      · exact maximum j same
    · intro j hj
      rcases lt_or_eq_of_le (top j) with lower|same
      · exact separated j chosen lower
      · exact earlier j hj same

/-- One retained anchor excludes every outside rival. The remaining first-max
still carries every retained competitor and the original roster tie order. -/
theorem dominated_first_max {J : Type*} [LinearOrder J]
    (f : J → ℝ) (keep : Set J) (anchor chosen : J)
    (retained : anchor ∈ keep)
    (excluded : ∀ j, j ∉ keep → f j < f anchor) :
    FirstMax f chosen ↔ chosen ∈ keep ∧
      (∀ j ∈ keep, f j ≤ f chosen) ∧
      (∀ j ∈ keep, j < chosen → f j < f chosen) := by
  constructor
  · intro h
    have member : chosen ∈ keep := by
      by_contra bad
      exact (not_lt_of_ge (h.1 anchor)) (excluded chosen bad)
    exact ⟨member, fun j _ => h.1 j, fun j _ hj => h.2 j hj⟩
  · rintro ⟨_, maximum, earlier⟩
    have bound := maximum anchor retained
    constructor
    · intro j
      by_cases hj : j ∈ keep
      · exact maximum j hj
      · exact le_of_lt ((excluded j hj).trans_le bound)
    · intro j hbefore
      by_cases hj : j ∈ keep
      · exact earlier j hj hbefore
      · exact (excluded j hj).trans_le bound

/-- Pointwise interval membership is on the same original. No independent
attainment or numerical equality is inferred from the interval groups. -/
theorem interval_group_order {X I G : Type*} [LT G]
    (domain : Set X) (score : X → I → ℝ) (group : I → G)
    (lo hi : I → ℝ)
    (bounds : ∀ x ∈ domain, ∀ i, score x i ∈ Set.Icc (lo i) (hi i))
    (separated : ∀ i j, group i < group j → hi i < lo j) :
    ∀ x ∈ domain, ∀ i j, group i < group j → score x i < score x j := by
  intro x hx i j hij
  exact lt_of_le_of_lt (bounds x hx i).2
    (lt_of_lt_of_le (separated i j hij) (bounds x hx j).1)

end
end VerificationKernel.Mechanics.Recovered.ScoreOrderObservation

end
