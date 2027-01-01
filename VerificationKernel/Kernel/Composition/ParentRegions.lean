import VerificationKernel.Kernel.Decisions.NormalizedObservation
import VerificationKernel.Kernel.Semantics.Simulation
import Mathlib.Data.Matrix.Mul

/-!
# Parent Regions

Derive parent decision regions from common-drive factors, attainable score envelopes and the protected successor signature.
-/

section

/-! Exact finite score envelopes, consequence cells and inherited fine tie priority.
Labels must have nonempty fibers. Arbitrary labels can be restricted to their range.
Every maximum in these laws is taken at one shared source assignment. -/
namespace VerificationKernel.Mechanics.Recovered.ScoreEnvelope
noncomputable section
open NormalizedSetDecision
variable {J K L X : Type*} [Fintype J]

def fiber (g : J → K) (k : K) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => g j = k)

theorem mem_fiber (g : J → K) (k : K) (j : J) :
    j ∈ fiber g k ↔ g j = k := by
  classical
  simp [fiber]

theorem fiber_nonempty (g : J → K) (onto : Function.Surjective g) (k : K) :
    (fiber g k).Nonempty := by
  obtain ⟨j,hj⟩ := onto k
  exact ⟨j,(mem_fiber g k j).2 hj⟩

def envelope (g : J → K) (onto : Function.Surjective g) (f : J → ℝ) (k : K) : ℝ :=
  (fiber g k).sup' (fiber_nonempty g onto k) f

theorem envelope_attains (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (k : K) : ∃ j, g j = k ∧ f j = envelope g onto f k := by
  obtain ⟨j,hj,he⟩ := (fiber g k).exists_mem_eq_sup' (fiber_nonempty g onto k) f
  exact ⟨j,(mem_fiber g k j).1 hj,he.symm⟩

theorem le_envelope (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (j : J) : f j ≤ envelope g onto f (g j) := by
  exact (fiber g (g j)).le_sup' f ((mem_fiber g (g j) j).2 rfl)

theorem envelope_le (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (k : K) (a : ℝ) (h : ∀ j, g j = k → f j ≤ a) :
    envelope g onto f k ≤ a := by
  apply (Finset.sup'_le_iff (fiber_nonempty g onto k) f).2
  intro j hj
  exact h j ((mem_fiber g k j).1 hj)

theorem envelope_eq (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (k : K) (a : ℝ)
    (hbound : ∀ j, g j = k → f j ≤ a) (hattain : ∃ j, g j = k ∧ f j = a) :
    envelope g onto f k = a := by
  apply le_antisymm (envelope_le g onto f k a hbound)
  obtain ⟨j,hj,he⟩ := hattain
  simpa [hj,he] using le_envelope g onto f j

/-- The parent maximizing relation is the image of the complete fine relation. -/
theorem maximizes_iff (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (k : K) :
    Maximizes (envelope g onto f) k ↔ ∃ j, g j = k ∧ Maximizes f j := by
  constructor
  · intro hm
    obtain ⟨j,hj,he⟩ := envelope_attains g onto f k
    refine ⟨j,hj,fun r => ?_⟩
    rw [he]
    exact (le_envelope g onto f r).trans (hm (g r))
  · rintro ⟨j,hj,hm⟩ l
    obtain ⟨r,_,hr⟩ := envelope_attains g onto f l
    rw [← hr]
    have hb := (hm r).trans (le_envelope g onto f j)
    simpa [hj] using hb

theorem winner_cells (g : X → J → K) (onto : ∀ x, Function.Surjective (g x))
    (f : X → J → ℝ) (k : K) :
    {x | Maximizes (envelope (g x) (onto x) (f x)) k} =
      {x | ∃ j, g x j = k ∧ Maximizes (f x) j} := by
  ext x
  exact maximizes_iff (g x) (onto x) (f x) k

theorem all_safe_envelope_iff (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (S : Set K) :
    AllSafe f (g ⁻¹' S) ↔ AllSafe (envelope g onto f) S := by
  constructor
  · intro h k hk
    obtain ⟨j,hj,hm⟩ := (maximizes_iff g onto f k).1 hk
    simpa [hj] using h j hm
  · intro h j hj
    exact h (g j) ((maximizes_iff g onto f (g j)).2 ⟨j,rfl,hj⟩)

theorem all_one_iff [Nonempty J] (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (k : K) :
    (∀ j, Maximizes f j → g j = k) ↔
      ∀ l, l ≠ k → envelope g onto f l < envelope g onto f k := by
  constructor
  · intro h l hl
    have hs : AllSafe f {j | g j = k} := h
    obtain ⟨r,hr,he⟩ := envelope_attains g onto f l
    have hrn : r ∉ {j | g j = k} := by simpa [hr] using hl
    obtain ⟨s,hs,hlt⟩ := (all_safe_iff f {j | g j = k}).1 hs r hrn
    have hb := le_envelope g onto f s
    change g s = k at hs
    rw [hs] at hb
    rw [← he]
    exact hlt.trans_le hb
  · intro h j hj
    by_contra hne
    have hlt := h (g j) hne
    obtain ⟨s,_,he⟩ := envelope_attains g onto f k
    have hb := (hj s).trans (le_envelope g onto f j)
    rw [he] at hb
    exact (not_lt_of_ge hb) hlt

/-- Recursive grouping computes exactly the same envelope as direct grouping. -/
theorem regroup [Fintype K] (g : J → K) (onto : Function.Surjective g)
    (h : K → L) (hon : Function.Surjective h) (f : J → ℝ) (l : L) :
    envelope h hon (envelope g onto f) l = envelope (h ∘ g) (hon.comp onto) f l := by
  apply le_antisymm
  · apply envelope_le
    intro k hk
    apply envelope_le
    intro j hj
    have hb := le_envelope (h ∘ g) (hon.comp onto) f j
    change f j ≤ envelope (h ∘ g) (hon.comp onto) f (h (g j)) at hb
    simpa only [hj,hk] using hb
  · apply envelope_le
    intro j hj
    have hb := (le_envelope g onto f j).trans
      (le_envelope h hon (envelope g onto f) (g j))
    simpa [Function.comp_def] using (hj ▸ hb)

theorem envelope_affine (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (k : K) (t c : ℝ) (ht : 0 ≤ t) :
    envelope g onto (fun j => f j * t + c) k = envelope g onto f k * t + c := by
  apply envelope_eq
  · intro j hj
    have hb : f j ≤ envelope g onto f k := by simpa [hj] using le_envelope g onto f j
    have hm := mul_le_mul_of_nonneg_right hb ht
    linarith
  · obtain ⟨j,hj,he⟩ := envelope_attains g onto f k
    exact ⟨j,hj,by rw [he]⟩

/-- A parent load constant on each fiber acts directly on the envelope. -/
theorem envelope_class_load (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (load : K → ℝ) (k : K) :
    envelope g onto (fun j => f j + load (g j)) k = envelope g onto f k + load k := by
  apply envelope_eq
  · intro j hj
    have hb := le_envelope g onto f j
    rw [hj] at hb ⊢
    linarith
  · obtain ⟨j,hj,he⟩ := envelope_attains g onto f k
    exact ⟨j,hj,by rw [hj,he]⟩

/-- This canonical restriction never fabricates an empty-class score. -/
def attained (g : J → K) (j : J) : Set.range g := ⟨g j,j,rfl⟩

omit [Fintype J] in
theorem attained_surjective (g : J → K) : Function.Surjective (attained g) := by
  rintro ⟨k,j,hj⟩
  exact ⟨j,Subtype.ext hj⟩

/-- Parent cells remain exact when labels appear or disappear across states. -/
theorem attained_winner_cells (g : X → J → K) (f : X → J → ℝ) (k : K) :
    {x | ∃ hk : k ∈ Set.range (g x),
      Maximizes (envelope (attained (g x)) (attained_surjective (g x)) (f x)) ⟨k,hk⟩} =
      {x | ∃ j, g x j = k ∧ Maximizes (f x) j} := by
  ext x
  constructor
  · rintro ⟨hk,hm⟩
    obtain ⟨j,hj,hjm⟩ := (maximizes_iff _ _ _ _).1 hm
    exact ⟨j,congrArg Subtype.val hj,hjm⟩
  · rintro ⟨j,hj,hm⟩
    refine ⟨⟨j,hj⟩,?_⟩
    exact (maximizes_iff _ _ _ _).2 ⟨j,Subtype.ext hj,hm⟩

theorem selected_consequence [Nonempty J] (g : J → K) (f : J → ℝ)
    (target : Set.range g) (j : J) (hj : Maximizes f j)
    (hgap : ∀ k, k ≠ target →
      envelope (attained g) (attained_surjective g) f k <
        envelope (attained g) (attained_surjective g) f target) : g j = target.val := by
  have he := (all_one_iff (attained g) (attained_surjective g) f target).2 hgap j hj
  exact congrArg Subtype.val he

/-- A sufficient native class bridge, with explicit uniform per-rival-class contacts. -/
theorem native_envelope_choice (g : J → K) (onto : Function.Surjective g)
    (f n : J → ℝ) (delta : K → ℝ) (target : K) (j : J) (hj : Maximizes n j)
    (hcontact : ∀ s, g s = target → ∀ r, g r ≠ target →
      f s - f r - delta (g r) ≤ n s - n r)
    (hgap : ∀ k, k ≠ target → delta k < envelope g onto f target - envelope g onto f k) :
    g j = target := by
  apply native_set_choice f n {r | g r = target} (fun _ r => delta (g r)) j hj
  · exact hcontact
  · intro r hr
    obtain ⟨s,hs,he⟩ := envelope_attains g onto f target
    refine ⟨s,hs,?_⟩
    have hg := hgap (g r) hr
    have hb := le_envelope g onto f r
    rw [he]
    linarith

section Priority
variable [LinearOrder J]

theorem fiber_first_exists (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (k : K) : ∃ j, firstMax f (fiber g k) = some j := by
  cases he : firstMax f (fiber g k) with
  | none => exact False.elim ((fiber_nonempty g onto k).ne_empty (firstMax_eq_none_iff.1 he))
  | some j => exact ⟨j,rfl⟩

def leader (g : J → K) (onto : Function.Surjective g) (f : J → ℝ) (k : K) : J :=
  Classical.choose (fiber_first_exists g onto f k)

theorem leader_spec (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (k : K) :
    g (leader g onto f k) = k ∧ f (leader g onto f k) = envelope g onto f k ∧
      ∀ j, g j = k → f j = envelope g onto f k → leader g onto f k ≤ j := by
  have h := firstMax_spec (Classical.choose_spec (fiber_first_exists g onto f k))
  change leader g onto f k ∈ fiber g k ∧ _ at h
  have hg := (mem_fiber g k _).1 h.1
  have he : f (leader g onto f k) = envelope g onto f k := by
    apply le_antisymm
    · simpa [hg] using le_envelope g onto f (leader g onto f k)
    · exact envelope_le g onto f k _ (fun j hj => h.2.1 j ((mem_fiber g k j).2 hj))
  refine ⟨hg,he,fun j hj hjf => ?_⟩
  exact h.2.2 j ((mem_fiber g k j).2 hj) (hjf.trans he.symm)

/-- The same parent loading preserves the original within-fiber priority. -/
theorem leader_class_load (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (load : K → ℝ) (k : K) :
    leader g onto (fun j => f j + load (g j)) k = leader g onto f k := by
  have ho := leader_spec g onto f k
  have hn := leader_spec g onto (fun j => f j + load (g j)) k
  apply le_antisymm
  · apply hn.2.2 _ ho.1
    rw [ho.1,ho.2.1,envelope_class_load]
  · apply ho.2.2 _ hn.1
    have he := hn.2.1
    rw [hn.1,envelope_class_load] at he
    linarith

def EnvelopeFirst (g : J → K) (onto : Function.Surjective g) (f : J → ℝ) (k : K) : Prop :=
  Maximizes (envelope g onto f) k ∧ ∀ l,
    envelope g onto f l = envelope g onto f k → leader g onto f k ≤ leader g onto f l

omit [Fintype J] in
theorem first_max_le_of_tie (f : J → ℝ) (j : J) (hj : FirstMax f j)
    (r : J) (he : f r = f j) : j ≤ r := by
  apply le_of_not_gt
  intro hr
  exact (ne_of_lt (hj.2 r hr)) he

/-- Compare envelope scores, then the original fine attaining indices. -/
theorem envelope_first_iff (g : J → K) (onto : Function.Surjective g)
    (f : J → ℝ) (k : K) :
    EnvelopeFirst g onto f k ↔ ∃ j, g j = k ∧ FirstMax f j := by
  constructor
  · rintro ⟨hm,hpriority⟩
    have hk := leader_spec g onto f k
    have hg : Maximizes f (leader g onto f k) := by
      intro r
      rw [hk.2.1]
      exact (le_envelope g onto f r).trans (hm (g r))
    refine ⟨leader g onto f k,hk.1,hg,fun r hr => ?_⟩
    apply lt_of_le_of_ne (hg r)
    intro he
    have her : envelope g onto f (g r) = envelope g onto f k := by
      apply le_antisymm (hm (g r))
      simpa [he,hk.2.1] using le_envelope g onto f r
    have hp := hpriority (g r) her
    have hl := (leader_spec g onto f (g r)).2.2 r rfl (by rw [her,he,hk.2.1])
    exact (not_le_of_gt hr) (hp.trans hl)
  · rintro ⟨j,hj,hm⟩
    have henv : envelope g onto f k = f j := envelope_eq g onto f k (f j)
      (fun r _ => hm.1 r) ⟨j,hj,rfl⟩
    have hk := leader_spec g onto f k
    have hjlead : leader g onto f k = j := le_antisymm
      (hk.2.2 j hj henv.symm) (first_max_le_of_tie f j hm _ (hk.2.1.trans henv))
    refine ⟨(maximizes_iff g onto f k).2 ⟨j,hj,hm.1⟩,fun l hl => ?_⟩
    rw [hjlead]
    exact first_max_le_of_tie f j hm _ ((leader_spec g onto f l).2.1.trans (hl.trans henv))

end Priority
end
end VerificationKernel.Mechanics.Recovered.ScoreEnvelope

end

section

/-! Shared-drive factor composition, with the complete normalized consumer.
The common source assignment is a premise, not inferred from marginal images.
Ordinary inner-product and matrix identities are reused from Mathlib. -/
namespace VerificationKernel.Mechanics.Recovered.SharedDrive
noncomputable section
open NormalizedRegionLift NormalizedSetDecision

variable {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem affine_add (a b : E) (A B : U →ₗ[ℝ] E) (u : U) :
    (a + A u) + (b + B u) = (a+b) + (A+B) u := by
  simp only [LinearMap.add_apply]
  abel

theorem shared_image (a b : E) (A B : U →ₗ[ℝ] E) :
    {x | ∃ u, ‖u‖ ≤ 1 ∧ x = (a+A u)+(b+B u)} = FactorRegion (a+b) (A+B) := by
  simp only [affine_add, FactorRegion]

theorem combined_landing (a b : E) (A B : U →ₗ[ℝ] E) (u : U) (hu : ‖u‖ ≤ 1) :
    (a+A u)+(b+B u) ∈ FactorRegion (a+b) (A+B) := by
  rw [affine_add]
  exact factor_route _ _ _ hu

/-- One source map may supply both components. Its norm bound is still owed. -/
theorem source_landing {V : Type*} (domain : Set V) (drive : V → U)
    (a b : E) (A B : U →ₗ[ℝ] E)
    (hdrive : ∀ v ∈ domain, ‖drive v‖ ≤ 1) :
    ∀ v ∈ domain, (a+A (drive v))+(b+B (drive v)) ∈ FactorRegion (a+b) (A+B) :=
  fun v hv => combined_landing a b A B (drive v) (hdrive v hv)

theorem finite_affine {I : Type*} (s : Finset I) (a : I → E)
    (A : I → U →ₗ[ℝ] E) (u : U) :
    (∑ i ∈ s, (a i + A i u)) = (∑ i ∈ s, a i) + (∑ i ∈ s, A i) u := by
  simp only [Finset.sum_add_distrib, LinearMap.sum_apply]

theorem regroup (a b c : E) (A B C : U →ₗ[ℝ] E) :
    FactorRegion ((a+b)+c) ((A+B)+C) = FactorRegion (a+(b+c)) (A+(B+C)) := by
  rw [add_assoc a b c, add_assoc A B C]

theorem energy (a b : E) (A B : U →ₗ[ℝ] E) (u : U) :
    ‖(a+b)+(A+B) u‖^2 = ‖a+A u‖^2 + 2 * inner ℝ (a+A u) (b+B u) + ‖b+B u‖^2 := by
  rw [← affine_add]
  exact norm_add_sq_real _ _

theorem shape {M N : Type*} [Fintype N] (A B : Matrix M N ℝ) :
    (A+B) * (A+B).transpose =
      A*A.transpose + A*B.transpose + B*A.transpose + B*B.transpose := by
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  abel

theorem complete_margin (D eps : ℝ) (a b : E) (A B : U →ₗ[ℝ] E)
    (u : U) (w v : E) (c d m t : ℝ) (hD : 0<D) (heps : 0<eps)
    (hg : Graph D eps ((a+b)+(A+B) u) t) :
    read D eps w c ((a+A u)+(b+B u)) - read D eps v d ((a+A u)+(b+B u)) - m =
      (inner ℝ (w-v) (a+b) + inner ℝ (w-v) ((A+B) u) + (c-d-m)*t)/t := by
  rw [affine_add]
  simpa only [comparison, inner_add_right] using
    margin_identity D eps w v ((a+b)+(A+B) u) c d m t hD heps hg

theorem combined_safe {J : Type*} (a b : E) (A B : U →ₗ[ℝ] E)
    (score : E → J → ℝ) (S : Set J)
    (hregion : ∀ x ∈ FactorRegion (a+b) (A+B), AllSafe (score x) S) :
    ∀ u, ‖u‖ ≤ 1 → AllSafe (score ((a+A u)+(b+B u))) S :=
  fun u hu => hregion _ (combined_landing a b A B u hu)

/-- Exact shared-state obstruction; all competitors use the same u and t. -/
theorem combined_failure_iff {J : Type*} [Fintype J] [Nonempty J]
    (D eps : ℝ) (a b : E) (A B : U →ₗ[ℝ] E) (w : J → E) (c : J → ℝ)
    (S : Set J) (hD : 0<D) (heps : 0<eps) :
    (∃ x ∈ FactorRegion (a+b) (A+B), ¬ AllSafe (fun j => read D eps (w j) (c j) x) S) ↔
    ∃ u, ‖u‖ ≤ 1 ∧ ∃ t, Graph D eps ((a+b)+(A+B) u) t ∧
      ∃ j, j ∉ S ∧ ∀ s ∈ S, comparison (w s) (w j) (c s) (c j) 0 t ((a+b)+(A+B) u) ≤ 0 := by
  rw [region_unsafe_iff D eps w c S (FactorRegion (a+b) (A+B)) hD heps]
  constructor
  · rintro ⟨x,⟨u,hu,rfl⟩,t,hg,h⟩
    exact ⟨u,hu,t,hg,h⟩
  · rintro ⟨u,hu,t,hg,h⟩
    exact ⟨(a+b)+(A+B) u,⟨u,hu,rfl⟩,t,hg,h⟩

def IndependentImage (a b : E) (A B : U →ₗ[ℝ] E) : Set E :=
  {x | ∃ u v, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ x = (a+A u)+(b+B v)}

theorem shared_subset_independent (a b : E) (A B : U →ₗ[ℝ] E) :
    FactorRegion (a+b) (A+B) ⊆ IndependentImage a b A B := by
  rintro x ⟨u,hu,rfl⟩
  exact ⟨u,u,hu,hu,(affine_add a b A B u).symm⟩

theorem cancellation (a b : E) (A : U →ₗ[ℝ] E) :
    FactorRegion (a+b) (A + -A) = {a+b} := by
  ext x
  simp only [FactorRegion, add_neg_cancel, LinearMap.zero_apply, add_zero,
    Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u,_,hx⟩
    exact hx
  · intro hx
    exact ⟨0,by simp,hx⟩

/-- Dropping cross terms is neither a universal upper nor a lower bound. -/
theorem cross_term_controls :
    ((1:ℝ)+1)^2 > (1:ℝ)^2+1^2 ∧
    ((1:ℝ)+(-1))^2 < (1:ℝ)^2+(-1)^2 := by norm_num

/-- A false independent assignment changes a complete two-output decision. -/
theorem shared_choice_control :
    (∀ x ∈ FactorRegion (0:ℝ) ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) + -LinearMap.id),
      AllSafe (fun j : Bool => if j then x else 1) {false}) ∧
    (2:ℝ) ∈ IndependentImage 0 0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (-LinearMap.id) ∧
    ¬ AllSafe (fun j : Bool => if j then (2:ℝ) else 1) {false} := by
  constructor
  · intro x hx
    have hz : x=0 := by
      have hh := cancellation (0:ℝ) 0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      simp only [zero_add] at hh
      rw [hh] at hx
      exact hx
    subst x
    intro j hj
    cases j with
    | false => simp
    | true => have hh := hj false; norm_num at hh
  · constructor
    · exact ⟨1,-1,by norm_num,by norm_num,by norm_num⟩
    · intro h
      have hh := h true (by intro k; cases k <;> norm_num)
      simp at hh

end
end VerificationKernel.Mechanics.Recovered.SharedDrive

end

section

/-! Operating regions compose with actual selected updates. Admitted words are
checked at the states actually reached. Parent future equality reuses the owned
WordSimulation theorem; set safety alone supplies neither updates nor stopping. -/
namespace VerificationKernel.Mechanics.Recovered.OperatingRegionContinuation
noncomputable section
open NormalizedSetDecision

variable {Q E J P X Z O V : Type*}

/-- Admission of every event at its actual preceding state. -/
def Admitted (C : Transducer Q E J P) (guard : Q → E → Prop) : Q → List E → Prop
  | _, [] => True
  | q, e::w => guard q e ∧ Admitted C guard (C.step q e) w

theorem admitted_append (C : Transducer Q E J P) (guard : Q → E → Prop)
    (q : Q) (u v : List E) :
    Admitted C guard q (u++v) ↔
      Admitted C guard q u ∧ Admitted C guard (C.run q u) v := by
  induction u generalizing q with
  | nil => simp [Admitted]
  | cons e u ih => simp only [List.cons_append, Admitted, Transducer.run_cons, ih, and_assoc]

/-- Propagate certificates, not a guessed or counterfactual path. -/
theorem guarded_history (C : Transducer Q E J P) (guard certified : Q → E → Prop)
    (Inv : Q → Prop)
    (hlocal : ∀ q e, Inv q → guard q e → Inv (C.step q e) ∧ certified q e)
    (q : Q) (w : List E) (hq : Inv q) (hw : Admitted C guard q w) :
    Inv (C.run q w) ∧ Admitted C certified q w := by
  induction w generalizing q with
  | nil => exact ⟨hq,True.intro⟩
  | cons e w ih =>
    obtain ⟨hs,hc⟩ := hlocal q e hq hw.1
    obtain ⟨hr,ht⟩ := ih (C.step q e) hs hw.2
    exact ⟨hr,hc,ht⟩

/-- A current operating chart and actual selected append establish one step. -/
theorem regional_step (C : Transducer Q E J P) (q : Q) (e : E)
    (score : X → J → ℝ) (region : Set X) (x : X) (allowed : Set J)
    (update : J → Q) (Inv : Q → Prop)
    (hland : x ∈ region) (hsafe : ∀ y ∈ region, AllSafe (score y) allowed)
    (hmax : Maximizes (score x) (C.out q e))
    (hstep : C.step q e = update (C.out q e))
    (hclosed : ∀ j ∈ allowed, Inv (update j)) :
    C.out q e ∈ allowed ∧ Inv (C.step q e) := by
  have hs := hsafe x hland (C.out q e) hmax
  exact ⟨hs,hstep ▸ hclosed (C.out q e) hs⟩

/-- Connect the shared-drive source, complete consumer, and selected successor. -/
theorem shared_region_step {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (C : Transducer Q E J P) (q : Q) (e : E)
    (a b : X) (A B : U →ₗ[ℝ] X) (u : U) (hu : ‖u‖ ≤ 1)
    (score : X → J → ℝ) (allowed : Set J) (update : J → Q) (Inv : Q → Prop)
    (hsafe : ∀ x ∈ NormalizedRegionLift.FactorRegion (a+b) (A+B), AllSafe (score x) allowed)
    (hmax : Maximizes (score ((a+A u)+(b+B u))) (C.out q e))
    (hstep : C.step q e = update (C.out q e))
    (hclosed : ∀ j ∈ allowed, Inv (update j)) :
    C.out q e ∈ allowed ∧ Inv (C.step q e) :=
  regional_step C q e score _ _ allowed update Inv
    (SharedDrive.combined_landing a b A B u hu) hsafe hmax hstep hclosed

/-- Native contacts discharge choice only. Native update closure is independent. -/
theorem native_step (C : Transducer Q E J P) (q : Q) (e : E)
    (realScore nativeScore : J → ℝ) (allowed : Set J) (delta : J → J → ℝ)
    (update : J → Q) (Inv : Q → Prop)
    (hmax : Maximizes nativeScore (C.out q e))
    (hcontact : ∀ s ∈ allowed, ∀ j, j ∉ allowed →
      realScore s-realScore j-delta s j ≤ nativeScore s-nativeScore j)
    (hgap : ∀ j, j ∉ allowed → ∃ s ∈ allowed, delta s j < realScore s-realScore j)
    (hstep : C.step q e = update (C.out q e))
    (hclosed : ∀ j ∈ allowed, Inv (update j)) :
    C.out q e ∈ allowed ∧ Inv (C.step q e) := by
  have hs := native_set_choice realScore nativeScore allowed delta (C.out q e) hmax hcontact hgap
  exact ⟨hs,hstep ▸ hclosed (C.out q e) hs⟩

/-- Choice and update contracts may vary with both state and event. -/
theorem selected_history (C : Transducer Q E J P) (guard : Q → E → Prop)
    (Inv : Q → Prop) (allowed : Q → E → Set J) (update : Q → E → J → Q)
    (hchoice : ∀ q e, Inv q → guard q e → C.out q e ∈ allowed q e)
    (hstep : ∀ q e, Inv q → guard q e → C.step q e = update q e (C.out q e))
    (hclosed : ∀ q e j, Inv q → guard q e → j ∈ allowed q e → Inv (update q e j))
    (q : Q) (w : List E) (hq : Inv q) (hw : Admitted C guard q w) :
    Inv (C.run q w) ∧ Admitted C (fun s e => C.out s e ∈ allowed s e) q w := by
  apply guarded_history C guard _ Inv _ q w hq hw
  intro s e hi hg
  have hc := hchoice s e hi hg
  exact ⟨hstep s e hi hg ▸ hclosed s e (C.out s e) hi hg hc,hc⟩

/-- The next chart is queried at the actual resulting state, not the initial one. -/
theorem next_chart (C : Transducer Q E J P) (guard : Q → E → Prop)
    (Inv : Q → Prop) (allowed : Q → E → Set J)
    (hlocal : ∀ q e, Inv q → guard q e → Inv (C.step q e) ∧ C.out q e ∈ allowed q e)
    (q : Q) (w : List E) (e : E) (hq : Inv q) (hw : Admitted C guard q w)
    (he : guard (C.run q w) e) :
    C.out (C.run q w) e ∈ allowed (C.run q w) e := by
  have hi := (guarded_history C guard _ Inv hlocal q w hq hw).1
  exact (hlocal (C.run q w) e hi he).2

/-- A sufficient parent-promotion contract. It is uniform over the declared E
grammar and invariant, and every allowed internal choice. No reachability or
termination claim is supplied by the type. -/
def promotion (C : Transducer Q E J P) (R : Transducer Z E O V)
    (Inv : Q → Prop) (image : Q → Z) (allowed : Q → E → Set J)
    (update : Q → E → J → Q) (view : J → O) (observe : P → V)
    (hchoice : ∀ q e, Inv q → C.out q e ∈ allowed q e)
    (hstep : ∀ q e, Inv q → C.step q e = update q e (C.out q e))
    (hclosed : ∀ q e j, Inv q → j ∈ allowed q e → Inv (update q e j))
    (himage : ∀ q e j, Inv q → j ∈ allowed q e → image (update q e j) = R.step (image q) e)
    (hout : ∀ q e j, Inv q → j ∈ allowed q e → view j = R.out (image q) e)
    (hobs : ∀ q, Inv q → observe (C.obs q) = R.obs (image q)) :
    WordSimulation C R where
  Inv := Inv
  image := image
  word e := [e]
  protect p := [(view p.1,observe p.2)]
  inv_step := by
    intro q e hq
    rw [hstep q e hq]
    exact hclosed q e (C.out q e) hq (hchoice q e hq)
  image_step := by
    intro q e hq
    simp only [Transducer.run_cons, Transducer.run_nil, hstep q e hq]
    exact himage q e (C.out q e) hq (hchoice q e hq)
  protect_step := by
    intro q e hq
    have hc := hchoice q e hq
    have hi : Inv (C.step q e) := hstep q e hq ▸ hclosed q e (C.out q e) hq hc
    have hm : image (C.step q e) = R.step (image q) e := by
      rw [hstep q e hq]
      exact himage q e (C.out q e) hq hc
    simp only [Transducer.trace_cons, Transducer.trace_nil]
    rw [hout q e (C.out q e) hq hc, hobs _ hi, hm]

/-- Complete parent histories come from the existing simulation theorem. -/
theorem promoted_future (C : Transducer Q E J P) (R : Transducer Z E O V)
    (Inv : Q → Prop) (image : Q → Z) (allowed : Q → E → Set J)
    (update : Q → E → J → Q) (view : J → O) (observe : P → V)
    (hchoice : ∀ q e, Inv q → C.out q e ∈ allowed q e)
    (hstep : ∀ q e, Inv q → C.step q e = update q e (C.out q e))
    (hclosed : ∀ q e j, Inv q → j ∈ allowed q e → Inv (update q e j))
    (himage : ∀ q e j, Inv q → j ∈ allowed q e → image (update q e j) = R.step (image q) e)
    (hout : ∀ q e j, Inv q → j ∈ allowed q e → view j = R.out (image q) e)
    (hobs : ∀ q, Inv q → observe (C.obs q) = R.obs (image q))
    (q : Q) (w : List E) (hq : Inv q) :
    (observe (C.obs q), (C.trace q w).map (fun p => (view p.1,observe p.2))) =
      R.fullTrace (image q) w := by
  have h := (promotion C R Inv image allowed update view observe hchoice hstep hclosed
    himage hout hobs).fullTrace observe hobs q w hq
  simpa [promotion, ← List.map_eq_flatMap] using h

/-- Further parent composition is the ordinary composition of protected traces.
This is an application of two accepted future contracts, with no re-expansion. -/
theorem recursive_promotion {W K H : Type*}
    (C : Transducer Q E J P) (R : Transducer Z E O V) (T : Transducer W E H K)
    (image : Q → Z) (upper : Z → W) (view : J → O)
    (upperView : O → H) (observe : P → V) (upperObserve : V → K)
    (q : Q) (w : List E)
    (hfirst : (observe (C.obs q), (C.trace q w).map (fun p => (view p.1,observe p.2))) =
      R.fullTrace (image q) w)
    (hsecond : (upperObserve (R.obs (image q)),
      (R.trace (image q) w).map (fun p => (upperView p.1,upperObserve p.2))) =
      T.fullTrace (upper (image q)) w) :
    (upperObserve (observe (C.obs q)),
      (C.trace q w).map (fun p => (upperView (view p.1),upperObserve (observe p.2)))) =
      T.fullTrace (upper (image q)) w := by
  have h1 := congrArg Prod.fst hfirst
  have h2 := congrArg Prod.snd hfirst
  change observe (C.obs q) = R.obs (image q) at h1
  change (C.trace q w).map (fun p => (view p.1,observe p.2)) = R.trace (image q) w at h2
  rw [← h1, ← h2] at hsecond
  simpa only [List.map_map, Function.comp_def] using hsecond

end
end VerificationKernel.Mechanics.Recovered.OperatingRegionContinuation

end

section

/-! A declared uncertain-choice family descends exactly when its protected
output/successor signature is constant on parent-state/event fibers. Native
contacts and the owned promotion theorem then protect the complete future. -/
namespace VerificationKernel.Mechanics.Recovered.ParentUncertainty
noncomputable section
open NormalizedSetDecision OperatingRegionContinuation

variable {Q E J Z O P V : Type*}

structure Arrival (Inv : Q → Prop) (allowed : Q → E → Set J) where
  state : Q
  event : E
  choice : J
  invariant : Inv state
  admitted : choice ∈ allowed state event

def key (image : Q → Z) {Inv : Q → Prop} {allowed : Q → E → Set J}
    (a : Arrival Inv allowed) : Z × E := (image a.state,a.event)

def signature (image : Q → Z) (update : Q → E → J → Q) (view : J → O)
    {Inv : Q → Prop} {allowed : Q → E → Set J} (a : Arrival Inv allowed) : O × Z :=
  (view a.choice, image (update a.state a.event a.choice))

def Realizes (Inv : Q → Prop) (allowed : Q → E → Set J)
    (image : Q → Z) (update : Q → E → J → Q) (view : J → O)
    (law : Z → E → O × Z) : Prop :=
  ∀ q e j, Inv q → j ∈ allowed q e → (view j,image (update q e j)) = law (image q) e

def Coherent (Inv : Q → Prop) (allowed : Q → E → Set J)
    (image : Q → Z) (update : Q → E → J → Q) (view : J → O) : Prop :=
  ∀ q r e j k, Inv q → Inv r → image q = image r →
    j ∈ allowed q e → k ∈ allowed r e →
    (view j,image (update q e j)) = (view k,image (update r e k))

/-- Exact for the declared arrival roster and image. Total off-image extension
uses the explicit nonempty target; its values there are not prescribed. -/
theorem parent_law_iff [Nonempty O] [Nonempty Z]
    (Inv : Q → Prop) (allowed : Q → E → Set J)
    (image : Q → Z) (update : Q → E → J → Q) (view : J → O) :
    (∃ law, Realizes Inv allowed image update view law) ↔
      Coherent Inv allowed image update view := by
  have hf := factors_iff_fiber_constant
    (key image : Arrival Inv allowed → Z × E) (signature image update view)
  constructor
  · rintro ⟨law,hlaw⟩
    have hc := hf.mp ⟨fun z => law z.1 z.2,
      fun a => hlaw a.state a.event a.choice a.invariant a.admitted⟩
    intro q r e j k hq hr hqr hj hk
    exact hc ⟨q,e,j,hq,hj⟩ ⟨r,e,k,hr,hk⟩ (Prod.ext hqr rfl)
  · intro hc
    obtain ⟨law,hlaw⟩ := hf.mpr (by
      rintro ⟨q,e,j,hq,hj⟩ ⟨r,f,k,hr,hk⟩ hkey
      change (image q,e) = (image r,f) at hkey
      have hs := congrArg Prod.fst hkey
      have he := congrArg Prod.snd hkey
      dsimp only at hs he
      subst f
      exact hc q r e j k hq hr hs hj hk)
    exact ⟨fun z e => law (z,e),fun q e j hq hj => hlaw ⟨q,e,j,hq,hj⟩⟩

theorem law_unique_on_arrival (Inv : Q → Prop) (allowed : Q → E → Set J)
    (image : Q → Z) (update : Q → E → J → Q) (view : J → O)
    (law₁ law₂ : Z → E → O × Z)
    (h₁ : Realizes Inv allowed image update view law₁)
    (h₂ : Realizes Inv allowed image update view law₂) (a : Arrival Inv allowed) :
    law₁ (image a.state) a.event = law₂ (image a.state) a.event :=
  (h₁ _ _ _ a.invariant a.admitted).symm.trans (h₂ _ _ _ a.invariant a.admitted)

theorem no_parent_of_witness (Inv : Q → Prop) (allowed : Q → E → Set J)
    (image : Q → Z) (update : Q → E → J → Q) (view : J → O)
    (a b : Arrival Inv allowed) (hkey : key image a = key image b)
    (hsig : signature image update view a ≠ signature image update view b) :
    ¬ ∃ law, Realizes Inv allowed image update view law := by
  intro ⟨law,hlaw⟩
  apply no_factor_of_witness (key image) (signature image update view) hkey hsig
  exact ⟨fun z => law z.1 z.2,fun a => hlaw _ _ _ a.invariant a.admitted⟩

def parent (law : Z → E → O × Z) (obs : Z → V) : Transducer Z E O V where
  out q e := (law q e).1
  step q e := (law q e).2
  obs := obs

/-- The one-step descent joins the owned invariant and complete-future law. -/
theorem descended_future (C : Transducer Q E J P)
    (Inv : Q → Prop) (allowed : Q → E → Set J) (image : Q → Z)
    (update : Q → E → J → Q) (view : J → O) (observe : P → V)
    (law : Z → E → O × Z) (obs : Z → V)
    (hchoice : ∀ q e, Inv q → C.out q e ∈ allowed q e)
    (hstep : ∀ q e, Inv q → C.step q e = update q e (C.out q e))
    (hclosed : ∀ q e j, Inv q → j ∈ allowed q e → Inv (update q e j))
    (hlaw : Realizes Inv allowed image update view law)
    (hobs : ∀ q, Inv q → observe (C.obs q) = obs (image q))
    (q : Q) (w : List E) (hq : Inv q) :
    (observe (C.obs q), (C.trace q w).map (fun p => (view p.1,observe p.2))) =
      (parent law obs).fullTrace (image q) w := by
  apply promoted_future C (parent law obs) Inv image allowed update view observe
    hchoice hstep hclosed
  · intro s e j hs hj
    exact congrArg Prod.snd (hlaw s e j hs hj)
  · intro s e j hs hj
    exact congrArg Prod.fst (hlaw s e j hs hj)
  · exact hobs
  · exact hq

/-- No separation between members of the allowed set is required. All outside
competitors, actual native maximization and native update closure remain owed. -/
theorem native_hidden_future (C : Transducer Q E J P)
    (Inv : Q → Prop) (allowed : Q → E → Set J) (image : Q → Z)
    (update : Q → E → J → Q) (view : J → O) (observe : P → V)
    (law : Z → E → O × Z) (obs : Z → V)
    (realScore nativeScore : Q → E → J → ℝ) (delta : Q → E → J → J → ℝ)
    (hmax : ∀ q e, Inv q → Maximizes (nativeScore q e) (C.out q e))
    (hcontact : ∀ q e, Inv q → ∀ s ∈ allowed q e, ∀ j, j ∉ allowed q e →
      realScore q e s-realScore q e j-delta q e s j ≤ nativeScore q e s-nativeScore q e j)
    (hgap : ∀ q e, Inv q → ∀ j, j ∉ allowed q e →
      ∃ s ∈ allowed q e, delta q e s j < realScore q e s-realScore q e j)
    (hstep : ∀ q e, Inv q → C.step q e = update q e (C.out q e))
    (hclosed : ∀ q e j, Inv q → j ∈ allowed q e → Inv (update q e j))
    (hlaw : Realizes Inv allowed image update view law)
    (hobs : ∀ q, Inv q → observe (C.obs q) = obs (image q))
    (q : Q) (w : List E) (hq : Inv q) :
    (observe (C.obs q), (C.trace q w).map (fun p => (view p.1,observe p.2))) =
      (parent law obs).fullTrace (image q) w := by
  apply descended_future C Inv allowed image update view observe law obs _
    hstep hclosed hlaw hobs q w hq
  intro s e hs
  exact native_set_choice (realScore s e) (nativeScore s e) (allowed s e)
    (delta s e) (C.out s e) (hmax s e hs) (hcontact s e hs) (hgap s e hs)

/-- Output constancy alone leaves distinguishable parent successors. -/
theorem output_only_insufficient :
    ¬ ∃ law : Bool → Unit → Unit × Bool,
      Realizes (fun _ : Bool => True) (fun _ _ => Set.univ) id
        (fun (_ : Bool) (_ : Unit) (j : Bool) => j) (fun _ => ()) law := by
  apply no_parent_of_witness (fun _ : Bool => True) (fun _ _ => Set.univ) id
    (fun (_ : Bool) (_ : Unit) (j : Bool) => j) (fun _ => ())
    ⟨false,(),false,True.intro,Set.mem_univ _⟩
    ⟨false,(),true,True.intro,Set.mem_univ _⟩ rfl
  decide

/-- Singleton choice sets hide the missing cross-state compatibility test. -/
theorem statewise_constancy_insufficient :
    (∀ q : Bool, ∀ j ∈ ({q} : Set Bool), ∀ k ∈ ({q} : Set Bool),
      (j,()) = (k,())) ∧
    ¬ ∃ law : Unit → Unit → Bool × Unit,
      Realizes (fun _ : Bool => True) (fun q (_ : Unit) => {q}) (fun _ => ())
        (fun q (_ : Unit) (_ : Bool) => q) id law := by
  constructor
  · intro q j hj k hk
    have hj' : j=q := hj
    have hk' : k=q := hk
    rw [hj',hk']
  · apply no_parent_of_witness (fun _ : Bool => True) (fun q (_ : Unit) => {q})
      (fun _ => ()) (fun q (_ : Unit) (_ : Bool) => q) id
      ⟨false,(),false,True.intro,by simp⟩ ⟨true,(),true,True.intro,by simp⟩ rfl
    decide

end
end VerificationKernel.Mechanics.Recovered.ParentUncertainty

end

section

/-! Derive parent consequence regions from complete scores, then use the owned
parent descent and finite-history proofs. A consequence includes the successor.
Score envelopes need not themselves factor through the parent state. -/
namespace VerificationKernel.Mechanics.Recovered.ParentScoreRDT
noncomputable section
open NormalizedSetDecision NormalizedRegionLift ScoreEnvelope ParentUncertainty

section Normalization
variable {J K A : Type*} [Fintype J]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

theorem normalized_envelope (g : J → K) (onto : Function.Surjective g)
    (a : J → A) (c : J → ℝ) (D eps : ℝ) (x : A) (t : ℝ)
    (hD : 0 < D) (heps : 0 < eps) (hg : Graph D eps x t) (k : K) :
    envelope g onto (fun j => NormalizedRegionLift.read D eps (a j) (c j) x) k * t =
      envelope g onto (fun j => inner ℝ (a j) x + c j * t) k := by
  have he := envelope_affine g onto
    (fun j => NormalizedRegionLift.read D eps (a j) (c j) x) k t 0 (le_of_lt hg.1)
  simp only [add_zero] at he
  rw [← he]
  congr 1
  funext j
  exact read_scaled D eps (a j) x (c j) t hD heps hg

theorem normalized_envelope_first [LinearOrder J] (g : J → K)
    (onto : Function.Surjective g) (a : J → A) (c : J → ℝ)
    (D eps : ℝ) (x : A) (t : ℝ)
    (hD : 0 < D) (heps : 0 < eps) (hg : Graph D eps x t) (k : K) :
    EnvelopeFirst g onto (fun j => NormalizedRegionLift.read D eps (a j) (c j) x) k ↔
      EnvelopeFirst g onto (fun j => inner ℝ (a j) x + c j * t) k := by
  rw [envelope_first_iff,envelope_first_iff]
  apply exists_congr
  intro j
  exact and_congr_right (fun _ => first_max_normalized_iff D eps a c x t j hD heps hg)

end Normalization

section Consequences
variable {Q E J Z O P V : Type*} [Fintype J] [Nonempty J]

def consequence (image : Q → Z) (update : Q → E → J → Q) (view : J → O)
    (q : Q) (e : E) (j : J) : O × Z := (view j,image (update q e j))

def consequenceScores (score : Q → E → J → ℝ) (image : Q → Z)
    (update : Q → E → J → Q) (view : J → O) (q : Q) (e : E) :
    Set.range (consequence image update view q e) → ℝ :=
  envelope (attained (consequence image update view q e))
    (attained_surjective (consequence image update view q e)) (score q e)

def EnvelopeCoherent (Inv : Q → Prop) (score : Q → E → J → ℝ)
    (image : Q → Z) (update : Q → E → J → Q) (view : J → O) : Prop :=
  ∀ q r e (k : Set.range (consequence image update view q e))
    (l : Set.range (consequence image update view r e)),
    Inv q → Inv r → image q = image r →
    Maximizes (consequenceScores score image update view q e) k →
    Maximizes (consequenceScores score image update view r e) l → k.val = l.val

omit [Nonempty J] in
/-- Exact decision-law descent is tested on winning consequence envelopes;
the full numerical profiles are not required to descend. -/
theorem envelope_parent_iff [Nonempty O] [Nonempty Z]
    (Inv : Q → Prop) (score : Q → E → J → ℝ) (image : Q → Z)
    (update : Q → E → J → Q) (view : J → O) :
    (∃ law, Realizes Inv (fun q e => {j | Maximizes (score q e) j}) image update view law) ↔
      EnvelopeCoherent Inv score image update view := by
  rw [parent_law_iff]
  constructor
  · intro hc q r e k l hq hr hqr hk hl
    obtain ⟨j,hj,hjm⟩ := (maximizes_iff _ _ _ k).1 hk
    obtain ⟨i,hi,him⟩ := (maximizes_iff _ _ _ l).1 hl
    have hjv := congrArg Subtype.val hj
    have hiv := congrArg Subtype.val hi
    exact hjv.symm.trans ((hc q r e j i hq hr hqr hjm him).trans hiv)
  · intro hc q r e j i hq hr hqr hj hi
    exact hc q r e (attained (consequence image update view q e) j)
      (attained (consequence image update view r e) i) hq hr hqr
      ((maximizes_iff _ _ _ _).2 ⟨j,rfl,hj⟩)
      ((maximizes_iff _ _ _ _).2 ⟨i,rfl,hi⟩)

theorem envelope_parent_contract
    (Inv : Q → Prop) (score : Q → E → J → ℝ) (image : Q → Z)
    (update : Q → E → J → Q) (view : J → O) (law : Z → E → O × Z)
    (target : ∀ q e, Set.range (consequence image update view q e))
    (hdescend : ∀ q e, Inv q → (target q e).val = law (image q) e)
    (hgap : ∀ q e, Inv q → ∀ k, k ≠ target q e →
      consequenceScores score image update view q e k <
        consequenceScores score image update view q e (target q e)) :
    Realizes Inv (fun q e => {j | Maximizes (score q e) j}) image update view law := by
  intro q e j hq hj
  exact (selected_consequence (consequence image update view q e) (score q e)
    (target q e) j hj (hgap q e hq)).trans (hdescend q e hq)

/-- The established trace theorem does the induction. Envelopes discharge only
the protected choice/successor law, not update or observation premises. -/
theorem envelope_future (C : Transducer Q E J P)
    (Inv : Q → Prop) (score : Q → E → J → ℝ) (image : Q → Z)
    (update : Q → E → J → Q) (view : J → O) (observe : P → V)
    (law : Z → E → O × Z) (obs : Z → V)
    (target : ∀ q e, Set.range (consequence image update view q e))
    (hdescend : ∀ q e, Inv q → (target q e).val = law (image q) e)
    (hgap : ∀ q e, Inv q → ∀ k, k ≠ target q e →
      consequenceScores score image update view q e k <
        consequenceScores score image update view q e (target q e))
    (hchoice : ∀ q e, Inv q → Maximizes (score q e) (C.out q e))
    (hstep : ∀ q e, Inv q → C.step q e = update q e (C.out q e))
    (hclosed : ∀ q e j, Inv q → Maximizes (score q e) j → Inv (update q e j))
    (hobs : ∀ q, Inv q → observe (C.obs q) = obs (image q))
    (q : Q) (w : List E) (hq : Inv q) :
    (observe (C.obs q), (C.trace q w).map (fun p => (view p.1,observe p.2))) =
      (parent law obs).fullTrace (image q) w := by
  exact descended_future C Inv (fun s e => {j | Maximizes (score s e) j})
    image update view observe law obs hchoice hstep hclosed
    (envelope_parent_contract Inv score image update view law target hdescend hgap)
    hobs q w hq

end Consequences
end
end VerificationKernel.Mechanics.Recovered.ParentScoreRDT

end
