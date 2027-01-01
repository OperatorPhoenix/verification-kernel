import VerificationKernel.Kernel.Decisions.NativeMargins

/-!
# Source frontiers, mask/overlay algebra, and exact equation substitution

Factor scopes, frontier bags, mask/overlay gluing (`SourceFrontier`), unit-coefficient integer
variable elimination, and feasible-origin anchored interval decomposition
(`SourceEquationSubstitution`).
-/

section

namespace VerificationKernel.Mechanics.Recovered.SourceFrontier
noncomputable section
variable {V : Type*} {A : V → Type*}

def Agree (S : Set V) (x y : ∀ v, A v) : Prop := ∀ v ∈ S, x v = y v

structure Factor (A : V → Type*) where
  scope : Set V
  valid : (∀ v, A v) → Prop
  read : (∀ v, A v) → ℝ
  valid_local : ∀ x y, Agree scope x y → (valid x ↔ valid y)
  read_local : ∀ x y, Agree scope x y → read x = read y

def vars : List (Factor A) → Set V
  | [] => ∅
  | h :: t => h.scope ∪ vars t

def valid : List (Factor A) → (∀ v, A v) → Prop
  | [], _ => True
  | h :: t, x => h.valid x ∧ valid t x

def total : List (Factor A) → (∀ v, A v) → ℝ
  | [], _ => 0
  | h :: t, x => h.read x + total t x

def frontier (P : Set V) (F : List (Factor A)) : Set V := P ∩ vars F

def bag (P : Set V) (h : Factor A) (t : List (Factor A)) : Set V :=
  frontier P (h :: t) ∪ h.scope

def mask (d : ∀ v, A v) (S : Set V) (x : ∀ v, A v) : ∀ v, A v := by
  classical
  exact fun v => if v ∈ S then x v else d v

def overlay (S : Set V) (x y : ∀ v, A v) : ∀ v, A v := by
  classical
  exact fun v => if v ∈ S then x v else y v

theorem bag_inter_tail (P : Set V) (h : Factor A) (t : List (Factor A)) :
    bag P h t ∩ vars t = frontier (P ∪ h.scope) t := by
  ext v; simp only [bag, frontier, vars, Set.mem_inter_iff, Set.mem_union]; tauto

theorem bag_union_tail (P : Set V) (h : Factor A) (t : List (Factor A)) :
    bag P h t ∪ vars t = vars (h :: t) := by
  ext v; simp only [bag, frontier, vars, Set.mem_inter_iff, Set.mem_union]; tauto

theorem scope_subset_bag (P : Set V) (h : Factor A) (t : List (Factor A)) :
    h.scope ⊆ bag P h t := Set.subset_union_right

theorem frontier_subset_bag (P : Set V) (h : Factor A) (t : List (Factor A)) :
    frontier P (h :: t) ⊆ bag P h t := Set.subset_union_left

theorem next_frontier_subset_bag (P : Set V) (h : Factor A) (t : List (Factor A)) :
    frontier (P ∪ h.scope) t ⊆ bag P h t := by
  rw [← bag_inter_tail]; exact Set.inter_subset_left

theorem bag_subset_vars (P : Set V) (h : Factor A) (t : List (Factor A)) :
    bag P h t ⊆ vars (h :: t) := by
  rw [← bag_union_tail P h t]; exact Set.subset_union_left

theorem agree_mono {S T : Set V} {x y : ∀ v, A v} (hst : S ⊆ T)
    (h : Agree T x y) : Agree S x y := fun v hv => h v (hst hv)

theorem mask_agrees (d x : ∀ v, A v) (S : Set V) : Agree S (mask d S x) x :=
  fun _ hv => by simp [mask, hv]

theorem mask_eq_of_agree (d : ∀ v, A v) (S : Set V) (x y : ∀ v, A v)
    (h : Agree S x y) : mask d S x = mask d S y := funext fun v => by
  by_cases hv : v ∈ S <;> simp [mask, hv]
  exact h v hv

theorem mask_mask (d x : ∀ v, A v) {S T : Set V} (hst : S ⊆ T) :
    mask d S (mask d T x) = mask d S x := funext fun v => by
  by_cases hv : v ∈ S
  · simp [mask, hv, hst hv]
  · simp [mask, hv]

theorem mask_empty (d x : ∀ v, A v) : mask d ∅ x = d := funext fun _ => by simp [mask]

theorem mask_univ (d x : ∀ v, A v) : mask d Set.univ x = x := funext fun _ => by simp [mask]

theorem overlay_agrees (S : Set V) (x y : ∀ v, A v) : Agree S (overlay S x y) x :=
  fun _ hv => by simp [overlay, hv]

theorem overlay_tail_agrees (d : ∀ v, A v) (S T : Set V) (x y : ∀ v, A v)
    (h : mask d (S ∩ T) x = mask d (S ∩ T) y) : Agree T (overlay S x y) y := fun v hv => by
  by_cases hs : v ∈ S
  · simpa [mask, overlay, hs, hv] using congrFun h v
  · simp [overlay, hs]

theorem overlay_masks (d x : ∀ v, A v) (S T : Set V) :
    overlay S (mask d S x) (mask d T x) = mask d (S ∪ T) x := funext fun v => by
  by_cases hs : v ∈ S <;> by_cases ht : v ∈ T <;> simp [overlay, mask, hs, ht]

theorem valid_congr (F : List (Factor A)) (x y : ∀ v, A v)
    (h : Agree (vars F) x y) : valid F x ↔ valid F y := by
  induction F with
  | nil => rfl
  | cons f fs ih =>
    exact and_congr (f.valid_local x y (agree_mono Set.subset_union_left h))
      (ih (agree_mono Set.subset_union_right h))

theorem total_congr (F : List (Factor A)) (x y : ∀ v, A v)
    (h : Agree (vars F) x y) : total F x = total F y := by
  induction F with
  | nil => rfl
  | cons f fs ih =>
    exact congrArg₂ (· + ·) (f.read_local x y (agree_mono Set.subset_union_left h))
      (ih (agree_mono Set.subset_union_right h))

def encode (d : ∀ v, A v) : Set V → List (Factor A) → (∀ v, A v) → List (∀ v, A v)
  | _, [], _ => []
  | P, h :: t, x => mask d (bag P h t) x :: encode d (P ∪ h.scope) t x

def decode (d : ∀ v, A v) : Set V → List (Factor A) → List (∀ v, A v) → (∀ v, A v)
  | _, [], _ => d
  | _, _ :: _, [] => d
  | P, h :: t, r :: rs => overlay (bag P h t) r (decode d (P ∪ h.scope) t rs)

theorem encode_congr (d : ∀ v, A v) (P : Set V) (F : List (Factor A))
    (x y : ∀ v, A v) (h : Agree (vars F) x y) : encode d P F x = encode d P F y := by
  induction F generalizing P with
  | nil => rfl
  | cons f fs ih =>
    exact congrArg₂ List.cons
      (mask_eq_of_agree d _ x y (agree_mono (bag_subset_vars P f fs) h))
      (ih _ (agree_mono Set.subset_union_right h))

theorem decode_encode (d : ∀ v, A v) (P : Set V) (F : List (Factor A)) (x : ∀ v, A v) :
    decode d P F (encode d P F x) = mask d (vars F) x := by
  induction F generalizing P with
  | nil => exact (mask_empty d x).symm
  | cons f fs ih =>
    change overlay (bag P f fs) (mask d (bag P f fs) x)
      (decode d (P ∪ f.scope) fs (encode d (P ∪ f.scope) fs x)) = _
    rw [ih, overlay_masks, bag_union_tail]

end
end VerificationKernel.Mechanics.Recovered.SourceFrontier

end

namespace VerificationKernel.Mechanics.Recovered.SourceEquationSubstitution

theorem unit_value (s x f : ℤ) (hs : s = 1 ∨ s = -1) :
    s * x + f = 0 ↔ x = -s * f := by
  rcases hs with rfl | rfl <;> constructor <;> intro h <;> linarith

theorem unit_eliminate {X : Type*} (s l u : ℤ) (f : X → ℤ)
    (G : X → ℤ → Prop) (hs : s = 1 ∨ s = -1) (z : X) :
    (∃ x, l ≤ x ∧ x ≤ u ∧ s * x + f z = 0 ∧ G z x) ↔
      l ≤ -s * f z ∧ -s * f z ≤ u ∧ G z (-s * f z) :=
  ⟨fun ⟨x, hl, hu, he, hg⟩ => by
      have hx := (unit_value s x (f z) hs).mp he
      exact hx ▸ ⟨hl, hu, hg⟩,
    fun ⟨hl, hu, hg⟩ => ⟨-s * f z, hl, hu, (unit_value s _ _ hs).mpr rfl, hg⟩⟩

theorem anchored_interval (l a u x : ℝ) (hl : l ≤ a) (hu : a ≤ u) :
    (l ≤ x ∧ x ≤ u) ↔
      ∃ p m : ℝ, 0 ≤ p ∧ p ≤ u - a ∧ 0 ≤ m ∧ m ≤ a - l ∧ x = a + p - m := by
  refine ⟨fun ⟨hxl, hxu⟩ => ?_, fun ⟨p, m, hp, hpu, hm, hmu, hx⟩ => ⟨by linarith, by linarith⟩⟩
  by_cases hax : a ≤ x
  · exact ⟨x - a, 0, by linarith, by linarith, le_rfl, by linarith, by linarith⟩
  · exact ⟨0, a - x, le_rfl, by linarith, by linarith, by linarith, by linarith⟩

/-- Shared reconstructed anchored assignment across all coordinates of `P`. -/
theorem anchored_predicate {I : Type*} (l a u : I → ℝ)
    (P : (I → ℝ) → Prop) (hl : ∀ i, l i ≤ a i) (hu : ∀ i, a i ≤ u i) :
    (∃ x, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ P x) ↔
      ∃ p m : I → ℝ,
        (∀ i, 0 ≤ p i ∧ p i ≤ u i - a i ∧ 0 ≤ m i ∧ m i ≤ a i - l i) ∧
        P (fun i => a i + p i - m i) := by
  classical
  constructor
  · rintro ⟨x, hx, hp⟩
    choose p m h using fun i => (anchored_interval _ _ _ _ (hl i) (hu i)).mp (hx i)
    refine ⟨p, m, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1, (h i).2.2.2.1⟩, ?_⟩
    have he : x = fun i => a i + p i - m i := funext fun i => (h i).2.2.2.2
    exact he ▸ hp
  · rintro ⟨p, m, h, hp⟩
    exact ⟨fun i => a i + p i - m i, fun i =>
      (anchored_interval _ _ _ _ (hl i) (hu i)).mpr
        ⟨p i, m i, (h i).1, (h i).2.1, (h i).2.2.1, (h i).2.2.2, rfl⟩, hp⟩

theorem anchored_linear_read {I : Type*} (s : Finset I) (c a p m : I → ℝ) :
    (∑ i ∈ s, c i * (a i + p i - m i)) =
      (∑ i ∈ s, c i * a i) + (∑ i ∈ s, c i * p i) - (∑ i ∈ s, c i * m i) := by
  simp_rw [mul_sub, mul_add]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]

end VerificationKernel.Mechanics.Recovered.SourceEquationSubstitution
