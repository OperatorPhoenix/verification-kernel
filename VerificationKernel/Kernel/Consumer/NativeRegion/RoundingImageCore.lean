import VerificationKernel.Kernel.Consumer.DirectResidual
import VerificationKernel.Kernel.Consumer.FiniteTransport
import VerificationKernel.Kernel.Consumer.OriginalSupport
import VerificationKernel.Kernel.Consumer.QuadraticResponse
import VerificationKernel.Kernel.Numerics.PolynomialKnot
import VerificationKernel.Kernel.Decisions.NormalizedObservation
import VerificationKernel.Kernel.Algebra.FiniteChanges

/-! Realized controller atlas and core rounding-image interval primitives. -/

section

/-! Close a source image by witnessing each remaining complete word. A word
may describe several successive stages of the same original. -/
namespace VerificationKernel.Mechanics.Recovered.RealizedControllerAtlas

theorem exact_image {X W I : Type*} (domain : Set X) (trace : X → W)
    (cell : I → Set W) (outer : Set W)
    (cover : ∀ x∈domain, ∃ i, trace x∈cell i)
    (allows : ∀ i w, w∈cell i → w∈outer)
    (witness : ∀ w∈outer, ∃ x∈domain, trace x=w) :
    trace '' domain = outer := by
  apply Set.Subset.antisymm
  · rintro w ⟨x,hx,rfl⟩
    exact SourceConstraintTransport.source_cover domain trace cell (· ∈ outer) cover allows x hx
  · intro w hw
    exact witness w hw

/-- A projected organization can already be exact when fine guards remain
unlocated. Every projected witness still comes from a single original. -/
theorem exact_projection {X W P : Type*} (domain : Set X) (trace : X → W)
    (project : W → P) (upper : Set W) (hbound : trace '' domain ⊆ upper)
    (witness : ∀ p ∈ project '' upper, ∃ x∈domain, project (trace x)=p) :
    (project ∘ trace) '' domain = project '' upper := by
  apply Set.Subset.antisymm
  · rintro p ⟨x,hx,rfl⟩
    exact ⟨trace x, hbound ⟨x,hx,rfl⟩, rfl⟩
  · intro p hp
    exact witness p hp

end VerificationKernel.Mechanics.Recovered.RealizedControllerAtlas

end

section

/-! Deterministic rounding may have nonzero discrepancy and zero image width.
Finite RNE semantics and source operation order are caller premises. -/
namespace VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

theorem image_interval (R : ℝ → ℝ) (hR : Monotone R)
    {l x h : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    R l ≤ R x ∧ R x ≤ R h := ⟨hR hl, hR hh⟩

theorem image_nested (R : ℝ → ℝ) (hR : Monotone R)
    {l l' h' h : ℝ} (hl : l ≤ l') (hh : h' ≤ h) :
    Set.Icc (R l') (R h') ⊆ Set.Icc (R l) (R h) := by
  intro x hx
  exact ⟨le_trans (hR hl) hx.1, le_trans hx.2 (hR hh)⟩

theorem one_cell_collapse (R : ℝ → ℝ) (hR : Monotone R)
    {l x h y : ℝ} (hl : l ≤ x) (hh : x ≤ h)
    (left : R l = y) (right : R h = y) : R x = y := by
  have hs := image_interval R hR hl hh
  rw [left, right] at hs
  exact le_antisymm hs.2 hs.1

theorem singleton_image (R : ℝ → ℝ) (x : ℝ) :
    Set.image R ({x} : Set ℝ) = {R x} := by simp

def roundedSum (R : ℝ → ℝ) : ℝ → List ℝ → ℝ
  | a, [] => a
  | a, x :: xs => roundedSum R (R (a+x)) xs

theorem rounded_sum_mono (R : ℝ → ℝ) (hR : Monotone R)
    {xs ys : List ℝ} (hxy : List.Forall₂ (· ≤ ·) xs ys)
    {a b : ℝ} (hab : a ≤ b) : roundedSum R a xs ≤ roundedSum R b ys := by
  induction hxy generalizing a b with
  | nil => exact hab
  | cons hxy _ ih =>
      exact ih (hR (add_le_add hab hxy))

theorem ordered_sum_enclosure (R : ℝ → ℝ) (hR : Monotone R)
    {ls xs hs : List ℝ} (lo : List.Forall₂ (· ≤ ·) ls xs)
    (hi : List.Forall₂ (· ≤ ·) xs hs) :
    roundedSum R 0 ls ≤ roundedSum R 0 xs ∧
      roundedSum R 0 xs ≤ roundedSum R 0 hs :=
  ⟨rounded_sum_mono R hR lo le_rfl, rounded_sum_mono R hR hi le_rfl⟩

/-- Contacts are read at the actual preceding partial sum, not independently
prepared reference accumulators. Their enclosure may still relax dependence. -/
def sumContacts (R : ℝ → ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, x :: xs => (R (a+x)-(a+x)) + sumContacts R (R (a+x)) xs

theorem ordered_contact_identity (R : ℝ → ℝ) (a : ℝ) (xs : List ℝ) :
    roundedSum R a xs = a + xs.sum + sumContacts R a xs := by
  induction xs generalizing a with
  | nil => simp [roundedSum, sumContacts]
  | cons x xs ih =>
      simp only [roundedSum, sumContacts, List.sum_cons]
      rw [ih]
      ring

/-- Each x may be the exact product of a learned coefficient and its actual
native operand. Product stores and ordered additions are both retained. -/
theorem stored_products_identity (R : ℝ → ℝ) (a : ℝ) (xs : List ℝ) :
    roundedSum R a (xs.map R) = a + xs.sum +
      ((xs.map (fun x => R x-x)).sum + sumContacts R a (xs.map R)) := by
  have split : (xs.map R).sum = xs.sum + (xs.map (fun x => R x-x)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
  rw [ordered_contact_identity, split]
  ring

/-- Exact cells retain the actual product and the actual ordered prefix in
one record. The cell's first argument is the returned word. -/
inductive ProductCellTrace (cell : ℝ → ℝ → Prop) :
    List ℝ → ℝ → List (ℝ × ℝ) → ℝ → Prop
  | nil (a) : ProductCellTrace cell [] a [] a
  | cons {x xs a p y rs z} (product : cell p x) (addition : cell y (a+p))
      (tail : ProductCellTrace cell xs y rs z) :
      ProductCellTrace cell (x::xs) a ((p,y)::rs) z

def productRecords (R : ℝ → ℝ) : List ℝ → ℝ → List (ℝ × ℝ)
  | [], _ => []
  | x::xs, a => (R x,R (a+R x)) :: productRecords R xs (R (a+R x))

/-- The numerical cell interface excludes nonfinite precursors. It does not
silently totalize a native refusal or assert a host elementary-function law. -/
def productAdmitted (R : ℝ → ℝ) (D : Set ℝ) : List ℝ → ℝ → Prop
  | [], _ => True
  | x::xs, a => x∈D ∧ a+R x∈D ∧ productAdmitted R D xs (R (a+R x))

/-- Two-way correspondence, including every intermediate record. -/
theorem product_cell_trace_iff (R : ℝ → ℝ) (D : Set ℝ) (cell : ℝ → ℝ → Prop)
    (cells : ∀ p x, cell p x ↔ x∈D ∧ R x=p)
    (xs : List ℝ) (a : ℝ) (rs : List (ℝ × ℝ)) (z : ℝ) :
    ProductCellTrace cell xs a rs z ↔ productAdmitted R D xs a ∧
      rs=productRecords R xs a ∧ z=roundedSum R a (xs.map R) := by
  constructor
  · intro h
    induction h with
    | nil a => exact ⟨trivial,rfl,rfl⟩
    | @cons x xs a p y rs z hp hy ht ih =>
      obtain ⟨hx,rfl⟩ := (cells p x).mp hp
      obtain ⟨ha,rfl⟩ := (cells y (a+R x)).mp hy
      exact ⟨⟨hx,ha,ih.1⟩,congrArg (List.cons _) ih.2.1,ih.2.2⟩
  · intro h
    induction xs generalizing a rs z with
    | nil =>
      obtain ⟨_,rfl,rfl⟩ := h
      exact .nil _
    | cons x xs ih =>
      obtain ⟨⟨hx,ha,ht⟩,rfl,rfl⟩ := h
      exact .cons ((cells _ _).mpr ⟨hx,rfl⟩) ((cells _ _).mpr ⟨ha,rfl⟩)
        (ih _ _ _ ⟨ht,rfl,rfl⟩)

/-- Consume the exact record relation at the complete signed-read boundary.
This is the owned contact telescope, with source-cell correspondence supplied. -/
theorem product_cell_contact_identity (R : ℝ → ℝ) (D : Set ℝ) (cell : ℝ → ℝ → Prop)
    (cells : ∀ p x, cell p x ↔ x∈D ∧ R x=p)
    {xs : List ℝ} {a z : ℝ} {rs : List (ℝ × ℝ)}
    (trace : ProductCellTrace cell xs a rs z) :
    z = a + xs.sum +
      ((xs.map (fun x => R x-x)).sum + sumContacts R a (xs.map R)) := by
  rw [((product_cell_trace_iff R D cell cells xs a rs z).mp trace).2.2]
  exact stored_products_identity R a xs

/-- Joining adjacent native-word regions needs no continuity or monotonicity
of the source's decision. IEEE ordinal decoding is a separate source premise. -/
theorem adjacent_native_cover (P : ℕ → Prop) (lo mid hi : ℕ)
    (left : ∀ k, lo ≤ k → k ≤ mid → P k)
    (right : ∀ k, mid+1 ≤ k → k ≤ hi → P k) :
    ∀ k, lo ≤ k → k ≤ hi → P k := by
  intro k low high
  by_cases h : k ≤ mid
  · exact left k low h
  · exact right k (by omega) high

theorem prefix_preserves_determinacy {X Y : Type*} (f : X → Y)
    {x y : X} (same : x = y) : f x = f y := congrArg f same

/-- A constant complete cut transports every original observation region, while all other inlets remain parameters of the same complete suffix. -/
theorem constant_cut_region {X C R O : Type*}
    (prepare : X → C) (suffix : C → R → O) (run : X → R → O)
    (admit : Set X) (guard : X → Prop) (c : C) (observation : O → Prop)
    (hcut : ∀ x ∈ admit, guard x ↔ prepare x = c)
    (hsource : ∀ x ∈ admit, ∀ r, run x r = suffix (prepare x) r) :
    {xr : X × R | xr.1 ∈ admit ∧ guard xr.1 ∧ observation (run xr.1 xr.2)} =
    {xr : X × R | xr.1 ∈ admit ∧ guard xr.1 ∧ observation (suffix c xr.2)} := by
  ext xr
  constructor <;> rintro ⟨ha, hg, ho⟩
  · have hs := (hsource xr.1 ha xr.2).trans
      (prefix_preserves_determinacy (fun z => suffix z xr.2) ((hcut xr.1 ha).mp hg))
    exact ⟨ha, hg, hs ▸ ho⟩
  · have hs := (hsource xr.1 ha xr.2).trans
      (prefix_preserves_determinacy (fun z => suffix z xr.2) ((hcut xr.1 ha).mp hg))
    exact ⟨ha, hg, hs.symm ▸ ho⟩

/-- A common source constructor retains its coefficient defect, offset defect
and native contact. None is declared zero by a successful numerical solve. -/
theorem pattern_error {J : Type*} [Fintype J]
    (residual signs : J → ℝ) (offset contact cap actual target : ℝ)
    (hs : ∀ j, |signs j| ≤ 1) (hc : |contact| ≤ cap)
    (identity : actual-target = (∑ j, residual j*signs j)+offset+contact) :
    |actual-target| ≤ (∑ j, |residual j|)+|offset|+cap := by
  rw [identity]
  have h := OrderedPrefixContact.complete_read residual signs (fun _ => 1) hs
  simp only [mul_one] at h
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h le_rfl)) hc)

/-- Positive amplitude changes the whole source constructor, not independent
internal ports. Error must be smaller than that same amplitude. -/
theorem scaled_realized_patterns {I X : Type*}
    (make : (I → Bool) → X) (admit : X → Prop) (read : X → I → ℝ)
    (scale : ℝ) (error : I → ℝ) (small : ∀ i, error i < scale)
    (finite : ∀ mask, admit (make mask))
    (bound : ∀ mask i, |read (make mask) i - (if mask i then scale else -scale)| ≤ error i) :
    ∀ mask, admit (make mask) ∧ ∀ i, (0 < read (make mask) i ↔ mask i = true) := by
  intro mask
  refine ⟨finite mask, ?_⟩
  intro i
  have h := abs_le.mp (bound mask i)
  have e := small i
  cases hm : mask i <;> simp only [hm, Bool.false_eq_true, if_false, if_true] at h ⊢
  · constructor
    · intro positive
      linarith
    · intro impossible
      cases impossible
  · constructor
    · intro _
      trivial
    · intro _
      linarith

/-- The original unit-scale result is a specialization, with identical premises. -/
theorem realized_patterns {I X : Type*}
    (make : (I → Bool) → X) (admit : X → Prop) (read : X → I → ℝ)
    (error : I → ℝ) (small : ∀ i, error i < 1)
    (finite : ∀ mask, admit (make mask))
    (bound : ∀ mask i, |read (make mask) i - (if mask i then 1 else -1)| ≤ error i) :
    ∀ mask, admit (make mask) ∧ ∀ i, (0 < read (make mask) i ↔ mask i = true) :=
  scaled_realized_patterns make admit read 1 error small finite bound

/-- The shared source pattern retains its full numerical correction.
The sign theorem alone does not turn the numerical field into Boolean state. -/
theorem scaled_pattern_response (m : Bool) (scale δ : ℝ) (small : |δ| < scale) :
    max ((if m then scale else -scale)+δ) 0 =
      (if m then scale else 0) + (if m then δ else 0) := by
  have h := abs_lt.mp small
  cases m <;> simp only [Bool.false_eq_true, if_false, if_true]
  · rw [max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith)]

theorem pattern_response (m : Bool) (δ : ℝ) (small : |δ| < 1) :
    max ((if m then (1 : ℝ) else -1)+δ) 0 =
      (if m then (1 : ℝ) else 0) + (if m then δ else 0) :=
  scaled_pattern_response m 1 δ small

/-- Substitute the SAME constructor's defect and native contacts before a complete signed read. -/
theorem pattern_coupled_read {I : Type*} (s : Finset I)
    (a : ℝ) (row m₀ m₁ δ₀ δ₁ z₀ z₁ coupled construction native : I → ℝ)
    (left : ∀ i ∈ s, z₀ i = m₀ i * (a + δ₀ i))
    (right : ∀ i ∈ s, z₁ i = m₁ i * (a + δ₁ i))
    (shared : ∀ i ∈ s, δ₁ i-δ₀ i = coupled i+construction i+native i) :
    ∑ i ∈ s, row i * (z₁ i-z₀ i) =
      ∑ i ∈ s, row i * (a*(m₁ i-m₀ i) + (m₁ i-m₀ i)*δ₀ i +
        m₁ i*coupled i + m₁ i*construction i + m₁ i*native i) := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := CompleteQuadraticCondition.product_difference
    (a+δ₁ i) (a+δ₀ i) (m₁ i) (m₀ i) (z₁ i) (z₀ i) 0 0
    (by simpa using right i hi) (by simpa using left i hi)
  have d := shared i hi
  rw [show a+δ₁ i-(a+δ₀ i) = δ₁ i-δ₀ i by ring, d] at h
  congr 1
  nlinarith only [h]

/-- Every realized mask enters the SAME complete-consumer box. -/
theorem scaled_pattern_decision {I X : Type*}
    (make : (I → Bool) → X) (read : X → I → ℝ) (decision : X → Prop)
    (scale : ℝ) (positive : 0 ≤ scale) (error : I → ℝ)
    (nonneg : ∀ i, 0 ≤ error i)
    (bound : ∀ mask i, |read (make mask) i - (if mask i then scale else -scale)| ≤ error i)
    (consumer : ∀ x, (∀ i, max (read x i) 0 ≤ scale+error i) → decision x) :
    ∀ mask, decision (make mask) := by
  intro mask
  apply consumer
  intro i
  apply max_le
  · have h := (abs_le.mp (bound mask i)).2
    cases hm : mask i <;> simp only [hm, if_true, Bool.false_eq_true, if_false] at h <;> linarith
  · exact add_nonneg positive (nonneg i)

/-- A complete native common mass keeps its anchor, every possible negative elementary-function allowance and the actual reduction allowance. -/
theorem bounded_native_mass {I : Type*} [Fintype I]
    (weight : I → ℝ) (anchor : I) (ε cap mass : ℝ)
    (lower : ∀ i, -ε ≤ weight i) (retained : 1-ε ≤ weight anchor)
    (contact : |mass-(∑ i, weight i)| ≤ cap) :
    1-(Fintype.card I : ℝ)*ε-cap ≤ mass := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => weight i+ε) (fun i _ => by linarith [lower i]) (Finset.mem_univ anchor)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  have c := (abs_le.mp contact).1
  linarith

theorem independent_radius_not_uncertainty (R : ℝ → ℝ) (x e : ℝ)
    (he : 0 < e) : R x - R x = 0 ∧ 0 < (x+e)-(x-e) := by
  constructor
  · ring
  · linarith

end VerificationKernel.Mechanics.Recovered.OrderedRoundingImage
end
