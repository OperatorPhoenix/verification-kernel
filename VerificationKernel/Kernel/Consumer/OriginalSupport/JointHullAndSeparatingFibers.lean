import VerificationKernel.Kernel.Consumer.OriginalSupport.SharedContrastGeometry

/-! Joint source hull obstructions, functional fiber graphs, and complete separating-cut fibers. -/

section

/-! A feasible relaxed assignment caps every certificate. Shared product
hulls can carry endpoint mixtures without carrying an actual source state. -/
namespace VerificationKernel.Mechanics.Recovered.JointSourceHullObstruction
open Matrix

theorem price_refusal {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (c l u x : J → ℝ) (lambda b : I → ℝ) (d target : ℝ)
    (prices : ∀ i, 0 ≤ lambda i) (hullRows : ∀ i, (A *ᵥ x) i ≤ b i)
    (hullBox : ∀ j, l j ≤ x j ∧ x j ≤ u j) (contrary : d+c ⬝ᵥ x < target) :
    d+pricedBound A c (fun i => -lambda i) (fun _ => 0) b l u < target :=
  lt_of_le_of_lt
    (JointSourceSupport.complete_source_lower A c l u x lambda b d prices hullRows hullBox) contrary

theorem uniform_hull_test_refused {X : Type*} (P : Set X) (f : X → ℝ)
    (x : X) (target : ℝ) (member : x∈P) (contrary : f x < target) :
    ¬ (∀ y∈P, target ≤ f y) := by
  intro h
  exact (not_le_of_gt contrary) (h x member)

theorem midpoint_complementarity (l h : ℝ) :
    (h/2)*(h/2-(l+h)/2) = -l*h/4 := by ring

theorem crossing_midpoint_not_response (l h : ℝ) (hl : l<0) (hh : 0<h) :
    h/2 ≠ max ((l+h)/2) 0 := by
  intro source
  have zero := SharedContrastBudget.response_complementarity ((l+h)/2)
  rw [← source,midpoint_complementarity] at zero
  have negative := mul_neg_of_neg_of_pos hl hh
  nlinarith

/-- A positive lift keeps both epigraph inequalities but loses the source
graph even when the entire prepared argument is held fixed. -/
theorem fixed_argument_lift (z delta : ℝ) (hd : 0<delta) :
    0≤max z 0+delta ∧ z≤max z 0+delta ∧
      0<(max z 0+delta)*(max z 0+delta-z) := by
  have hy : 0≤max z 0 := le_max_right _ _
  have hz : z≤max z 0 := le_max_left _ _
  have h1 : 0<max z 0+delta := by linarith
  have h2 : 0<max z 0+delta-z := by linarith
  exact ⟨le_of_lt h1,by linarith,mul_pos h1 h2⟩

/-- All four rectangle sides are needed. No actual product equality assumed. -/
theorem product_endpoint_bounds (p m a b l g h : ℝ)
    (lg : l<g) (gh : g<h)
    (lower1 : l*p+a*g-m ≤ a*l) (lower2 : h*p+b*g-m ≤ b*h)
    (upper1 : m-h*p-a*g ≤ -a*h) (upper2 : m-l*p-b*g ≤ -b*l) :
    (a ≤ (h*p-m)/(h-g) ∧ (h*p-m)/(h-g) ≤ b) ∧
      (a ≤ (m-l*p)/(g-l) ∧ (m-l*p)/(g-l) ≤ b) := by
  have hg : 0 < h - g := sub_pos.mpr gh
  have gl : 0 < g - l := sub_pos.mpr lg
  exact ⟨⟨(le_div_iff₀ hg).mpr (by nlinarith), (div_le_iff₀ hg).mpr (by nlinarith)⟩,
         ⟨(le_div_iff₀ gl).mpr (by nlinarith), (div_le_iff₀ gl).mpr (by nlinarith)⟩⟩

/-- One mixing weight explains both payload and product means. It is not
an actual product at the mean gain and payload. -/
theorem product_endpoint_expansion (p m l g h : ℝ) (lg : l<g) (gh : g<h) :
    p=(1-(g-l)/(h-l))*((h*p-m)/(h-g)) + ((g-l)/(h-l))*((m-l*p)/(g-l)) ∧
    m=(1-(g-l)/(h-l))*l*((h*p-m)/(h-g)) + ((g-l)/(h-l))*h*((m-l*p)/(g-l)) := by
  have hgl : g-l≠0 := ne_of_gt (sub_pos.mpr lg)
  have hhg : h-g≠0 := ne_of_gt (sub_pos.mpr gh)
  have hhl : h-l≠0 := ne_of_gt (sub_pos.mpr (lt_trans lg gh))
  constructor <;> field_simp [hgl,hhg,hhl] <;> ring

theorem mixture_weight (l g h : ℝ) (lg : l<g) (gh : g<h) :
    0<(g-l)/(h-l) ∧ (g-l)/(h-l)<1 := by
  have hlh : 0 < h - l := sub_pos.mpr (lt_trans lg gh)
  exact ⟨div_pos (sub_pos.mpr lg) hlh, (div_lt_one hlh).mpr (by linarith)⟩

/-- For a positive fixed payload, an actual native product requires this
gain interval; the negative case follows by negating payload and product. -/
theorem native_gain_interval (p g m e E : ℝ) (hp : 0<p)
    (source : m=g*p+e) (lower : -E≤e) (upper : e≤E) :
    (m-E)/p ≤ g ∧ g ≤ (m+E)/p :=
  ⟨(div_le_iff₀ hp).mpr (by nlinarith), (le_div_iff₀ hp).mpr (by nlinarith)⟩

end VerificationKernel.Mechanics.Recovered.JointSourceHullObstruction

end


section

/-! Functional graph over an exact original fiber: composes an admitted complete
writer relation with its existing preimage without requiring an injective original
map or a linear downstream map. -/
namespace VerificationKernel.Mechanics.Recovered.JointSourceImage

/-- Both directions of the functional-graph pullback: `E t (p, w) z` is the ordered
native source with exposed predecessor `p`, boundary `w`, and private records `z`;
`source` is determinism in source order and `preimage` is the predecessor's original fiber. -/
theorem fork_source_iff {T P W Z : Type*} (D : Set T)
    (E : T → P × W → Z → Prop) (pred : T → P) (records : T → Z) (fork : P → W)
    (source : ∀ t ∈ D, ∀ p w z, E t (p, w) z ↔ z = records t ∧ p = pred t ∧ w = fork p)
    (fiber : P → Set T) (preimage : ∀ t ∈ D, ∀ p, pred t = p ↔ t ∈ fiber p) :
    ∀ t ∈ D, ∀ p w, (∃ z, E t (p, w) z) ↔ t ∈ fiber p ∧ w = fork p := by
  intro t ht p w
  exact ⟨fun ⟨z, hz⟩ => let ⟨_, hp, hw⟩ := (source t ht p w z).mp hz; ⟨(preimage t ht p).mp hp.symm, hw⟩,
    fun ⟨hf, hw⟩ => ⟨records t, (source t ht p w _).mpr ⟨rfl, ((preimage t ht p).mpr hf).symm, hw⟩⟩⟩

/-- The original eliminated: the realizing originals are exactly the fiber. -/
theorem fork_source_exists {T P W Z : Type*} (D : Set T)
    (E : T → P × W → Z → Prop) (pred : T → P) (records : T → Z) (fork : P → W)
    (source : ∀ t ∈ D, ∀ p w z, E t (p, w) z ↔ z = records t ∧ p = pred t ∧ w = fork p)
    (fiber : P → Set T) (preimage : ∀ t ∈ D, ∀ p, pred t = p ↔ t ∈ fiber p) (p : P) (w : W) :
    (∃ t ∈ D, ∃ z, E t (p, w) z) ↔ (∃ t ∈ D, t ∈ fiber p) ∧ w = fork p := by
  have key := fork_source_iff D E pred records fork source fiber preimage
  exact ⟨fun ⟨t, ht, hz⟩ => let ⟨hf, hw⟩ := (key t ht p w).mp hz; ⟨⟨t, ht, hf⟩, hw⟩,
         fun ⟨⟨t, ht, hf⟩, hw⟩ => ⟨t, ht, (key t ht p w).mpr ⟨hf, hw⟩⟩⟩

end VerificationKernel.Mechanics.Recovered.JointSourceImage

end

section

/-! Complete separating cut: every observed read is a function of the cut, and the
cut's fibers on a one-coordinate slice are word intervals (`original_slice_iff`).
The query regime on a covered family is then exactly a union of fibers in both directions. -/
namespace VerificationKernel.Mechanics.Recovered.SeparatingCutFibers

/-- The finite-cover form of `JointSourceImage.fork_source_iff`, with the predecessor
generalised to a complete separating cut. -/
theorem guard_iff {ι K V O : Type*} [LinearOrder K] (D : Set K) (cut : K → V) (Φ : V → O)
    (read : K → O) (separates : ∀ t ∈ D, read t = Φ (cut t)) (Q : Set O)
    (I : Finset ι) (lo hi : ι → K) (val : ι → V)
    (cover : ∀ t ∈ D, ∃ i ∈ I, lo i ≤ t ∧ t ≤ hi i)
    (fiber : ∀ i ∈ I, ∀ t ∈ D, lo i ≤ t → t ≤ hi i → cut t = val i) :
    ∀ t ∈ D, read t ∈ Q ↔ ∃ i ∈ I, lo i ≤ t ∧ t ≤ hi i ∧ Φ (val i) ∈ Q := by
  intro t ht
  constructor
  · intro hq
    obtain ⟨i, hiI, hl, hh⟩ := cover t ht
    refine ⟨i, hiI, hl, hh, ?_⟩
    rwa [separates t ht, fiber i hiI t ht hl hh] at hq
  · rintro ⟨i, hiI, hl, hh, hq⟩
    rwa [separates t ht, fiber i hiI t ht hl hh]

/-- The separating boundary lies on fiber edges: two originals with the same cut
value have the same complete read, so a regime change forces a cut change. -/
theorem regime_change_changes_cut {K V O : Type*} (D : Set K) (cut : K → V) (Φ : V → O)
    (read : K → O) (separates : ∀ t ∈ D, read t = Φ (cut t)) (Q : Set O)
    (s t : K) (hs : s ∈ D) (ht : t ∈ D) (differ : (read s ∈ Q) ≠ (read t ∈ Q)) :
    cut s ≠ cut t := by
  intro h
  apply differ
  rw [separates s hs, separates t ht, h]

end VerificationKernel.Mechanics.Recovered.SeparatingCutFibers

end
