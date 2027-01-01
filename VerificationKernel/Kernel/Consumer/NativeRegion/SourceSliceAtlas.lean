import VerificationKernel.Kernel.Consumer.NativeRegion.RoundingImageElemOps

/-! Complementary board fibers, source decision families, carrier stem chains, slice incidence, and ideal box enclosures. -/

section

/-! Pull back binary placement through two complementary stores. The source
encoder and the enclosing task supply separate existence/disposition premises. -/
namespace VerificationKernel.Mechanics.Recovered.ComplementaryBoardFiber

theorem binary_preimage {R : ℝ → ℝ} {t r b : ℝ}
    (hb : 1 < b+b) (hr : b ≤ 1-r)
    (zero₁ : R t = 0 ↔ t ≤ r) (one₁ : R t = 1 ↔ b ≤ t)
    (zero₂ : R (1-t) = 0 ↔ 1-t ≤ r) (one₂ : R (1-t) = 1 ↔ b ≤ 1-t) :
    ((R t = 0 ∨ R t = 1) ∧ (R (1-t) = 0 ∨ R (1-t) = 1)) ↔
      t ≤ r ∨ 1-r ≤ t := by
  constructor
  · rintro ⟨hx,hy⟩
    rcases hx with h | h
    · exact Or.inl (zero₁.mp h)
    rcases hy with k | k
    · exact Or.inr (by linarith [zero₂.mp k])
    · exfalso
      linarith [one₁.mp h, one₂.mp k]
  · rintro (h | h)
    · exact ⟨Or.inl (zero₁.mpr h), Or.inr (one₂.mpr (by linarith))⟩
    · exact ⟨Or.inr (one₁.mpr (by linarith)), Or.inl (zero₂.mpr (by linarith))⟩

end VerificationKernel.Mechanics.Recovered.ComplementaryBoardFiber

end

section

/-! A family reader contracts the same source symbols before support. The
checker binds stored coordinates and its own arithmetic widths separately. -/
namespace VerificationKernel.Mechanics.Recovered.SourceDecisionFamily
open scoped BigOperators

theorem shared_affine_gap {I : Type*} [Fintype I]
    (a b e : I → ℝ) (ca cb da db ra rb : ℝ)
    (he : ∀ i, |e i| ≤ 1) (ha : |da| ≤ ra) (hb : |db| ≤ rb) :
    ca-cb-(∑ i, |a i-b i|)-ra-rb ≤
      (ca+(∑ i, a i*e i)+da)-(cb+(∑ i, b i*e i)+db) := by
  have hsum : -(∑ i, |a i-b i|) ≤ ∑ i, (a i-b i)*e i := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hm : |(a i-b i)*e i| ≤ |a i-b i| := by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (he i) (abs_nonneg (a i-b i))
    exact (neg_le_neg hm).trans (neg_abs_le _)
  have hid : (∑ i, (a i-b i)*e i) = (∑ i, a i*e i)-(∑ i, b i*e i) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hid] at hsum
  have hda := (abs_le.mp ha).1
  have hdb := (abs_le.mp hb).2
  linarith

/-- The joined contract is on one original; decision and value need not share
the same quotient. The interval conclusion is not equality of values. -/
theorem joined_observations {X J : Type*} [LinearOrder J]
    (domain : Set X) (scores : X → J → ℝ) (lower : J → ℝ) (winner : J)
    (value : X → ℝ) (lo hi : ℝ)
    (hb : ∀ x∈domain, ∀ j, lower j ≤ scores x winner-scores x j)
    (he : ∀ j<winner, 0<lower j) (hl : ∀ j, winner<j → 0≤lower j)
    (hv : ∀ x∈domain, value x∈Set.Icc lo hi) :
    ∀ x∈domain, NormalizedSetDecision.FirstMax (scores x) winner ∧ value x∈Set.Icc lo hi := by
  intro x hx
  exact ⟨NormalizedSetDecision.first_max_of_gap_bounds (scores x) lower winner (hb x hx) he hl, hv x hx⟩

/-- Two sound decision-family components cannot assign different decisions
to one common original, even if their internal charts use different grains. -/
theorem incompatible_families_disjoint {X J : Type*} [LinearOrder J]
    (scores : X → J → ℝ) (C D : Set X) (a b : J) (hne : a≠b)
    (ha : ∀ x∈C, NormalizedSetDecision.FirstMax (scores x) a)
    (hb : ∀ x∈D, NormalizedSetDecision.FirstMax (scores x) b) : Disjoint C D := by
  rw [Set.disjoint_left]
  intro x hx hd
  exact hne (NormalizedSetDecision.first_max_unique (scores x) a b (ha x hx) (hb x hd))

end VerificationKernel.Mechanics.Recovered.SourceDecisionFamily

end

/-! Independently checked source-slice integration. -/
section

/-! A one-degree original carrier enters the controller fork through ONE rounded stem product per predecessor coordinate. -/
namespace VerificationKernel.Mechanics.Recovered.CarrierStemChain

/-- relu(BN(RN(w * (s * t)))) in the source's store order. -/
noncomputable def stemChain (R : ℝ → ℝ) (w s μ δ γ β t : ℝ) : ℝ :=
  max (R (R (R (R (R (w * (s * t)) - μ) / δ) * γ) + β)) 0

noncomputable def bnChain (R : ℝ → ℝ) (μ δ γ β u : ℝ) : ℝ :=
  max (R (R (R (R (u - μ) / δ) * γ) + β)) 0

theorem stemChain_eq (R : ℝ → ℝ) (w s μ δ γ β t : ℝ) :
    stemChain R w s μ δ γ β t = bnChain R μ δ γ β (R (w * (s * t))) := rfl

theorem bnChain_monotone (R : ℝ → ℝ) (hR : Monotone R) (μ δ γ β : ℝ)
    (hδ : 0 < δ) (hγ : 0 ≤ γ) : Monotone (bnChain R μ δ γ β) := by
  intro a b hab
  have h1 : R (a - μ) ≤ R (b - μ) := hR (sub_le_sub_right hab μ)
  have h2 : R (R (a - μ) / δ) ≤ R (R (b - μ) / δ) := by
    apply hR; rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hδ.le)
  have h3 := hR (mul_le_mul_of_nonneg_right h2 hγ)
  unfold bnChain
  exact max_le_max (hR (by linarith)) le_rfl

theorem bnChain_antitone (R : ℝ → ℝ) (hR : Monotone R) (μ δ γ β : ℝ)
    (hδ : 0 < δ) (hγ : γ ≤ 0) : Antitone (bnChain R μ δ γ β) := by
  intro a b hab
  have h1 : R (a - μ) ≤ R (b - μ) := hR (sub_le_sub_right hab μ)
  have h2 : R (R (a - μ) / δ) ≤ R (R (b - μ) / δ) := by
    apply hR; rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hδ.le)
  have h3 := hR (mul_le_mul_of_nonpos_right h2 hγ)
  unfold bnChain
  exact max_le_max (hR (by linarith)) le_rfl

/-- Every carrier stem chain is oriented (S1). -/
theorem stemChain_oriented (R : ℝ → ℝ) (hR : Monotone R) (w s μ δ γ β : ℝ) (hδ : 0 < δ) :
    Monotone (stemChain R w s μ δ γ β) ∨ Antitone (stemChain R w s μ δ γ β) := by
  have up : 0 ≤ w * s → Monotone (fun t => R (w * (s * t))) := fun h a b hab =>
    hR (by nlinarith [mul_nonneg h (sub_nonneg.mpr hab)])
  have down : w * s ≤ 0 → Antitone (fun t => R (w * (s * t))) := fun h a b hab =>
    hR (by nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hab)])
  have e : stemChain R w s μ δ γ β = bnChain R μ δ γ β ∘ (fun t => R (w * (s * t))) :=
    funext (stemChain_eq R w s μ δ γ β)
  rw [e]
  rcases le_total 0 (w * s) with hws | hws <;> rcases le_total 0 γ with hγ | hγ
  · exact Or.inl ((bnChain_monotone R hR μ δ γ β hδ hγ).comp (up hws))
  · exact Or.inr ((bnChain_antitone R hR μ δ γ β hδ hγ).comp_monotone (up hws))
  · exact Or.inr ((bnChain_monotone R hR μ δ γ β hδ hγ).comp_antitone (down hws))
  · exact Or.inl ((bnChain_antitone R hR μ δ γ β hδ hγ).comp (down hws))

/-- An oriented chain's fiber is one cell: the owned collapse and its mirror. -/
theorem chain_fiber_convex (φ : ℝ → ℝ) (hφ : Monotone φ ∨ Antitone φ)
    {l x h y : ℝ} (hl : l ≤ x) (hh : x ≤ h) (left : φ l = y) (right : φ h = y) : φ x = y := by
  rcases hφ with hm | ha
  · exact OrderedRoundingImage.one_cell_collapse φ hm hl hh left right
  · have h1 := ha hl
    have h2 := ha hh
    rw [left] at h1
    rw [right] at h2
    exact le_antisymm h1 h2

/-- The binding's per-unit fiber on the word set D: two located ends and no equal value outside them. -/
theorem located_fiber (φ : ℝ → ℝ) (hφ : Monotone φ ∨ Antitone φ) (D : Set ℝ) (v lo hi : ℝ)
    (hlo : φ lo = v) (hhi : φ hi = v)
    (below : ∀ t ∈ D, t < lo → φ t ≠ v) (above : ∀ t ∈ D, hi < t → φ t ≠ v) :
    ∀ t ∈ D, (φ t = v ↔ lo ≤ t ∧ t ≤ hi) := by
  intro t ht
  constructor
  · intro h
    exact ⟨not_lt.mp (fun c => below t ht c h), not_lt.mp (fun c => above t ht c h)⟩
  · rintro ⟨h1, h2⟩
    exact chain_fiber_convex φ hφ h1 h2 hlo hhi

end VerificationKernel.Mechanics.Recovered.CarrierStemChain

end

section

/-! The incidence half of a one-coordinate slice: a row that does not read the moved address is constant along the slice. -/
namespace VerificationKernel.Mechanics.Recovered.SliceIncidence

theorem unread_row_const {A X R : Type*} [DecidableEq A] (row : (A → X) → R) (reads : Set A)
    (local_read : ∀ x y : A → X, (∀ a ∈ reads, x a = y a) → row x = row y)
    (j : A) (hj : j ∉ reads) (x : A → X) (w : X) :
    row (Function.update x j w) = row x :=
  local_read _ _ (fun a ha => Function.update_of_ne (fun h : a = j => hj (h ▸ ha)) w x)

end VerificationKernel.Mechanics.Recovered.SliceIncidence

end

section

/-! The fiber-guard atlas of a complete separating cut along a one-coordinate slice. -/
namespace VerificationKernel.Mechanics.Recovered.SliceFiberAtlas

/-- A fixed native suffix of rounded additions is monotone in its entering accumulator. -/
theorem suffix_monotone (R : ℝ → ℝ) (hR : Monotone R) (suffix : List ℝ) :
    Monotone (fun x => suffix.foldl (fun z d => R (z + d)) x) := by
  induction suffix with
  | nil => exact monotone_id
  | cons c rest ih =>
    intro x y hxy
    show rest.foldl (fun z d => R (z + d)) (R (x + c)) ≤ rest.foldl (fun z d => R (z + d)) (R (y + c))
    exact ih (hR (by linarith))

/-- A slice row of the stem: fixed prefix `P`, one variable product `RN(a * t)`, fixed suffix, stored normalization, and rectifier (`CarrierStemChain.bnChain`), oriented by the signs of `a` and `gamma`. -/
theorem row_oriented (R : ℝ → ℝ) (hR : Monotone R) (a P μ δ γ β : ℝ) (suffix : List ℝ)
    (hδ : 0 < δ) :
    Monotone (fun t => CarrierStemChain.bnChain R μ δ γ β
        (suffix.foldl (fun z d => R (z + d)) (R (P + R (a * t))))) ∨
    Antitone (fun t => CarrierStemChain.bnChain R μ δ γ β
        (suffix.foldl (fun z d => R (z + d)) (R (P + R (a * t))))) := by
  have pre : Monotone (fun u => R (P + u)) := fun u v huv => hR (by linarith)
  have inner : Monotone (fun u => suffix.foldl (fun z d => R (z + d)) (R (P + u))) :=
    (suffix_monotone R hR suffix).comp pre
  have up : 0 ≤ a → Monotone (fun t => R (a * t)) := fun h s t hst =>
    hR (mul_le_mul_of_nonneg_left hst h)
  have down : a ≤ 0 → Antitone (fun t => R (a * t)) := fun h s t hst =>
    hR (mul_le_mul_of_nonpos_left hst h)
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 γ with hγ | hγ
  · exact Or.inl ((CarrierStemChain.bnChain_monotone R hR μ δ γ β hδ hγ).comp (inner.comp (up ha)))
  · exact Or.inr ((CarrierStemChain.bnChain_antitone R hR μ δ γ β hδ hγ).comp_monotone
      (inner.comp (up ha)))
  · exact Or.inr ((CarrierStemChain.bnChain_monotone R hR μ δ γ β hδ hγ).comp_antitone
      (inner.comp_antitone (down ha)))
  · exact Or.inl ((CarrierStemChain.bnChain_antitone R hR μ δ γ β hδ hγ).comp
      (inner.comp_antitone (down ha)))

/-- An oriented map with equal values at two ends is constant between them. -/
theorem oriented_ends_const {K V : Type*} [Preorder K] [PartialOrder V] (φ : K → V)
    (hφ : Monotone φ ∨ Antitone φ) {l x h : K} (hl : l ≤ x) (hh : x ≤ h) (e : φ l = φ h) :
    φ x = φ l := by
  rcases hφ with hm | ha
  · exact le_antisymm ((hm hh).trans_eq e.symm) (hm hl)
  · exact le_antisymm (ha hl) (e.trans_le (ha hh))

/-- The enumerator's soundness: a complete cut vector of oriented rows that agrees at the
two ends of a run agrees at every rank of the run. -/
theorem cut_ends_const {K I V : Type*} [Preorder K] [PartialOrder V] (c : K → I → V)
    (oriented : ∀ i, Monotone (fun t => c t i) ∨ Antitone (fun t => c t i))
    {l x h : K} (hl : l ≤ x) (hh : x ≤ h) (e : c l = c h) : c x = c l :=
  funext fun i => oriented_ends_const (fun t => c t i) (oriented i) hl hh (congrFun e i)

/-- The chart: GUARD the run [lo, hi] of the cut on the slice, PROGRAM the complete
downstream read at the representative's cut value. -/
theorem chart_read {K I V O : Type*} [Preorder K] [PartialOrder V]
    (D : Set K) (c : K → I → V) (Φ : (I → V) → O) (read : K → O)
    (separates : ∀ t ∈ D, read t = Φ (c t))
    (oriented : ∀ i, Monotone (fun t => c t i) ∨ Antitone (fun t => c t i))
    (lo hi : K) (ends : c lo = c hi) :
    ∀ t ∈ D, lo ≤ t → t ≤ hi → c t = c lo ∧ read t = Φ (c lo) := by
  intro t ht hl hh
  have hc := cut_ends_const c oriented hl hh ends
  exact ⟨hc, by rw [separates t ht, hc]⟩

/-- The atlas on a finite cover: every covered original lies in a chart and has its
chart's complete read. -/
theorem atlas_read {ι K I V O : Type*} [Preorder K] [PartialOrder V]
    (D : Set K) (c : K → I → V) (Φ : (I → V) → O) (read : K → O)
    (separates : ∀ t ∈ D, read t = Φ (c t))
    (oriented : ∀ i, Monotone (fun t => c t i) ∨ Antitone (fun t => c t i))
    (F : Finset ι) (lo hi : ι → K)
    (cover : ∀ t ∈ D, ∃ f ∈ F, lo f ≤ t ∧ t ≤ hi f)
    (ends : ∀ f ∈ F, c (lo f) = c (hi f)) :
    ∀ t ∈ D, ∃ f ∈ F, lo f ≤ t ∧ t ≤ hi f ∧ c t = c (lo f) ∧ read t = Φ (c (lo f)) := by
  intro t ht
  obtain ⟨f, hf, hl, hh⟩ := cover t ht
  exact ⟨f, hf, hl, hh, chart_read D c Φ read separates oriented (lo f) (hi f) (ends f hf) t ht hl hh⟩

/-- Overlapping charts agree on the cut, hence on every observation of it. -/
theorem atlas_overlap {K I V O : Type*} [Preorder K] [PartialOrder V]
    (c : K → I → V) (Φ : (I → V) → O)
    (oriented : ∀ i, Monotone (fun t => c t i) ∨ Antitone (fun t => c t i))
    (lo₁ hi₁ lo₂ hi₂ t : K) (e₁ : c lo₁ = c hi₁) (e₂ : c lo₂ = c hi₂)
    (h₁ : lo₁ ≤ t ∧ t ≤ hi₁) (h₂ : lo₂ ≤ t ∧ t ≤ hi₂) :
    c lo₁ = c lo₂ ∧ Φ (c lo₁) = Φ (c lo₂) := by
  have a := cut_ends_const c oriented h₁.1 h₁.2 e₁
  have b := cut_ends_const c oriented h₂.1 h₂.2 e₂
  have hab : c lo₁ = c lo₂ := a.symm.trans b
  exact ⟨hab, by rw [hab]⟩

/-- The atlas guard, both directions: on the covered family the query holds exactly on
the union of the charts whose program satisfies it (`SeparatingCutFibers.guard_iff`). -/
theorem atlas_guard_iff {ι K I V O : Type*} [LinearOrder K] [PartialOrder V]
    (D : Set K) (c : K → I → V) (Φ : (I → V) → O) (read : K → O)
    (separates : ∀ t ∈ D, read t = Φ (c t))
    (oriented : ∀ i, Monotone (fun t => c t i) ∨ Antitone (fun t => c t i))
    (F : Finset ι) (lo hi : ι → K)
    (cover : ∀ t ∈ D, ∃ f ∈ F, lo f ≤ t ∧ t ≤ hi f)
    (ends : ∀ f ∈ F, c (lo f) = c (hi f)) (Q : Set O) :
    ∀ t ∈ D, read t ∈ Q ↔ ∃ f ∈ F, lo f ≤ t ∧ t ≤ hi f ∧ Φ (c (lo f)) ∈ Q :=
  SeparatingCutFibers.guard_iff D c Φ read separates Q F lo hi (fun f => c (lo f)) cover
    (fun f hf _ _ hl hh => cut_ends_const c oriented hl hh (ends f hf))

end VerificationKernel.Mechanics.Recovered.SliceFiberAtlas

end

section

/-! The box in the ideal. -/
namespace VerificationKernel.Mechanics.Recovered.IdealBoxEnclosure

/-- A product's increment is first order in each factor plus the product of the two
deviations, bounded by the product of their bounds. -/
theorem product_increment (x x0 g g0 dx dg : ℝ) (hx : |x - x0| ≤ dx) (hg : |g - g0| ≤ dg) :
    |x * g - x0 * g0 - (x0 * (g - g0) + g0 * (x - x0))| ≤ dx * dg := by
  have h : x * g - x0 * g0 - (x0 * (g - g0) + g0 * (x - x0)) = (x - x0) * (g - g0) := by ring
  rw [h, abs_mul]
  exact mul_le_mul hx hg (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- A rectifier whose pre-activation keeps one sign is affine there: its frame. -/
theorem frame_constant_rectifier (z : ℝ) :
    (0 ≤ z → max z 0 = z) ∧ (z ≤ 0 → max z 0 = 0) :=
  ⟨fun h => max_eq_left h, fun h => max_eq_right h⟩

/-- A straddling rectifier is enclosed by a slope and a radius when the rectifier less the
slope stays in a band of that width over the pre-activation's range. -/
theorem relaxed_rectifier (l h lam mu z z0 : ℝ) (hz : z ∈ Set.Icc l h) (hz0 : z0 ∈ Set.Icc l h)
    (band : ∀ t ∈ Set.Icc l h, 0 ≤ max t 0 - lam * t ∧ max t 0 - lam * t ≤ mu) :
    |max z 0 - max z0 0 - lam * (z - z0)| ≤ mu := by
  have a := band z hz
  have b := band z0 hz0
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- The sigmoid step of the first-order form: the owned centered increment over the input's
range, its radius carried to the deviation's bound. -/
theorem sigmoid_step (a b lower upper u u0 dev : ℝ)
    (hl : 0 ≤ lower) (hu : upper ≤ 1) (hlh : lower ≤ upper)
    (range : ∀ z ∈ Set.Icc a b, lower ≤ Real.sigmoid z ∧ Real.sigmoid z ≤ upper)
    (hx : u ∈ Set.Icc a b) (hy : u0 ∈ Set.Icc a b) (hd : |u - u0| ≤ dev) :
    |Real.sigmoid u - Real.sigmoid u0 - ((lower*(1-upper)+upper*(1-lower))/2)*(u-u0)| ≤
      ((upper*(1-lower)-lower*(1-upper))/2)*dev := by
  have h := NativeSecantField.sigmoid_centered_increment a b lower upper u u0 hl hu hlh range hx hy
  have e : (upper*(1-lower)-lower*(1-upper))/2 = (upper-lower)/2 := by ring
  have hr : 0 ≤ (upper*(1-lower)-lower*(1-upper))/2 := by rw [e]; linarith
  exact h.trans (mul_le_mul_of_nonneg_left hd hr)

/-- The first-order form with a bounded remainder encloses the query on the cut box: the
linear part's supremum plus the remainder bound is an upper end. -/
theorem first_order_enclosure {C : Type*} (P : Set C) (Q lin rem : C → ℝ) (Qb L R : ℝ)
    (form : ∀ c ∈ P, Q c = Qb + lin c + rem c)
    (linear : ∀ c ∈ P, lin c ≤ L) (remainder : ∀ c ∈ P, |rem c| ≤ R) :
    ∀ c ∈ P, Q c ≤ Qb + L + R := by
  intro c hc
  have h1 := form c hc
  have h2 := linear c hc
  have h3 := (abs_le.mp (remainder c hc)).2
  linarith

/-- Ideal box decision: when the cut maps every original of the box into the product where the query is negative and every other rival lies strictly below both pair scores, the first maximum on every original in the box is `b` and never `a`. -/
theorem ideal_box_decision {X C J : Type*} [LinearOrder J]
    (B : Set X) (P : Set C) (cut : X → C) (score : C → J → ℝ) (a b : J) (hab : a < b) (Qhi : ℝ)
    (into : ∀ x ∈ B, cut x ∈ P)
    (query : ∀ c ∈ P, score c a - score c b ≤ Qhi) (margin : Qhi < 0)
    (rivals : ∀ c ∈ P, ∀ k, k ≠ a → k ≠ b → score c k < score c a ∧ score c k < score c b) :
    ∀ x ∈ B, NormalizedSetDecision.FirstMax (score (cut x)) b ∧
      ¬ NormalizedSetDecision.FirstMax (score (cut x)) a := by
  intro x hx
  have hc := into x hx
  have h := NormalizedSetDecision.first_max_pair_iff (score (cut x)) a b hab (rivals _ hc)
  have hq : score (cut x) a < score (cut x) b := by linarith [query _ hc]
  exact ⟨h.2.mpr hq, fun ha => absurd (h.1.mp ha) (not_le.mpr hq)⟩

end VerificationKernel.Mechanics.Recovered.IdealBoxEnclosure

end
