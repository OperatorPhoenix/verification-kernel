import VerificationKernel.Mechanics.Topology.DistributiveAvailability.EvaluationAndDensity

/-!
# Distributive Availability — FinitePromotion

Finite realization, topology, and Priestley/order promotion.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uL₀ uL₁ uL₂

namespace VerificationKernel.Mechanics.Topology

/-! ## Finite realization promotion -/

theorem finite_positiveSpectrum (L : Type uL₀) [DistribLattice L] [BoundedOrder L] [Finite L] :
    Finite (PositiveSpectrum L) :=
  Finite.of_injective (fun p : PositiveSpectrum L => fun U : L => p U)
    (fun _ _ h => PositiveSpectrum.ext (congrFun h))

theorem finite_spectralView (L : Type uL₀) [DistribLattice L] [BoundedOrder L] [Finite L] :
    Finite (SpectralView L) :=
  letI := finite_positiveSpectrum L
  Finite.of_injective SpectralView.point (fun _ _ h => SpectralView.ext h)

theorem finite_patchView (L : Type uL₀) [DistribLattice L] [BoundedOrder L] [Finite L] :
    Finite (PatchView L) :=
  letI := finite_positiveSpectrum L
  Finite.of_injective PatchView.point (fun _ _ h => PatchView.ext h)

/-- For a finite concrete availability lattice, every formal selected prime
filter is realized. -/
theorem positiveEvaluation_surjective_of_finite {X : Type uX}
    (L : ConcreteAvailabilityLattice X) [Finite L] :
    Function.Surjective (positiveEvaluation L) := by
  classical
  letI := Fintype.ofFinite L
  intro p
  let positive : Finset L := Finset.univ.filter (fun U => p U = true)
  let negative : Finset L := Finset.univ.filter (fun U => p U = false)
  have hNonempty : (patchCylinder positive negative : Set (PatchView L)).Nonempty :=
    ⟨⟨p⟩, fun _ hU => (Finset.mem_filter.1 hU).2, fun _ hU => (Finset.mem_filter.1 hU).2⟩
  obtain ⟨x, hx⟩ := patchCylinder_realized L positive negative hNonempty
  refine ⟨x, PositiveSpectrum.ext fun U => ?_⟩
  cases h : p U
  · exact hx.2 U (by simp [negative, h])
  · exact hx.1 U (by simp [positive, h])

theorem completeSignedCell_nonempty_of_finite {X : Type uX}
    (L : ConcreteAvailabilityLattice X) [Finite L] (p : PositiveSpectrum L) :
    (completeSignedCell L p).Nonempty :=
  (completeSignedCell_nonempty_iff_realized L p).2 (positiveEvaluation_surjective_of_finite L p)

/-! ## Finite topology and order promotion -/

/-- Every spectral open is an upset for prime-filter inclusion.  This uses
only the generated positive topology and does not require finiteness. -/
theorem spectralOpen_isUpperSet {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    {S : Set (SpectralView L)} (hS : IsOpen S) :
    IsUpperSet S := by
  change TopologicalSpace.GenerateOpen (Set.range (spectralBasic (L := L))) S at hS
  induction hS with
  | basic _ hs => obtain ⟨U, rfl⟩ := hs; exact spectralBasic_isUpperSet U
  | univ => exact isUpperSet_univ
  | inter _ _ _ _ hs ht => exact hs.inter ht
  | sUnion _ _ hfamily => exact isUpperSet_sUnion hfamily

/-- Finite meet of all selected predicates true at a formal spectrum point.
Its positive basic is the principal upset of that point. -/
noncomputable def principalSpectrumAvailability {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    [Finite L] (p : PositiveSpectrum L) : L := by
  classical
  letI := Fintype.ofFinite L
  exact Finset.univ.inf (fun U : L => if p U = true then U else ⊤)

theorem principalSpectrumAvailability_true_iff {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    [Finite L] (p q : PositiveSpectrum L) :
    q (principalSpectrumAvailability p) = true ↔ p ≤ q := by
  classical
  letI := Fintype.ofFinite L
  change q (Finset.univ.inf (fun U : L => if p U = true then U else ⊤)) = true ↔
    ∀ U : L, p U = true → q U = true
  rw [PositiveSpectrum.map_finset_inf_true_iff]
  simp only [Finset.mem_univ, true_implies]
  refine ⟨fun h U hp => by simpa [hp] using h U, fun h U => ?_⟩
  by_cases hp : p U = true <;> simp [hp]
  exact h U hp

/-- Finite join of principal selected predicates over an arbitrary upset of
the finite formal spectrum. -/
noncomputable def availabilityOfSpectrumUpperSet {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    [Finite L] (S : Set (PositiveSpectrum L)) : L := by
  classical
  letI := finite_positiveSpectrum L
  letI := Fintype.ofFinite (PositiveSpectrum L)
  exact Finset.univ.sup (fun p : PositiveSpectrum L =>
    if p ∈ S then principalSpectrumAvailability p else ⊥)

theorem availabilityOfSpectrumUpperSet_true_iff {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    [Finite L] (S : Set (PositiveSpectrum L)) (hS : IsUpperSet S) (q : PositiveSpectrum L) :
    q (availabilityOfSpectrumUpperSet S) = true ↔ q ∈ S := by
  classical
  letI := finite_positiveSpectrum L
  letI := Fintype.ofFinite (PositiveSpectrum L)
  change q (Finset.univ.sup (fun p : PositiveSpectrum L =>
    if p ∈ S then principalSpectrumAvailability p else ⊥)) = true ↔ q ∈ S
  rw [PositiveSpectrum.map_finset_sup_true_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    by_cases hpS : p ∈ S
    · exact hS ((principalSpectrumAvailability_true_iff p q).1 (by simpa [hpS] using hp)) hpS
    · simp [hpS] at hp
  · intro hqS
    exact ⟨q, by simpa [hqS] using (principalSpectrumAvailability_true_iff q q).2 le_rfl⟩

theorem positiveBasic_availabilityOfSpectrumUpperSet {L : Type uL₀} [DistribLattice L]
    [BoundedOrder L] [Finite L] (S : Set (PositiveSpectrum L)) (hS : IsUpperSet S) :
    positiveBasic (availabilityOfSpectrumUpperSet S) = S :=
  Set.ext (availabilityOfSpectrumUpperSet_true_iff S hS)

/-- Every open in the finite selected spectral view is one selected positive
basic. -/
theorem finite_spectralOpen_eq_basic {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    [Finite L] (S : Set (SpectralView L)) (hS : IsOpen S) :
    ∃ U : L, spectralBasic U = S := by
  let raw : Set (PositiveSpectrum L) := {p | SpectralView.mk p ∈ S}
  have rawUpper : IsUpperSet raw := fun _ _ hpq hp => spectralOpen_isUpperSet hS hpq hp
  refine ⟨availabilityOfSpectrumUpperSet raw, Set.ext fun p => ?_⟩
  change p.point ∈ positiveBasic (availabilityOfSpectrumUpperSet raw) ↔ p ∈ S
  rw [positiveBasic_availabilityOfSpectrumUpperSet raw rawUpper]; rfl

/-- Every upset of the finite patch point order is one selected positive
basic; clopenness is not needed for existence. -/
theorem finite_patchUpperSet_eq_positiveBasic {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    [Finite L] (S : Set (PatchView L)) (hS : IsUpperSet S) :
    ∃ U : L, patchPositiveBasic U = S := by
  let raw : Set (PositiveSpectrum L) := {p | PatchView.mk p ∈ S}
  have rawUpper : IsUpperSet raw := fun _ _ hpq hp => hS hpq hp
  refine ⟨availabilityOfSpectrumUpperSet raw, Set.ext fun p => ?_⟩
  change p.point ∈ positiveBasic (availabilityOfSpectrumUpperSet raw) ↔ p ∈ S
  rw [positiveBasic_availabilityOfSpectrumUpperSet raw rawUpper]; rfl

/-- Finite selected positive basics are compact open. -/
theorem finite_spectralBasic_isCompact {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    [Finite L] (U : L) :
    IsCompact (spectralBasic U) := by
  letI := finite_spectralView L
  exact Set.toFinite (spectralBasic U) |>.isCompact

theorem finite_spectralBasic_isCompactOpen {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    [Finite L] (U : L) :
    IsCompact (spectralBasic U) ∧ IsOpen (spectralBasic U) :=
  ⟨finite_spectralBasic_isCompact U, spectralBasic_isOpen U⟩

/-- Consequently every compact open in the finite spectral view is exactly
one selected positive basic. -/
theorem finite_spectralCompactOpen_eq_basic {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    [Finite L] (S : Set (SpectralView L)) (hOpen : IsOpen S) (_hCompact : IsCompact S) :
    ∃ U : L, spectralBasic U = S :=
  finite_spectralOpen_eq_basic S hOpen

/-- Patch-clopen upsets, and in fact all finite patch upsets, are exactly the
selected positive basics. -/
theorem finite_patchClopenUpperSet_eq_positiveBasic {L : Type uL₀} [DistribLattice L]
    [BoundedOrder L] [Finite L] (S : Set (PatchView L)) (_hClopen : IsClopen S)
    (hUpper : IsUpperSet S) :
    ∃ U : L, patchPositiveBasic U = S :=
  finite_patchUpperSet_eq_positiveBasic S hUpper

theorem finite_spectralView_isCompact_univ (L : Type uL₀) [DistribLattice L] [BoundedOrder L]
    [Finite L] :
    IsCompact (Set.univ : Set (SpectralView L)) := by
  letI := finite_spectralView L
  exact isCompact_univ

theorem finite_patchView_isCompact_univ (L : Type uL₀) [DistribLattice L] [BoundedOrder L]
    [Finite L] :
    IsCompact (Set.univ : Set (PatchView L)) := by
  letI := finite_patchView L
  exact isCompact_univ

/-- Selected clopen upsets separate the patch order: failure of `p ≤ q`
has a positive coordinate true at `p` and false at `q`. -/
theorem patch_order_disconnected_by_selected_clopen {L : Type uL₀} [DistribLattice L]
    [BoundedOrder L] {p q : PatchView L} (h : ¬ p ≤ q) :
    ∃ U : L,
      p ∈ patchPositiveBasic U ∧
      q ∉ patchPositiveBasic U ∧
      IsClopen (patchPositiveBasic U) ∧
      IsUpperSet (patchPositiveBasic U) := by
  classical
  by_contra hNone
  apply h
  intro U hp
  by_contra hq
  exact hNone ⟨U, hp, hq, patchPositiveBasic_isClopen U, patchPositiveBasic_isUpperSet U⟩

end VerificationKernel.Mechanics.Topology
