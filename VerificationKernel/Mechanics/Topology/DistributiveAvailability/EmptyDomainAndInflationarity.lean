import VerificationKernel.Mechanics.Topology.DistributiveAvailability.AgreementAndComposition

/-!
# Distributive Availability — EmptyDomainAndInflationarity

Exact empty-domain convention, finite target/source compactness, and inflationarity.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uL₀ uL₁ uL₂

namespace VerificationKernel.Mechanics.Topology

/-! ## Exact empty-domain convention -/

theorem spectrumDomain_isEmpty_of_domain_eq_bot {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (hP : P.domain = ⊥) :
    IsEmpty (SpectrumDomain P) :=
  ⟨fun ⟨_, hp⟩ => by rw [hP] at hp; simp at hp⟩

theorem selectedSpectralDomain_isEmpty_of_domain_eq_bot {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (hP : P.domain = ⊥) :
    IsEmpty (SelectedSpectralDomain P) :=
  ⟨fun ⟨_, hp⟩ => by rw [hP] at hp; simp at hp⟩

theorem orderedPatchDomain_isEmpty_of_domain_eq_bot {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (hP : P.domain = ⊥) :
    IsEmpty (OrderedPatchDomain P) :=
  ⟨fun ⟨_, hp⟩ => by rw [hP] at hp; simp at hp⟩

theorem selectedSpectralAction_unique_of_emptyDomain {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (hP : P.domain = ⊥)
    (f : SelectedSpectralDomain P → SpectralView Tgt) :
    f = selectedSpectralAction P := by
  letI := selectedSpectralDomain_isEmpty_of_domain_eq_bot P hP
  exact funext isEmptyElim

theorem orderedPatchAction_unique_of_emptyDomain {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (hP : P.domain = ⊥)
    (f : OrderedPatchDomain P → PatchView Tgt) :
    f = orderedPatchAction P := by
  letI := orderedPatchDomain_isEmpty_of_domain_eq_bot P hP
  exact funext isEmptyElim

/-- The degenerate lower interval below bottom has no proper prime filter.
This validates the primary empty convention without `Nontrivial` or
`Nonempty` hypotheses. -/
theorem bottomIicBoundedLatticeHom_isEmpty (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    IsEmpty (BoundedLatticeHom (Set.Iic (⊥ : L)) Bool) :=
  ⟨fun p => by
    have hSame : (⊤ : Set.Iic (⊥ : L)) = (⊥ : Set.Iic (⊥ : L)) :=
      Subtype.ext (le_antisymm (⊤ : Set.Iic (⊥ : L)).2 bot_le)
    have hTop := p.map_top'
    rw [hSame, p.map_bot'] at hTop
    contradiction⟩

/-! ## Finite target representation and finite source compactness -/

/-- With finite target lattice, every target spectral open is represented by
one selected predicate, so its inverse image has the exact selected-basic
formula. -/
theorem selectedSpectralAction_preimage_open_of_finite_target {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt] [Finite Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (S : Set (SpectralView Tgt)) (hS : IsOpen S) :
    ∃ U : Tgt, selectedSpectralAction P ⁻¹' S = Subtype.val ⁻¹' spectralBasic (P U) :=
  let ⟨U, hU⟩ := finite_spectralOpen_eq_basic S hS
  ⟨U, hU ▸ selectedSpectralAction_preimage_basic P U⟩

theorem selectedSpectralAction_preimage_compactOpen_of_finite_target {Src : Type uL₀}
    {Tgt : Type uL₁} [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt]
    [BoundedOrder Tgt] [Finite Tgt] (P : RelativeAvailabilityPullback Src Tgt)
    (S : Set (SpectralView Tgt)) (hOpen : IsOpen S) (_hCompact : IsCompact S) :
    ∃ U : Tgt, selectedSpectralAction P ⁻¹' S = Subtype.val ⁻¹' spectralBasic (P U) :=
  selectedSpectralAction_preimage_open_of_finite_target P S hOpen

/-- With finite target lattice, every patch-clopen upset is represented by
one selected positive predicate. -/
theorem orderedPatchAction_preimage_clopenUpperSet_of_finite_target {Src : Type uL₀}
    {Tgt : Type uL₁} [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt]
    [BoundedOrder Tgt] [Finite Tgt] (P : RelativeAvailabilityPullback Src Tgt)
    (S : Set (PatchView Tgt)) (hClopen : IsClopen S) (hUpper : IsUpperSet S) :
    ∃ U : Tgt, orderedPatchAction P ⁻¹' S = Subtype.val ⁻¹' patchPositiveBasic (P U) :=
  let ⟨U, hU⟩ := finite_patchClopenUpperSet_eq_positiveBasic S hClopen hUpper
  ⟨U, hU ▸ orderedPatchAction_preimage_positiveBasic P U⟩

/-- Compactness of a spectral source preimage requires finite source here;
finite target alone was used only for representability above. -/
theorem selectedSpectralAction_preimage_isCompact_of_finite_source {Src : Type uL₀}
    {Tgt : Type uL₁} [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt]
    [BoundedOrder Tgt] [Finite Src] (P : RelativeAvailabilityPullback Src Tgt)
    (S : Set (SpectralView Tgt)) :
    IsCompact (selectedSpectralAction P ⁻¹' S) := by
  letI := finite_spectralView Src
  letI : Finite (SelectedSpectralDomain P) := Finite.of_injective Subtype.val Subtype.val_injective
  exact (Set.toFinite _).isCompact

theorem orderedPatchAction_preimage_isCompact_of_finite_source {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt] [Finite Src]
    (P : RelativeAvailabilityPullback Src Tgt) (S : Set (PatchView Tgt)) :
    IsCompact (orderedPatchAction P ⁻¹' S) := by
  letI := finite_patchView Src
  letI : Finite (OrderedPatchDomain P) := Finite.of_injective Subtype.val Subtype.val_injective
  exact (Set.toFinite _).isCompact

/-! ## Inflationarity is a separate trajectory law -/

/-- Unlock-only evolution on a selected availability preorder. -/
def AvailabilityInflationary {X : Type uX} (L : ConcreteAvailabilityLattice X) (u : X → X) : Prop :=
  ∀ x : X, availabilityQuotientMap L x ≤ availabilityQuotientMap L (u x)

/-- Ordinary order preservation compares two inputs and is definitionally
separate from `AvailabilityInflationary`. -/
def AvailabilityMonotone {X : Type uX} (L : ConcreteAvailabilityLattice X) (u : X → X) : Prop :=
  ∀ ⦃x y : X⦄,
    availabilityQuotientMap L x ≤ availabilityQuotientMap L y →
      availabilityQuotientMap L (u x) ≤ availabilityQuotientMap L (u y)

/-- Inflationarity directly gives persistence of every selected
availability membership along one trajectory step. -/
theorem selectedMembership_persists_of_inflationary {X : Type uX}
    (L : ConcreteAvailabilityLattice X) (u : X → X) (hu : AvailabilityInflationary L u)
    (x : X) (U : L) (hx : x ∈ (U : Set X)) :
    u x ∈ (U : Set X) :=
  (availabilityQuotientMap_le_iff L x (u x)).1 (hu x) U hx

theorem positiveEvaluation_le_of_inflationary {X : Type uX}
    (L : ConcreteAvailabilityLattice X) (u : X → X) (hu : AvailabilityInflationary L u) (x : X) :
    positiveEvaluation L x ≤ positiveEvaluation L (u x) :=
  (positiveEvaluation_le_iff L x (u x)).2 (hu x)

/-- Cross-carrier order preservation for a deterministic update. -/
def AvailabilityOrderPreserving {X : Type uX} {Y : Type uY}
    (Src : ConcreteAvailabilityLattice X) (Tgt : ConcreteAvailabilityLattice Y) (f : X → Y) : Prop :=
  ∀ ⦃x y : X⦄,
    availabilityQuotientMap Src x ≤ availabilityQuotientMap Src y →
      availabilityQuotientMap Tgt (f x) ≤ availabilityQuotientMap Tgt (f y)

namespace AdmittedAvailabilityMap

variable {X : Type uX} {Y : Type uY}
  {Src : ConcreteAvailabilityLattice X} {Tgt : ConcreteAvailabilityLattice Y}
  {P : RelativeAvailabilityPullback Src Tgt} (A : AdmittedAvailabilityMap Src Tgt P)

/-- A native map with a proved full selected domain, viewed as a total
carrier map. -/
def totalMap (hFull : P.domain = ⊤) : X → Y :=
  fun x => A.map ⟨x, by rw [hFull]; simp⟩

/-- Every total exact native map is monotone for the selected availability
preorders.  This is order preservation, not inflationarity. -/
theorem totalMap_availabilityOrderPreserving (hFull : P.domain = ⊤) :
    AvailabilityOrderPreserving Src Tgt (A.totalMap hFull) := by
  intro x y hxy
  rw [availabilityQuotientMap_le_iff] at hxy ⊢
  have hxD : x ∈ ((P.domain : Src) : Set X) := by rw [hFull]; simp
  have hyD : y ∈ ((P.domain : Src) : Set X) := by rw [hFull]; simp
  intro U hxOut
  exact (A.pull_exact U y hyD).1 (hxy (P U) ((A.pull_exact U x hxD).2 hxOut))

end AdmittedAvailabilityMap

/-!
No implication from `AvailabilityMonotone` to `AvailabilityInflationary` is
asserted here.  Their separation is witnessed by the finite control module.
-/

end VerificationKernel.Mechanics.Topology
