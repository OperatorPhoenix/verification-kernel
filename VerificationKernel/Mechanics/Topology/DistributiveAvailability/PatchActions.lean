import VerificationKernel.Mechanics.Topology.DistributiveAvailability.RelativePullbacks

/-!
# Distributive Availability — PatchActions

Selected spectral and ordered patch actions and inverse-law uniqueness.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uL₀ uL₁ uL₂

namespace VerificationKernel.Mechanics.Topology

/-! ## Selected spectral and ordered patch actions -/

/-- Formal spectrum points lying in the selected positive domain. -/
abbrev SpectrumDomain {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :=
  {p : PositiveSpectrum Src // p P.domain = true}

/-- Pull a prime filter back through a relative availability pullback. -/
def spectrumMap {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :
    SpectrumDomain P → PositiveSpectrum Tgt :=
  fun p => ⟨{
    toFun := fun U => p.1 (P U)
    map_bot' := by simp
    map_top' := by simpa using p.2
    map_sup' := fun U V => by simp
    map_inf' := fun U V => by simp }⟩

@[simp] theorem spectrumMap_apply {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (p : SpectrumDomain P) (U : Tgt) :
    spectrumMap P p U = p.1 (P U) := rfl

/-- Exact selected-basic inverse image, inside the domain subtype. -/
theorem spectrumMap_preimage_positiveBasic {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (U : Tgt) :
    spectrumMap P ⁻¹' positiveBasic U = Subtype.val ⁻¹' positiveBasic (P U) := rfl

theorem spectrumMap_monotone {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :
    Monotone (spectrumMap P) := fun _ _ hpq U hp => hpq (P U) hp

/-- Candidate maps are compared by the exact inverse images of all selected
positive basics, not merely by continuity and monotonicity. -/
def HasSelectedBasicInverseLaw {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt)
    (f : SpectrumDomain P → PositiveSpectrum Tgt) : Prop :=
  ∀ U : Tgt, f ⁻¹' positiveBasic U = Subtype.val ⁻¹' positiveBasic (P U)

theorem spectrumMap_hasSelectedBasicInverseLaw {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :
    HasSelectedBasicInverseLaw P (spectrumMap P) :=
  spectrumMap_preimage_positiveBasic P

/-- The selected-basic equations determine the formal action pointwise. -/
theorem spectrumMap_unique_of_selectedBasicInverseLaw {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt)
    (f : SpectrumDomain P → PositiveSpectrum Tgt) (hf : HasSelectedBasicInverseLaw P f) :
    f = spectrumMap P :=
  funext fun p => PositiveSpectrum.ext fun U => Bool.eq_iff_iff.2 (Set.ext_iff.1 (hf U) p)

/-- Domain in the positive/spectral topology view. -/
abbrev SelectedSpectralDomain {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :=
  {p : SpectralView Src // p.point P.domain = true}

/-- Domain in the ordered finite-signed patch topology view. -/
abbrev OrderedPatchDomain {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :=
  {p : PatchView Src // p.point P.domain = true}

/-- Arbitrary-size selected spectral action.  This name does not assert a
full spectral duality theorem. -/
def selectedSpectralAction {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :
    SelectedSpectralDomain P → SpectralView Tgt :=
  fun p => ⟨spectrumMap P ⟨p.1.point, p.2⟩⟩

/-- Arbitrary-size selected ordered patch action.  Compactness is not part
of this definition. -/
def orderedPatchAction {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :
    OrderedPatchDomain P → PatchView Tgt :=
  fun p => ⟨spectrumMap P ⟨p.1.point, p.2⟩⟩

theorem selectedSpectralAction_preimage_basic {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (U : Tgt) :
    selectedSpectralAction P ⁻¹' spectralBasic U = Subtype.val ⁻¹' spectralBasic (P U) := rfl

theorem orderedPatchAction_preimage_positiveBasic {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (U : Tgt) :
    orderedPatchAction P ⁻¹' patchPositiveBasic U =
      Subtype.val ⁻¹' patchPositiveBasic (P U) := rfl

theorem selectedSpectralAction_monotone {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :
    Monotone (selectedSpectralAction P) := fun _ _ hpq U hp => hpq (P U) hp

theorem orderedPatchAction_monotone {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :
    Monotone (orderedPatchAction P) := fun _ _ hpq U hp => hpq (P U) hp

theorem selectedSpectralAction_continuous {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :
    Continuous (selectedSpectralAction P) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U, rfl⟩
  rw [selectedSpectralAction_preimage_basic]
  exact (spectralBasic_isOpen (P U)).preimage continuous_subtype_val

/-- A finite signed source cylinder interpreted inside the exact patch
domain subtype. -/
def orderedPatchDomainCylinder {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (positive negative : Finset Tgt) :
    Set (OrderedPatchDomain P) :=
  {p | (∀ U ∈ positive, p.1.point (P U) = true) ∧ ∀ V ∈ negative, p.1.point (P V) = false}

theorem orderedPatchDomainCylinder_isOpen {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (positive negative : Finset Tgt) :
    IsOpen (orderedPatchDomainCylinder P positive negative) := by
  classical
  have hEq : orderedPatchDomainCylinder P positive negative =
      Subtype.val ⁻¹' patchCylinder (positive.image (fun U => P U))
        (negative.image (fun U => P U)) := by
    ext p; simp [orderedPatchDomainCylinder, patchCylinder]
  rw [hEq]
  exact (patchCylinder_isOpen _ _).preimage continuous_subtype_val

theorem orderedPatchAction_preimage_cylinder {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (positive negative : Finset Tgt) :
    orderedPatchAction P ⁻¹' patchCylinder positive negative =
      orderedPatchDomainCylinder P positive negative := rfl

theorem orderedPatchAction_continuous {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :
    Continuous (orderedPatchAction P) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨⟨positive, negative⟩, rfl⟩
  rw [orderedPatchAction_preimage_cylinder]
  exact orderedPatchDomainCylinder_isOpen P positive negative

/-- The two topology views have the same formal points and exact domain, but
are related by an explicit equivalence rather than definitional equality. -/
def selectedSpectralOrderedPatchDomainEquiv {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) :
    SelectedSpectralDomain P ≃ OrderedPatchDomain P where
  toFun p := ⟨⟨p.1.point⟩, p.2⟩
  invFun p := ⟨⟨p.1.point⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem selectedSpectral_orderedPatch_point_compatibility {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt) (p : SelectedSpectralDomain P) :
    spectralPatchEquiv Tgt (selectedSpectralAction P p) =
      orderedPatchAction P (selectedSpectralOrderedPatchDomainEquiv P p) := rfl

def HasSelectedSpectralBasicInverseLaw {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt)
    (f : SelectedSpectralDomain P → SpectralView Tgt) : Prop :=
  ∀ U : Tgt, f ⁻¹' spectralBasic U = Subtype.val ⁻¹' spectralBasic (P U)

def HasOrderedPatchPositiveInverseLaw {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt)
    (f : OrderedPatchDomain P → PatchView Tgt) : Prop :=
  ∀ U : Tgt, f ⁻¹' patchPositiveBasic U = Subtype.val ⁻¹' patchPositiveBasic (P U)

theorem selectedSpectralAction_unique_of_basicInverseLaw {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt)
    (f : SelectedSpectralDomain P → SpectralView Tgt)
    (hf : HasSelectedSpectralBasicInverseLaw P f) :
    f = selectedSpectralAction P :=
  funext fun p => SpectralView.ext <| PositiveSpectrum.ext fun U =>
    Bool.eq_iff_iff.2 (Set.ext_iff.1 (hf U) p)

theorem orderedPatchAction_unique_of_positiveInverseLaw {Src : Type uL₀} {Tgt : Type uL₁}
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Tgt)
    (f : OrderedPatchDomain P → PatchView Tgt)
    (hf : HasOrderedPatchPositiveInverseLaw P f) :
    f = orderedPatchAction P :=
  funext fun p => PatchView.ext <| PositiveSpectrum.ext fun U =>
    Bool.eq_iff_iff.2 (Set.ext_iff.1 (hf U) p)

end VerificationKernel.Mechanics.Topology
