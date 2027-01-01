import VerificationKernel.Mechanics.Topology.DistributiveAvailability.PatchActions

/-!
# Distributive Availability — AgreementAndComposition

Native agreement, identity maps, and exact staged composition.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uL₀ uL₁ uL₂

namespace VerificationKernel.Mechanics.Topology

/-! ## Native agreement -/

namespace AdmittedAvailabilityMap

variable {X : Type uX} {Y : Type uY}
  {Src : ConcreteAvailabilityLattice X} {Tgt : ConcreteAvailabilityLattice Y}
  {P : RelativeAvailabilityPullback Src Tgt} (A : AdmittedAvailabilityMap Src Tgt P)

/-- A native admitted point as a point of the exact formal spectrum domain. -/
noncomputable def spectrumDomainPoint (x : A.Domain) : SpectrumDomain P :=
  ⟨positiveEvaluation Src x.1, (positiveEvaluation_true_iff Src x.1 P.domain).2 x.2⟩

theorem spectrumMap_agrees_native (x : A.Domain) :
    spectrumMap P (A.spectrumDomainPoint x) = positiveEvaluation Tgt (A.map x) :=
  PositiveSpectrum.ext fun U => Bool.eq_iff_iff.2 <|
    (positiveEvaluation_true_iff Src x.1 (P U)).trans <|
      (A.pull_exact U x.1 x.2).trans (positiveEvaluation_true_iff Tgt (A.map x) U).symm

noncomputable def selectedSpectralDomainPoint (x : A.Domain) : SelectedSpectralDomain P :=
  ⟨spectralEvaluation Src x.1, (positiveEvaluation_true_iff Src x.1 P.domain).2 x.2⟩

noncomputable def orderedPatchDomainPoint (x : A.Domain) : OrderedPatchDomain P :=
  ⟨patchEvaluation Src x.1, (positiveEvaluation_true_iff Src x.1 P.domain).2 x.2⟩

theorem selectedSpectralAction_agrees_native (x : A.Domain) :
    selectedSpectralAction P (A.selectedSpectralDomainPoint x) =
      spectralEvaluation Tgt (A.map x) :=
  SpectralView.ext (A.spectrumMap_agrees_native x)

theorem orderedPatchAction_agrees_native (x : A.Domain) :
    orderedPatchAction P (A.orderedPatchDomainPoint x) = patchEvaluation Tgt (A.map x) :=
  PatchView.ext (A.spectrumMap_agrees_native x)

end AdmittedAvailabilityMap

/-! ## Identity and exact staged composition -/

def spectrumIdentityDomainEquiv (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    SpectrumDomain (RelativeAvailabilityPullback.id L) ≃ PositiveSpectrum L where
  toFun p := p.1
  invFun p := ⟨p, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem spectrumIdentityAction (L : Type uL₀) [DistribLattice L] [BoundedOrder L]
    (p : SpectrumDomain (RelativeAvailabilityPullback.id L)) :
    spectrumMap (RelativeAvailabilityPullback.id L) p = spectrumIdentityDomainEquiv L p :=
  PositiveSpectrum.ext fun _ => rfl

def selectedSpectralIdentityDomainEquiv (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    SelectedSpectralDomain (RelativeAvailabilityPullback.id L) ≃ SpectralView L where
  toFun p := p.1
  invFun p := ⟨p, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

def orderedPatchIdentityDomainEquiv (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    OrderedPatchDomain (RelativeAvailabilityPullback.id L) ≃ PatchView L where
  toFun p := p.1
  invFun p := ⟨p, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem selectedSpectralIdentityAction (L : Type uL₀) [DistribLattice L] [BoundedOrder L]
    (p : SelectedSpectralDomain (RelativeAvailabilityPullback.id L)) :
    selectedSpectralAction (RelativeAvailabilityPullback.id L) p =
      selectedSpectralIdentityDomainEquiv L p :=
  SpectralView.ext <| PositiveSpectrum.ext fun _ => rfl

theorem orderedPatchIdentityAction (L : Type uL₀) [DistribLattice L] [BoundedOrder L]
    (p : OrderedPatchDomain (RelativeAvailabilityPullback.id L)) :
    orderedPatchAction (RelativeAvailabilityPullback.id L) p =
      orderedPatchIdentityDomainEquiv L p :=
  PatchView.ext <| PositiveSpectrum.ext fun _ => rfl

abbrev StagedSpectrumDomain {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
    [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid]
    [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt) :=
  {p : SpectrumDomain P // spectrumMap P p Q.domain = true}

def spectrumCompositeDomainEquiv {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
    [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid]
    [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt) :
    SpectrumDomain (P.comp Q) ≃ StagedSpectrumDomain P Q where
  toFun p := ⟨⟨p.1, p.1.true_mono (P.apply_le_domain Q.domain) p.2⟩, p.2⟩
  invFun p := ⟨p.1.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def stagedSpectrumAction {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
    [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid]
    [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt) :
    StagedSpectrumDomain P Q → PositiveSpectrum Tgt :=
  fun p => spectrumMap Q ⟨spectrumMap P p.1, p.2⟩

theorem spectrumCompositeAction {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
    [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid]
    [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt)
    (p : SpectrumDomain (P.comp Q)) :
    spectrumMap (P.comp Q) p = stagedSpectrumAction P Q (spectrumCompositeDomainEquiv P Q p) :=
  PositiveSpectrum.ext fun _ => rfl

theorem stagedSpectrumAction_preimage_positiveBasic {Src : Type uL₀} {Mid : Type uL₁}
    {Tgt : Type uL₂} [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt)
    (U : Tgt) :
    stagedSpectrumAction P Q ⁻¹' positiveBasic U =
      (fun p : StagedSpectrumDomain P Q => p.1.1) ⁻¹' positiveBasic (P (Q U)) := rfl

abbrev StagedSelectedSpectralDomain {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
    [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid]
    [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt) :=
  {p : SelectedSpectralDomain P // (selectedSpectralAction P p).point Q.domain = true}

def selectedSpectralCompositeDomainEquiv {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
    [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid]
    [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt) :
    SelectedSpectralDomain (P.comp Q) ≃ StagedSelectedSpectralDomain P Q where
  toFun p := ⟨⟨p.1, p.1.point.true_mono (P.apply_le_domain Q.domain) p.2⟩, p.2⟩
  invFun p := ⟨p.1.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def stagedSelectedSpectralAction {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
    [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid]
    [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt) :
    StagedSelectedSpectralDomain P Q → SpectralView Tgt :=
  fun p => selectedSpectralAction Q ⟨selectedSpectralAction P p.1, p.2⟩

theorem selectedSpectralCompositeAction {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
    [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid]
    [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt)
    (p : SelectedSpectralDomain (P.comp Q)) :
    selectedSpectralAction (P.comp Q) p =
      stagedSelectedSpectralAction P Q (selectedSpectralCompositeDomainEquiv P Q p) :=
  SpectralView.ext <| PositiveSpectrum.ext fun _ => rfl

theorem stagedSelectedSpectralAction_preimage_basic {Src : Type uL₀} {Mid : Type uL₁}
    {Tgt : Type uL₂} [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt)
    (U : Tgt) :
    stagedSelectedSpectralAction P Q ⁻¹' spectralBasic U =
      (fun p : StagedSelectedSpectralDomain P Q => p.1.1) ⁻¹' spectralBasic (P (Q U)) := rfl

abbrev StagedOrderedPatchDomain {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
    [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid]
    [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt) :=
  {p : OrderedPatchDomain P // (orderedPatchAction P p).point Q.domain = true}

def orderedPatchCompositeDomainEquiv {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
    [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid]
    [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt) :
    OrderedPatchDomain (P.comp Q) ≃ StagedOrderedPatchDomain P Q where
  toFun p := ⟨⟨p.1, p.1.point.true_mono (P.apply_le_domain Q.domain) p.2⟩, p.2⟩
  invFun p := ⟨p.1.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def stagedOrderedPatchAction {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
    [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid]
    [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt) :
    StagedOrderedPatchDomain P Q → PatchView Tgt :=
  fun p => orderedPatchAction Q ⟨orderedPatchAction P p.1, p.2⟩

theorem orderedPatchCompositeAction {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
    [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid]
    [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt)
    (p : OrderedPatchDomain (P.comp Q)) :
    orderedPatchAction (P.comp Q) p =
      stagedOrderedPatchAction P Q (orderedPatchCompositeDomainEquiv P Q p) :=
  PatchView.ext <| PositiveSpectrum.ext fun _ => rfl

theorem stagedOrderedPatchAction_preimage_positiveBasic {Src : Type uL₀} {Mid : Type uL₁}
    {Tgt : Type uL₂} [DistribLattice Src] [BoundedOrder Src]
    [DistribLattice Mid] [BoundedOrder Mid] [DistribLattice Tgt] [BoundedOrder Tgt]
    (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt)
    (U : Tgt) :
    stagedOrderedPatchAction P Q ⁻¹' patchPositiveBasic U =
      (fun p : StagedOrderedPatchDomain P Q => p.1.1) ⁻¹' patchPositiveBasic (P (Q U)) := rfl

end VerificationKernel.Mechanics.Topology
