import VerificationKernel.Mechanics.Topology.DistributiveAvailability.FinitePromotion

/-!
# Distributive Availability — RelativePullbacks

Domain-relative bounded-lattice pullbacks and native proof-indexed admitted maps.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uL₀ uL₁ uL₂

namespace VerificationKernel.Mechanics.Topology

/-! ## Domain-relative bounded-lattice pullbacks -/

/-- A formed complement-free partial pullback.  Its codomain is the lower
interval below the selected source domain, so preservation of relative top
means exactly `pull ⊤ = domain`. -/
structure RelativeAvailabilityPullback (Src : Type uL₀) (Tgt : Type uL₁)
    [DistribLattice Src] [BoundedOrder Src] [DistribLattice Tgt] [BoundedOrder Tgt] where
  domain : Src
  pull : BoundedLatticeHom Tgt (Set.Iic domain)

namespace RelativeAvailabilityPullback

variable {Src : Type uL₀} {Mid : Type uL₁} {Tgt : Type uL₂}
  [DistribLattice Src] [BoundedOrder Src]
  [DistribLattice Mid] [BoundedOrder Mid]
  [DistribLattice Tgt] [BoundedOrder Tgt]

instance instFunLike : FunLike (RelativeAvailabilityPullback Src Tgt) Tgt Src where
  coe P U := (P.pull U).1
  coe_injective P Q h := by
    cases P with | mk PD PP =>
    cases Q with | mk QD QP =>
    have hDom : PD = QD := by simpa using congrFun h (⊤ : Tgt)
    subst hDom
    congr
    exact BoundedLatticeHom.ext fun U => Subtype.ext (congrFun h U)

@[simp] theorem apply_bot (P : RelativeAvailabilityPullback Src Tgt) :
    P (⊥ : Tgt) = (⊥ : Src) :=
  congrArg Subtype.val P.pull.map_bot'

@[simp] theorem apply_top (P : RelativeAvailabilityPullback Src Tgt) :
    P (⊤ : Tgt) = P.domain :=
  congrArg Subtype.val P.pull.map_top'

@[simp] theorem apply_inf (P : RelativeAvailabilityPullback Src Tgt) (U V : Tgt) :
    P (U ⊓ V) = P U ⊓ P V :=
  congrArg Subtype.val (P.pull.map_inf' U V)

@[simp] theorem apply_sup (P : RelativeAvailabilityPullback Src Tgt) (U V : Tgt) :
    P (U ⊔ V) = P U ⊔ P V :=
  congrArg Subtype.val (P.pull.map_sup' U V)

theorem apply_le_domain (P : RelativeAvailabilityPullback Src Tgt) (U : Tgt) :
    P U ≤ P.domain :=
  (P.pull U).2

theorem monotone (P : RelativeAvailabilityPullback Src Tgt) : Monotone P := by
  intro U V hUV
  have h := P.apply_inf U V
  rw [inf_eq_left.2 hUV] at h
  exact inf_eq_left.1 h.symm

/-- Restrict a relative pullback below a selected target element.  This is
the load-bearing compositor: plain composition through subtype value would
forget relative top. -/
def pullbackBelow (P : RelativeAvailabilityPullback Src Mid) (E : Mid) :
    BoundedLatticeHom (Set.Iic E) (Set.Iic (P E)) where
  toFun U := ⟨P U.1, P.monotone U.2⟩
  map_bot' := Subtype.ext P.apply_bot
  map_top' := Subtype.ext rfl
  map_sup' U V := Subtype.ext (P.apply_sup U.1 V.1)
  map_inf' U V := Subtype.ext (P.apply_inf U.1 V.1)

@[simp] theorem pullbackBelow_apply (P : RelativeAvailabilityPullback Src Mid)
    (E : Mid) (U : Set.Iic E) :
    (P.pullbackBelow E U).1 = P U.1 := rfl

/-- Full-domain identity partial pullback. -/
def id (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    RelativeAvailabilityPullback L L where
  domain := ⊤
  pull :=
    { toFun := fun U => ⟨U, le_top⟩
      map_bot' := rfl
      map_top' := rfl
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl }

@[simp] theorem id_domain (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    (id L).domain = ⊤ := rfl

@[simp] theorem id_apply (L : Type uL₀) [DistribLattice L] [BoundedOrder L] (U : L) :
    id L U = U := rfl

/-- Exact composite domain and pullback. -/
def comp (P : RelativeAvailabilityPullback Src Mid) (Q : RelativeAvailabilityPullback Mid Tgt) :
    RelativeAvailabilityPullback Src Tgt where
  domain := P Q.domain
  pull := (P.pullbackBelow Q.domain).comp Q.pull

@[simp] theorem comp_domain (P : RelativeAvailabilityPullback Src Mid)
    (Q : RelativeAvailabilityPullback Mid Tgt) :
    (P.comp Q).domain = P Q.domain := rfl

@[simp] theorem comp_apply (P : RelativeAvailabilityPullback Src Mid)
    (Q : RelativeAvailabilityPullback Mid Tgt) (U : Tgt) :
    P.comp Q U = P (Q U) := rfl

@[simp] theorem comp_bot (P : RelativeAvailabilityPullback Src Mid)
    (Q : RelativeAvailabilityPullback Mid Tgt) :
    P.comp Q (⊥ : Tgt) = ⊥ := by simp

@[simp] theorem comp_top (P : RelativeAvailabilityPullback Src Mid)
    (Q : RelativeAvailabilityPullback Mid Tgt) :
    P.comp Q (⊤ : Tgt) = P Q.domain := by simp

end RelativeAvailabilityPullback

/-! ## Native proof-indexed admitted maps -/

/-- A native partial map realizing a declared relative availability
pullback.  The map consumes an actual domain-subtype proof. -/
structure AdmittedAvailabilityMap {X : Type uX} {Y : Type uY}
    (Src : ConcreteAvailabilityLattice X) (Tgt : ConcreteAvailabilityLattice Y)
    (P : RelativeAvailabilityPullback Src Tgt) where
  map : {x : X // x ∈ ((P.domain : Src) : Set X)} → Y
  pull_exact :
    ∀ (U : Tgt) (x : X) (hx : x ∈ ((P.domain : Src) : Set X)),
      x ∈ ((P U : Src) : Set X) ↔ map ⟨x, hx⟩ ∈ (U : Set Y)

namespace AdmittedAvailabilityMap

variable {X : Type uX} {Y : Type uY} {Z : Type uZ}
  {Src : ConcreteAvailabilityLattice X} {Mid : ConcreteAvailabilityLattice Y}
  {Tgt : ConcreteAvailabilityLattice Z}
  {P : RelativeAvailabilityPullback Src Mid} {Q : RelativeAvailabilityPullback Mid Tgt}
  (A : AdmittedAvailabilityMap Src Mid P)

set_option linter.unusedVariables false in
abbrev Domain (A : AdmittedAvailabilityMap Src Mid P) :=
  {x : X // x ∈ ((P.domain : Src) : Set X)}

/-- Native composition uses the actual composite-domain proof to obtain both
stage proofs; it chooses no witness. -/
def comp (B : AdmittedAvailabilityMap Mid Tgt Q) :
    AdmittedAvailabilityMap Src Tgt (P.comp Q) where
  map x :=
    let hx₁ : x.1 ∈ ((P.domain : Src) : Set X) := P.apply_le_domain Q.domain x.2
    B.map ⟨A.map ⟨x.1, hx₁⟩, (A.pull_exact Q.domain x.1 hx₁).1 x.2⟩
  pull_exact U x hx :=
    let hx₁ : x ∈ ((P.domain : Src) : Set X) := P.apply_le_domain Q.domain hx
    (A.pull_exact (Q U) x hx₁).trans
      (B.pull_exact U (A.map ⟨x, hx₁⟩) ((A.pull_exact Q.domain x hx₁).1 hx))

end AdmittedAvailabilityMap

end VerificationKernel.Mechanics.Topology
