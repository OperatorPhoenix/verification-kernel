import VerificationKernel.Mechanics.Topology.BooleanGuardStone.GuardQuotientAndPowerset

/-!
# Boolean Guard Stone — PartialPullbacksAndDescent

Bottom-preserving partial Boolean pullbacks, native admitted maps, and quotient descent.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uB₀ uB₁ uB₂

namespace VerificationKernel.Mechanics.Topology

/-! ## Bottom-preserving partial Boolean pullbacks -/

/-- A partial Boolean pullback preserves finite meets and joins and preserves
bottom.  It need not preserve top; the image of top is its derived admitted
domain. -/
structure PartialBooleanPullback (Src : Type uB₀) (Tgt : Type uB₁)
    [BooleanAlgebra Src] [BooleanAlgebra Tgt] where
  toLatticeHom : LatticeHom Tgt Src
  map_bot' : toLatticeHom ⊥ = ⊥

namespace PartialBooleanPullback

variable {Src : Type uB₀} {Mid : Type uB₁} {Tgt : Type uB₂}
  [BooleanAlgebra Src] [BooleanAlgebra Mid] [BooleanAlgebra Tgt]

instance : FunLike (PartialBooleanPullback Src Tgt) Tgt Src where
  coe P := P.toLatticeHom
  coe_injective P Q h := by cases P; cases Q; simp_all

@[simp] theorem map_inf (P : PartialBooleanPullback Src Tgt) (U V : Tgt) :
    P (U ⊓ V) = P U ⊓ P V := P.toLatticeHom.map_inf' U V

@[simp] theorem map_sup (P : PartialBooleanPullback Src Tgt) (U V : Tgt) :
    P (U ⊔ V) = P U ⊔ P V := P.toLatticeHom.map_sup' U V

@[simp] theorem map_bot (P : PartialBooleanPullback Src Tgt) : P ⊥ = ⊥ := P.map_bot'

/-- The admitted domain is derived from the pullback of target top. -/
def domain (P : PartialBooleanPullback Src Tgt) : Src := P ⊤

theorem monotone (P : PartialBooleanPullback Src Tgt) : Monotone P := fun U V hUV => by
  calc P U ≤ P U ⊔ P V := le_sup_left
    _ = P (U ⊔ V) := (P.map_sup U V).symm
    _ = P V := congrArg P (sup_eq_right.mpr hUV)

/-- Exact relative-complement law. -/
theorem map_compl (P : PartialBooleanPullback Src Tgt) (U : Tgt) :
    P Uᶜ = P.domain ⊓ (P U)ᶜ := by
  have hd : Disjoint (P U) (P Uᶜ) := by
    rw [disjoint_iff, ← P.map_inf, inf_compl_eq_bot, P.map_bot]
  have hc : P U ⊔ P Uᶜ = P.domain := by rw [← P.map_sup, sup_compl_eq_top]; rfl
  exact (hd.sdiff_eq_of_sup_eq hc).symm.trans sdiff_eq

/-- Identity partial pullback. -/
def id (B : Type uB₀) [BooleanAlgebra B] : PartialBooleanPullback B B where
  toLatticeHom := LatticeHom.id B
  map_bot' := rfl

@[simp] theorem id_apply (B : Type uB₀) [BooleanAlgebra B] (U : B) : id B U = U := rfl

@[simp] theorem id_domain (B : Type uB₀) [BooleanAlgebra B] : (id B).domain = ⊤ := rfl

/-- Contravariant composition of partial pullbacks. -/
def comp (P : PartialBooleanPullback Src Mid) (Q : PartialBooleanPullback Mid Tgt) :
    PartialBooleanPullback Src Tgt where
  toLatticeHom := P.toLatticeHom.comp Q.toLatticeHom
  map_bot' := by change P (Q ⊥) = ⊥; rw [Q.map_bot, P.map_bot]

@[simp] theorem comp_apply (P : PartialBooleanPullback Src Mid)
    (Q : PartialBooleanPullback Mid Tgt) (U : Tgt) :
    P.comp Q U = P (Q U) := rfl

@[simp] theorem comp_domain (P : PartialBooleanPullback Src Mid)
    (Q : PartialBooleanPullback Mid Tgt) :
    (P.comp Q).domain = P Q.domain := rfl

/-- The exact composite domain is also the intersection of the first domain
with the pullback of the second. -/
theorem comp_domain_eq_inf (P : PartialBooleanPullback Src Mid)
    (Q : PartialBooleanPullback Mid Tgt) :
    (P.comp Q).domain = P.domain ⊓ P Q.domain :=
  le_antisymm (le_inf (P.monotone le_top) le_rfl) inf_le_right

end PartialBooleanPullback

/-! ## Native admitted maps and quotient descent -/

/-- A native realized operation is defined only on its actual admitted-domain
subtype.  Its selected preimages agree pointwise with the abstract pullback. -/
structure AdmittedGuardMap {X : Type uX} {Y : Type uY}
    (Bsrc : ConcreteGuardAlgebra X) (Btgt : ConcreteGuardAlgebra Y)
    (P : PartialBooleanPullback Bsrc Btgt) where
  map : {x : X // x ∈ ((P.domain : Bsrc) : Set X)} → Y
  pull_exact :
    ∀ (U : Btgt) (x : X) (hx : x ∈ ((P.domain : Bsrc) : Set X)),
      x ∈ ((P U : Bsrc) : Set X) ↔ map ⟨x, hx⟩ ∈ (U : Set Y)

namespace AdmittedGuardMap

variable {X : Type uX} {Y : Type uY} {Z : Type uZ}
  {Bsrc : ConcreteGuardAlgebra X} {Bmid : ConcreteGuardAlgebra Y} {Btgt : ConcreteGuardAlgebra Z}
  {P : PartialBooleanPullback Bsrc Bmid} {Q : PartialBooleanPullback Bmid Btgt}
  (A : AdmittedGuardMap Bsrc Bmid P)

set_option linter.unusedVariables false in
/-- Actual admitted-domain subtype. -/
abbrev Domain (A : AdmittedGuardMap Bsrc Bmid P) :=
  {x : X // x ∈ ((P.domain : Bsrc) : Set X)}

/-- The derived domain is guard saturated. -/
theorem domain_saturated :
    VerificationKernel.Mechanics.Core.DeterministicSystem.Saturated (guardSetoid Bsrc)
      (fun x => x ∈ ((P.domain : Bsrc) : Set X)) :=
  guard_saturated Bsrc P.domain

/-- Exact F1 pullback-of-quotient-image equation for the admitted domain. -/
theorem domain_quotient_image_pullback (x : X) :
    x ∈ ((P.domain : Bsrc) : Set X) ↔
      ∃ y : X, y ∈ ((P.domain : Bsrc) : Set X) ∧
        guardQuotientMap Bsrc y = guardQuotientMap Bsrc x :=
  guard_quotient_image_pullback Bsrc P.domain x

/-- Guard equivalence restricted to the actual domain. -/
def restrictedSetoid (A : AdmittedGuardMap Bsrc Bmid P) : Setoid A.Domain where
  r x y := GuardRel Bsrc x.1 y.1
  iseqv :=
    ⟨fun _ => guardRel_refl Bsrc _,
     fun h => guardRel_symm Bsrc h,
     fun hxy hyz => guardRel_trans Bsrc hxy hyz⟩

/-- Representative-free restricted-domain guard quotient. -/
abbrev RestrictedGuardQuotient (A : AdmittedGuardMap Bsrc Bmid P) :=
  Quotient A.restrictedSetoid

/-- The restricted quotient injects into the full source quotient because the
domain is saturated. -/
def restrictedQuotientEmbedding : A.RestrictedGuardQuotient ↪ GuardQuotient Bsrc where
  toFun := Quotient.lift (fun x => guardQuotientMap Bsrc x.1) (fun _ _ h => Quotient.sound h)
  inj' := fun q r h => by
    induction q using Quotient.inductionOn with
    | _ x => induction r using Quotient.inductionOn with
      | _ y =>
        change guardQuotientMap Bsrc x.1 = guardQuotientMap Bsrc y.1 at h
        have rel : GuardRel Bsrc x.1 y.1 := Quotient.exact h
        exact Quotient.sound rel

/-- The native operation preserves target guard profiles on source guard
classes. -/
theorem map_guardRel (x y : A.Domain) (hxy : GuardRel Bsrc x.1 y.1) :
    GuardRel Bmid (A.map x) (A.map y) :=
  fun U => (A.pull_exact U x.1 x.2).symm.trans ((hxy (P U)).trans (A.pull_exact U y.1 y.2))

/-- Descended deterministic transition on the restricted guard quotient. -/
def descendedTransition : A.RestrictedGuardQuotient → GuardQuotient Bmid :=
  Quotient.map (fun x => A.map x) (fun _ _ h => A.map_guardRel _ _ h)

@[simp] theorem descendedTransition_mk (x : A.Domain) :
    A.descendedTransition (Quotient.mk A.restrictedSetoid x) = guardQuotientMap Bmid (A.map x) :=
  rfl

/-- Native composition never chooses a domain witness: the composite-domain
hypothesis supplies both required subtype proofs. -/
def comp (B : AdmittedGuardMap Bmid Btgt Q) :
    AdmittedGuardMap Bsrc Btgt (P.comp Q) where
  map x :=
    let hx₁ : x.1 ∈ ((P.domain : Bsrc) : Set X) := P.monotone le_top x.2
    B.map ⟨A.map ⟨x.1, hx₁⟩, (A.pull_exact Q.domain x.1 hx₁).1 x.2⟩
  pull_exact U x hx :=
    let hx₁ : x ∈ ((P.domain : Bsrc) : Set X) := P.monotone le_top hx
    (A.pull_exact (Q U) x hx₁).trans
      (B.pull_exact U (A.map ⟨x, hx₁⟩) ((A.pull_exact Q.domain x hx₁).1 hx))

end AdmittedGuardMap

end VerificationKernel.Mechanics.Topology
