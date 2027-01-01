import VerificationKernel.Mechanics.Topology.BooleanGuardStone.StoneSpectrumAndAction

/-!
# Boolean Guard Stone — FiniteAtomsAndComposition

Finite atom automaton, realized-domain dense extension uniqueness,
formed empty domains, and identity/composition with explicit domain equivalences.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uB₀ uB₁ uB₂

namespace VerificationKernel.Mechanics.Topology

/-! ## Finite atom automaton -/

/-- Two points of one concrete Boolean atom have the same complete guard
profile. -/
theorem guardRel_of_mem_atom {X : Type uX} {B : ConcreteGuardAlgebra X} {A : B}
    (hA : IsAtom A) {x y : X} (hx : x ∈ (A : Set X)) (hy : y ∈ (A : Set X)) :
    GuardRel B x y := fun U => by
  rcases hA.le_iff.mp (inf_le_left (a := A) (b := U)) with hbot | hall
  · have hd : Disjoint A U := disjoint_iff.mpr hbot
    exact ⟨fun hxU => (hd.le_bot ⟨hx, hxU⟩).elim, fun hyU => (hd.le_bot ⟨hy, hyU⟩).elim⟩
  · have hle : A ≤ U := inf_eq_left.mp hall
    exact ⟨fun _ => hle hy, fun _ => hle hx⟩

/-- An atom is either disjoint from a guard domain or wholly admitted. -/
theorem atom_disjoint_or_le {B : Type uB₀} [BooleanAlgebra B] (A D : B) (hA : IsAtom A) :
    Disjoint A D ∨ A ≤ D :=
  (hA.le_iff.mp (inf_le_left (a := A) (b := D))).imp disjoint_iff.mpr inf_eq_left.mp

/-- Two concrete atoms containing one common point are equal. -/
theorem atoms_eq_of_common_point {X : Type uX} {B : ConcreteGuardAlgebra X} {A T : B}
    (hA : IsAtom A) (hT : IsAtom T) {x : X} (hxA : x ∈ (A : Set X)) (hxT : x ∈ (T : Set X)) :
    A = T := by
  have hNe : A ⊓ T ≠ ⊥ := fun hEq => by
    have : x ∈ ((⊥ : B) : Set X) := hEq ▸ ⟨hxA, hxT⟩
    simp at this
  exact ((hA.ne_bot_iff_eq inf_le_left).1 hNe).symm.trans ((hT.ne_bot_iff_eq inf_le_right).1 hNe)

namespace AdmittedGuardMap

variable {X : Type uX} {Y : Type uY}
  {Bsrc : ConcreteGuardAlgebra X} {Btgt : ConcreteGuardAlgebra Y}
  {P : PartialBooleanPullback Bsrc Btgt} (A : AdmittedGuardMap Bsrc Btgt P)

/-- A source atom is either wholly outside or wholly inside the derived
admitted domain. -/
theorem atom_domain_dichotomy (S : Bsrc) (hS : IsAtom S) :
    Disjoint S P.domain ∨ S ≤ P.domain :=
  atom_disjoint_or_le S P.domain hS

/-- An admitted source atom maps wholly into a unique target atom.  The
existence proof classically extracts one point from the nonempty source atom;
uniqueness makes the resulting transition independent of that extraction. -/
theorem existsUnique_targetAtom [Finite Bsrc] [Finite Btgt] (S : Bsrc) (hS : IsAtom S)
    (admitted : S ≤ P.domain) :
    ∃! T : Btgt,
      IsAtom T ∧ ∀ (x : X) (hxS : x ∈ (S : Set X)), A.map ⟨x, admitted hxS⟩ ∈ (T : Set Y) := by
  classical
  have hNe : (S : Set X).Nonempty := by
    by_contra hE; exact hS.ne_bot (Subtype.ext (not_nonempty_iff_eq_empty.mp hE))
  obtain ⟨x₀, hx₀⟩ := hNe
  let q : GuardQuotient Btgt := guardQuotientMap Btgt (A.map ⟨x₀, admitted hx₀⟩)
  refine ⟨classCell Btgt q, ⟨classCell_isAtom Btgt q, fun x hxS =>
    (mem_classCell_iff Btgt q _).2 (Quotient.sound
      (A.map_guardRel ⟨x, admitted hxS⟩ ⟨x₀, admitted hx₀⟩ (guardRel_of_mem_atom hS hxS hx₀)))⟩, ?_⟩
  rintro T ⟨hTAtom, mapsToT⟩
  exact (atoms_eq_of_common_point (classCell_isAtom Btgt q) hTAtom
    ((mem_classCell_iff Btgt q _).2 rfl) (mapsToT x₀ hx₀)).symm

set_option linter.unusedVariables false in
/-- Finite admitted source atoms. -/
abbrev AdmittedAtom (A : AdmittedGuardMap Bsrc Btgt P) [Finite Bsrc] :=
  {S : {U : Bsrc // IsAtom U} // S.1 ≤ P.domain}

/-- Finite deterministic atom transition.  Its graph is characterized by the
unique target-atom theorem, not by the point used in its classical package. -/
noncomputable def atomTransition [Finite Bsrc] [Finite Btgt] :
    A.AdmittedAtom → {T : Btgt // IsAtom T} :=
  fun S =>
    ⟨Classical.choose (A.existsUnique_targetAtom S.1.1 S.1.2 S.2),
     (Classical.choose_spec (A.existsUnique_targetAtom S.1.1 S.1.2 S.2)).1.1⟩

theorem atomTransition_maps [Finite Bsrc] [Finite Btgt] (S : A.AdmittedAtom) (x : X)
    (hxS : x ∈ (S.1.1 : Set X)) :
    A.map ⟨x, S.2 hxS⟩ ∈ ((A.atomTransition S).1 : Set Y) :=
  (Classical.choose_spec (A.existsUnique_targetAtom S.1.1 S.1.2 S.2)).1.2 x hxS

theorem atomTransition_unique [Finite Bsrc] [Finite Btgt] (S : A.AdmittedAtom)
    (T : Btgt) (hT : IsAtom T)
    (maps : ∀ (x : X) (hxS : x ∈ (S.1.1 : Set X)), A.map ⟨x, S.2 hxS⟩ ∈ (T : Set Y)) :
    T = (A.atomTransition S).1 :=
  (Classical.choose_spec (A.existsUnique_targetAtom S.1.1 S.1.2 S.2)).2 T ⟨hT, maps⟩

end AdmittedGuardMap

/-! ## Realized-domain agreement and dense extension uniqueness -/

namespace AdmittedGuardMap

variable {X : Type uX} {Y : Type uY}
  {Bsrc : ConcreteGuardAlgebra X} {Btgt : ConcreteGuardAlgebra Y}
  {P : PartialBooleanPullback Bsrc Btgt} (A : AdmittedGuardMap Bsrc Btgt P)

/-- Concrete evaluation of an actually admitted point, now landing in the
exact Stone-domain subtype. -/
noncomputable def domainStoneEvaluation : A.Domain → StoneDomain P :=
  fun x => ⟨stoneEvaluation Bsrc x.1, (stoneEvaluation_apply_true_iff Bsrc x.1 P.domain).2 x.2⟩

@[simp] theorem domainStoneEvaluation_val (x : A.Domain) :
    (A.domainStoneEvaluation x).1 = stoneEvaluation Bsrc x.1 := rfl

/-- The abstract Stone action agrees pointwise with every supplied native
admitted operation. -/
theorem stoneMap_domainStoneEvaluation (x : A.Domain) :
    stoneMap P (A.domainStoneEvaluation x) = stoneEvaluation Btgt (A.map x) :=
  BoundedLatticeHom.ext fun U => Bool.eq_iff_iff.mpr <|
    (stoneEvaluation_apply_true_iff Bsrc x.1 (P U)).trans <|
      (A.pull_exact U x.1 x.2).trans (stoneEvaluation_apply_true_iff Btgt (A.map x) U).symm

/-- Actually admitted evaluations are dense in the clopen Stone domain.
The only classical step extracts a carrier point from a nonempty concrete
guard intersection. -/
theorem domainStoneEvaluation_dense : Dense (Set.range A.domainStoneEvaluation) := by
  classical
  rw [(stoneDomainBasic_isBasis P).dense_iff]
  rintro _ ⟨U, rfl⟩ ⟨p, hpU⟩
  have hBoth : p.1 (P.domain ⊓ U) = true := by
    rw [map_inf, p.2, show p.1 U = true from hpU]; rfl
  obtain ⟨x, hx⟩ := guard_nonempty_of_stone_true Bsrc p.1 (P.domain ⊓ U) hBoth
  exact ⟨A.domainStoneEvaluation ⟨x, hx.1⟩,
    (stoneEvaluation_apply_true_iff Bsrc x U).2 hx.2, ⟨x, hx.1⟩, rfl⟩

theorem domainStoneEvaluation_denseRange : DenseRange A.domainStoneEvaluation :=
  A.domainStoneEvaluation_dense

/-- A continuous extension agreeing with the native realized operation on
the dense actual domain is the canonical Stone action. -/
theorem stoneMap_unique_continuousExtension (f : StoneDomain P → StoneSpectrum Btgt)
    (continuous_f : Continuous f)
    (realized_agreement : ∀ x : A.Domain,
      f (A.domainStoneEvaluation x) = stoneEvaluation Btgt (A.map x)) :
    f = stoneMap P :=
  Continuous.ext_on A.domainStoneEvaluation_dense continuous_f (stoneMap_continuous P) <| by
    rintro _ ⟨x, rfl⟩
    exact (realized_agreement x).trans (A.stoneMap_domainStoneEvaluation x).symm

end AdmittedGuardMap

/-! ## Formed empty domains -/

/-- A formed pullback whose derived domain is bottom has an empty Stone
domain.  This is an exact formed empty object, not missing data. -/
theorem stoneDomain_isEmpty_of_domain_eq_bot {Src : Type uB₀} {Tgt : Type uB₁}
    [BooleanAlgebra Src] [BooleanAlgebra Tgt]
    (P : PartialBooleanPullback Src Tgt) (emptyDomain : P.domain = ⊥) :
    IsEmpty (StoneDomain P) :=
  ⟨fun ⟨_, hp⟩ => by rw [emptyDomain] at hp; simp at hp⟩

/-- On a formed empty domain, every candidate function is the unique empty
map and therefore equals the canonical Stone action. -/
theorem stoneMap_unique_of_domain_eq_bot {Src : Type uB₀} {Tgt : Type uB₁}
    [BooleanAlgebra Src] [BooleanAlgebra Tgt]
    (P : PartialBooleanPullback Src Tgt) (emptyDomain : P.domain = ⊥)
    (f : StoneDomain P → StoneSpectrum Tgt) :
    f = stoneMap P :=
  funext fun p => False.elim ((stoneDomain_isEmpty_of_domain_eq_bot P emptyDomain).false p)

/-! ## Identity and composition with explicit domain equivalences -/

/-- The Stone domain of the identity pullback is canonically equivalent to
the whole Stone spectrum. -/
def stoneIdentityDomainEquiv (B : Type uB₀) [BooleanAlgebra B] :
    StoneDomain (PartialBooleanPullback.id B) ≃ StoneSpectrum B where
  toFun p := p.1
  invFun p := ⟨p, p.map_top'⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- The identity Stone action is literal identity after transporting through
the canonical full-domain equivalence. -/
theorem stoneMap_id (B : Type uB₀) [BooleanAlgebra B] (p : StoneSpectrum B) :
    stoneMap (PartialBooleanPullback.id B) ((stoneIdentityDomainEquiv B).symm p) = p :=
  BoundedLatticeHom.ext fun _ => rfl

/-- Nested domain on which first `P`, then `Q`, is defined. -/
abbrev NestedStoneDomain {B₀ : Type uB₀} {B₁ : Type uB₁} {B₂ : Type uB₂}
    [BooleanAlgebra B₀] [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (P : PartialBooleanPullback B₀ B₁) (Q : PartialBooleanPullback B₁ B₂) :=
  {p : StoneDomain P // stoneMap P p Q.domain = true}

/-- A nested-domain point regarded as an actual domain point for the second
Stone action. -/
def nestedSecondDomainPoint {B₀ : Type uB₀} {B₁ : Type uB₁} {B₂ : Type uB₂}
    [BooleanAlgebra B₀] [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {P : PartialBooleanPullback B₀ B₁} {Q : PartialBooleanPullback B₁ B₂}
    (p : NestedStoneDomain P Q) : StoneDomain Q :=
  ⟨stoneMap P p.1, p.2⟩

/-- The composite Stone domain is canonically equivalent to the nested
admitted domain.  It is not definitionally identified with that subtype. -/
def stoneCompositeDomainEquiv {B₀ : Type uB₀} {B₁ : Type uB₁} {B₂ : Type uB₂}
    [BooleanAlgebra B₀] [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (P : PartialBooleanPullback B₀ B₁) (Q : PartialBooleanPullback B₁ B₂) :
    StoneDomain (P.comp Q) ≃ NestedStoneDomain P Q where
  toFun p :=
    ⟨⟨p.1, Bool.eq_true_of_true_le (p.2.ge.trans (p.1.toBoundedOrderHom.monotone (P.monotone le_top)))⟩,
     p.2⟩
  invFun p := ⟨p.1.1, p.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- The two Stone composition routes agree pointwise after transport by the
canonical composite-domain equivalence. -/
theorem stoneMap_comp {B₀ : Type uB₀} {B₁ : Type uB₁} {B₂ : Type uB₂}
    [BooleanAlgebra B₀] [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (P : PartialBooleanPullback B₀ B₁) (Q : PartialBooleanPullback B₁ B₂)
    (p : StoneDomain (P.comp Q)) :
    stoneMap (P.comp Q) p =
      stoneMap Q (nestedSecondDomainPoint (stoneCompositeDomainEquiv P Q p)) :=
  BoundedLatticeHom.ext fun _ => rfl

/-- The exact algebraic domain carried by the preceding equivalence is the
intersection of the first domain with the pullback of the second. -/
theorem stoneComposite_domain_eq_inf {B₀ : Type uB₀} {B₁ : Type uB₁} {B₂ : Type uB₂}
    [BooleanAlgebra B₀] [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (P : PartialBooleanPullback B₀ B₁) (Q : PartialBooleanPullback B₁ B₂) :
    (P.comp Q).domain = P.domain ⊓ P Q.domain :=
  P.comp_domain_eq_inf Q

end VerificationKernel.Mechanics.Topology
