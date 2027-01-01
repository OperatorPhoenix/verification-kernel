import VerificationKernel.Mechanics.Descent.FiniteCechEffectiveDescent.UpstairsComparison

/-!
# Constructive gluing and effective concrete Čech descent

Reconstructs a global cartesian section (`gluedSection`) from strict common-base descent data,
verifies faithfulness, fullness (`concreteCechRestriction_full`), and essential surjectivity via
the selected-point counit (`concreteCechGluingCounitIso`), and packages the effective equivalence
`concreteCechRestrictionEquivalence`.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B]

namespace SelectedFiniteEffectiveCover

variable {q : U ⥤ B} (cover : SelectedFiniteEffectiveCover q)

/-- Shared strict-overlap cancellation: any morphism between restricted global sections has equal
components on the left and right endpoints of every degree-one overlap. -/
private lemma overlap_hom_eq_of_strict {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    {source target : CartesianSectionGroupoid E}
    (eta : concreteCechRestrictionObject (q := q) source ⟶
      concreteCechRestrictionObject (q := q) target)
    (p : ConcreteDegreeOne q) :
    (eta.upstairs.hom.app ((concretePairLeft q).obj p)).hom =
      (eta.upstairs.hom.app ((concretePairRight q).obj p)).hom := by
  have h := eta.overlap_compatibility p
  change (eta.upstairs.hom.app ((concretePairLeft q).obj p)).hom ≫ 𝟙 _ =
    𝟙 _ ≫ (eta.upstairs.hom.app ((concretePairRight q).obj p)).hom at h
  simpa only [Category.comp_id, Category.id_comp] using h

/-- The object of the glued global section over one base object. -/
def gluedObject {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) (b : B) : E.Fiber b :=
  descent.upstairs.obj (cover.selectedConcreteZero b)

/-- Overlap comparison of a supplied lift with normalized lift-target and selected-target types. -/
abbrev liftOverlap {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {source target : B} (f : source ⟶ target)
    (lift : OutgoingLift q (eqToHom (cover.map_selectedObject source) ≫ f)) :
    descent.upstairs.obj (cover.liftTargetZero f lift) ≅
      descent.upstairs.obj (cover.selectedConcreteZero target) :=
  descent.overlap (cover.liftPair f lift)

/-- Glued comparison isomorphism built from any supplied lift out of `selectedConcreteZero source`. -/
def gluedComparisonFromLift {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {source target : B} (f : source ⟶ target)
    (lift : OutgoingLift q (eqToHom (cover.map_selectedObject source) ≫ f)) :
    (E.transport f).obj (cover.gluedObject descent target) ≅ cover.gluedObject descent source :=
  (E.transport f).mapIso (cover.liftOverlap descent f lift).symm ≪≫
    descent.upstairs.comparison (cover.liftZeroHom f lift)

/-- Comparison isomorphism of the glued global section along a base arrow `f`. -/
def gluedComparison {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {source target : B} (f : source ⟶ target) :
    (E.transport f).obj (cover.gluedObject descent target) ≅ cover.gluedObject descent source :=
  cover.gluedComparisonFromLift descent f (cover.selectedBaseLift f)

set_option backward.isDefEq.respectTransparency false in
/-- The literal identity lift yields the authored global unitor. -/
theorem gluedComparisonFromIdentityLift_hom {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) (b : B) :
    (cover.gluedComparisonFromLift descent (𝟙 b) (cover.identityBaseLift b)).hom =
      (E.unitor b).hom.app (cover.gluedObject descent b) := by
  have hOverlap : cover.liftOverlap descent (𝟙 b) (cover.identityBaseLift b) = Iso.refl _ :=
    Iso.ext (descent.diagonal_unit (cover.selectedConcreteZero b))
  have hLocal :
      (descent.upstairs.comparison (cover.liftZeroHom (𝟙 b) (cover.identityBaseLift b))).hom =
        (E.unitor b).hom.app (cover.gluedObject descent b) := by
    cases cover.identityLiftZeroHom b
    change (descent.upstairs.comparison (𝟙 (cover.selectedConcreteZero b))).hom = _
    rw [descent.upstairs.identity, pullback_unitor_eq]
    simp [transportIsoOfEq, ConcreteCechDegree.baseFunctor, gluedObject]
    exact Category.id_comp _
  unfold gluedComparisonFromLift
  rw [hOverlap]
  change (E.transport (𝟙 b)).map (𝟙 _) ≫
      (descent.upstairs.comparison (cover.liftZeroHom (𝟙 b) (cover.identityBaseLift b))).hom = _
  rw [(E.transport (𝟙 b)).map_id, Category.id_comp, hLocal]

/-- The selected glued comparison satisfies the authored identity law. -/
theorem gluedComparison_identity_hom {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) (b : B) :
    (cover.gluedComparison descent (𝟙 b)).hom =
      (E.unitor b).hom.app (cover.gluedObject descent b) :=
  (congrArg (fun lift => (cover.gluedComparisonFromLift descent (𝟙 b) lift).hom)
    (cover.selectedBaseLift_id b)).trans (cover.gluedComparisonFromIdentityLift_hom descent b)

set_option backward.isDefEq.respectTransparency false in
/-- The composite lift candidate satisfies the authored global composition law. -/
theorem gluedComparisonFromCompositeCandidate_hom
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (cover.gluedComparisonFromLift descent (f ≫ g) (cover.compositeBaseLiftCandidate f g)).hom =
      (E.compositor f g).hom.app (cover.gluedObject descent c) ≫
        (E.transport f).map (cover.gluedComparison descent g).hom ≫
          (cover.gluedComparison descent f).hom := by
  have compNat :=
    (E.compositor f g).hom.naturality_assoc
      (cover.liftOverlap descent (f ≫ g) (cover.compositeBaseLiftCandidate f g)).inv
      ((E.transport f).map (descent.upstairs.comparison (cover.continuedLiftZeroHom f g)).hom ≫
        (descent.upstairs.comparison (cover.selectedLiftZeroHom f)).hom)
  have mappedInterchange :=
    congrArg (fun h => (E.transport f).map h)
      (cover.overlap_inverse_interchange_composite descent f g).symm
  unfold gluedComparison gluedComparisonFromLift
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [cover.upstairs_comparison_composite_candidate descent f g, compNat]
  simpa only [Functor.map_comp, Functor.comp_map, Category.assoc, gluedObject, liftOverlap,
    selectedLiftPair, selectedLiftZeroHom] using
    congrArg (fun h =>
      (E.compositor f g).hom.app (cover.gluedObject descent c) ≫ h ≫
        (descent.upstairs.comparison (cover.selectedLiftZeroHom f)).hom) mappedInterchange

set_option backward.isDefEq.respectTransparency false in
/-- The selected glued comparison satisfies the authored composition law. -/
theorem gluedComparison_composition_hom {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (cover.gluedComparison descent (f ≫ g)).hom =
      (E.compositor f g).hom.app (cover.gluedObject descent c) ≫
        (E.transport f).map (cover.gluedComparison descent g).hom ≫
          (cover.gluedComparison descent f).hom :=
  (congrArg (fun lift => (cover.gluedComparisonFromLift descent (f ≫ g) lift).hom)
    (cover.compositeBaseLiftCandidate_eq_selected f g)).symm.trans
      (cover.gluedComparisonFromCompositeCandidate_hom descent f g)

/-- The global cartesian section reconstructed from concrete descent data. -/
def gluedSection {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) : CartesianSectionGroupoid E where
  obj := cover.gluedObject descent
  comparison := cover.gluedComparison descent
  identity := cover.gluedComparison_identity_hom descent
  composition := cover.gluedComparison_composition_hom descent

/-- Canonical concrete restriction is faithful once the selected cover is fixed. -/
theorem concreteCechRestriction_faithful (cover : SelectedFiniteEffectiveCover q)
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B} :
    (concreteCechRestrictionFunctor (q := q) (E := E)).Faithful where
  map_injective h := cover.concreteCechRestriction_map_injective h

set_option backward.isDefEq.respectTransparency false in
/-- Canonical concrete restriction is full. -/
theorem concreteCechRestriction_full (cover : SelectedFiniteEffectiveCover q)
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B} :
    (concreteCechRestrictionFunctor (q := q) (E := E)).Full where
  map_surjective := by
    intro source target eta
    refine ⟨{ app := fun b => eta.upstairs.hom.app (cover.selectedConcreteZero b)
              naturality := fun {a b} f => by
                have hEnd : (eta.upstairs.hom.app (cover.selectedLiftTargetZero f)).hom =
                    (eta.upstairs.hom.app (cover.selectedConcreteZero b)).hom :=
                  overlap_hom_eq_of_strict eta (cover.selectedLiftPair f)
                have hNat := eta.upstairs.hom.naturality (cover.selectedLiftZeroHom f)
                change (E.transport f).map
                      (eta.upstairs.hom.app (cover.selectedLiftTargetZero f)).hom ≫
                    (target.comparison f).hom =
                  (source.comparison f).hom ≫
                    (eta.upstairs.hom.app (cover.selectedConcreteZero a)).hom at hNat
                rwa [hEnd] at hNat }, ?_⟩
    apply ConcreteCechDescentGroupoid.Hom.ext
    apply CartesianSectionGroupoid.Hom.ext
    intro x
    rw [← cover.selectedPointPair_right x]
    exact overlap_hom_eq_of_strict eta (cover.selectedPointPair x)

set_option backward.isDefEq.respectTransparency false in
/-- Upstairs part of the canonical counit comparison from restriction after gluing back to
the original descent datum. -/
def concreteCechGluingCounitUpstairsHom (cover : SelectedFiniteEffectiveCover q)
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) :
    (concreteCechRestrictionObject (q := q) (cover.gluedSection descent)).upstairs ⟶
      descent.upstairs where
  app x := cover.selectedPointOverlap descent x
  naturality {x y} h := by
    have hTrans :
        ((ConcreteDegreeTransport q E 0).transport h).map
            (eqToHom (cover.selectedPointRightObjectEq descent y)) ≫
          (descent.upstairs.comparison h).hom =
        (descent.upstairs.comparison (cover.selectedPointNaturalityRightHom h)).hom ≫
          eqToHom (cover.selectedPointRightObjectEq descent x) :=
      cover.selectedPointComparison_transport descent h
    have hInter :
        ((ConcreteDegreeTransport q E 0).transport h).map
            (descent.overlap (cover.selectedPointPair y)).hom ≫
          (descent.upstairs.comparison (cover.selectedPointNaturalityRightHom h)).hom =
        (E.transport h.base).map (descent.overlap (cover.selectedLiftPair h.base)).inv ≫
          (descent.upstairs.comparison (cover.selectedLiftZeroHom h.base)).hom ≫
            (descent.overlap (cover.selectedPointPair x)).hom :=
      cover.overlap_interchange_selectedPoint descent h
    change ((ConcreteDegreeTransport q E 0).transport h).map
        (cover.selectedPointOverlap descent y).hom ≫ (descent.upstairs.comparison h).hom =
      (cover.gluedComparison descent h.base).hom ≫ (cover.selectedPointOverlap descent x).hom
    unfold selectedPointOverlap gluedComparison gluedComparisonFromLift
    simp only [Iso.trans_hom, eqToIso.hom, Functor.map_comp, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, hTrans, ← Category.assoc, hInter]
    simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction after selected gluing maps canonically to the original descent datum. -/
def concreteCechGluingCounitHom (cover : SelectedFiniteEffectiveCover q)
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) :
    concreteCechRestrictionObject (q := q) (cover.gluedSection descent) ⟶ descent where
  upstairs := asIso (cover.concreteCechGluingCounitUpstairsHom descent)
  overlap_compatibility pair := by
    have cocycle := cover.overlap_cocycle_selectedPointCompatibility descent pair
    change (cover.selectedPointOverlap descent ((concretePairLeft q).obj pair)).hom ≫
        (descent.overlap pair).hom =
      𝟙 _ ≫ (cover.selectedPointOverlap descent ((concretePairRight q).obj pair)).hom
    unfold selectedPointOverlap
    simp only [Iso.trans_hom, eqToIso.hom, Category.id_comp]
    simpa [selectedPointRightObjectEq, selectedPointPair] using cocycle

/-- Canonical concrete gluing counit isomorphism. -/
def concreteCechGluingCounitIso (cover : SelectedFiniteEffectiveCover q)
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (descent : ConcreteCechDescentGroupoid q E) :
    concreteCechRestrictionObject (q := q) (cover.gluedSection descent) ≅ descent :=
  asIso (cover.concreteCechGluingCounitHom descent)

/-- Canonical concrete restriction is essentially surjective. -/
theorem concreteCechRestriction_essSurj (cover : SelectedFiniteEffectiveCover q)
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B} :
    (concreteCechRestrictionFunctor (q := q) (E := E)).EssSurj where
  mem_essImage descent := ⟨cover.gluedSection descent, ⟨cover.concreteCechGluingCounitIso descent⟩⟩

/-- Selected finite effective covers make canonical concrete restriction an equivalence. -/
theorem concreteCechRestriction_isEquivalence (cover : SelectedFiniteEffectiveCover q)
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B} :
    (concreteCechRestrictionFunctor (q := q) (E := E)).IsEquivalence where
  faithful := cover.concreteCechRestriction_faithful
  full := cover.concreteCechRestriction_full
  essSurj := cover.concreteCechRestriction_essSurj

/-- The effective concrete Čech equivalence with canonical restriction as its forward functor. -/
noncomputable def concreteCechRestrictionEquivalence (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    CartesianSectionGroupoid E ≌ ConcreteCechDescentGroupoid q E :=
  letI : (concreteCechRestrictionFunctor (q := q) (E := E)).IsEquivalence :=
    cover.concreteCechRestriction_isEquivalence
  (concreteCechRestrictionFunctor (q := q) (E := E)).asEquivalence

/-- Exact presentation equation required by downstream stage bridges. -/
@[simp] theorem concreteCechRestrictionEquivalence_functor (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    (cover.concreteCechRestrictionEquivalence E).functor =
      concreteCechRestrictionFunctor (q := q) (E := E) := rfl

end SelectedFiniteEffectiveCover

end VerificationKernel.Mechanics.Descent
