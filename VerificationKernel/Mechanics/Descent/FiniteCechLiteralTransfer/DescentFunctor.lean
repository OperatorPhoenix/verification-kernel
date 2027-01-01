import VerificationKernel.Mechanics.Descent.FiniteCechLiteralTransfer.TransportedOverlap

noncomputable section

open CategoryTheory CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B] {q : U ⥤ B}

/-! ## The literal-to-concrete descent functor -/

/-- Transport one literal descent object to the explicit common-base
presentation. -/
def literalToConcreteDescentObject
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E)) :
    ConcreteCechDescentGroupoid q E where
  upstairs :=
    (literalToConcreteDegreeRestriction q E 0).obj
      descent.upstairs
  overlap :=
    literalToConcreteOverlap cover E descent
  overlap_naturality := by
    intro x y f
    exact
      (literalToConcreteOverlapSection
        cover E descent).hom.naturality f
  diagonal_unit :=
    literalToConcreteOverlap_diagonal cover E descent
  triple_cocycle :=
    literalToConcreteOverlap_triple_cocycle cover E descent

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transported overlap is natural with respect to a literal descent modification. -/
theorem literalToConcreteOverlapSection_naturality
    (cover : SelectedFiniteEffectiveCover q) (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    {source target : CechDescentGroupoid (canonicalCechSectionRestrictionData cover E)}
    (eta : source ⟶ target) :
    (literalToConcreteDegreeRestriction q E 0 ⋙
        concretePairLeftSectionRestriction q E).map eta.upstairs.hom ≫
        (literalToConcreteOverlapSection cover E target).hom =
      (literalToConcreteOverlapSection cover E source).hom ≫
        (literalToConcreteDegreeRestriction q E 0 ⋙
          concretePairRightSectionRestriction q E).map eta.upstairs.hom := by
  let leftSource := (eqToIso (literalToConcrete_pairLeft q E)).app source.upstairs
  let leftTarget := (eqToIso (literalToConcrete_pairLeft q E)).app target.upstairs
  let rightSource := (eqToIso (literalToConcrete_pairRight q E)).app source.upstairs
  let rightTarget := (eqToIso (literalToConcrete_pairRight q E)).app target.upstairs
  let translatedSource := (literalToConcreteDegreeRestriction q E 1).map source.overlap.hom
  let translatedTarget := (literalToConcreteDegreeRestriction q E 1).map target.overlap.hom
  let translatedLeft := ((canonicalPairLeftRestriction q E).functor ⋙
    literalToConcreteDegreeRestriction q E 1).map eta.upstairs.hom
  let translatedRight := ((canonicalPairRightRestriction q E).functor ⋙
    literalToConcreteDegreeRestriction q E 1).map eta.upstairs.hom
  have leftNat : (literalToConcreteDegreeRestriction q E 0 ⋙
      concretePairLeftSectionRestriction q E).map eta.upstairs.hom ≫ leftTarget.hom =
      leftSource.hom ≫ translatedLeft :=
    (eqToIso (literalToConcrete_pairLeft q E)).hom.naturality eta.upstairs.hom
  have transCompat : translatedLeft ≫ translatedTarget = translatedSource ≫ translatedRight := by
    have hc := eta.overlap_compatibility
    change (canonicalPairLeftRestriction q E).functor.map eta.upstairs.hom ≫ target.overlap.hom =
      source.overlap.hom ≫ (canonicalPairRightRestriction q E).functor.map eta.upstairs.hom at hc
    simpa only [translatedLeft, translatedTarget, translatedSource, translatedRight,
      Functor.comp_obj, Functor.comp_map, Functor.map_comp] using
      congrArg (fun k => (literalToConcreteDegreeRestriction q E 1).map k) hc
  have rightNat : translatedRight ≫ rightTarget.inv = rightSource.inv ≫
      (literalToConcreteDegreeRestriction q E 0 ⋙
        concretePairRightSectionRestriction q E).map eta.upstairs.hom :=
    (eqToIso (literalToConcrete_pairRight q E)).inv.naturality eta.upstairs.hom
  unfold literalToConcreteOverlapSection
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, leftNat, Category.assoc, ← Category.assoc translatedLeft, transCompat,
    Category.assoc, Category.assoc, rightNat]
  simp only [Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport one literal descent modification to the concrete
presentation. -/
def literalToConcreteDescentMap
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    {source target :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E)}
    (eta : source ⟶ target) :
    literalToConcreteDescentObject cover E source ⟶
      literalToConcreteDescentObject cover E target where
  upstairs :=
    (literalToConcreteDegreeRestriction q E 0).mapIso
      eta.upstairs
  overlap_compatibility := by
    intro x
    have compatibilityAt :=
      congrArg
        (fun k => (k.app x).hom)
        (literalToConcreteOverlapSection_naturality
          cover E eta)
    exact compatibilityAt

/-- Canonical transfer from literal low-degree Čech descent data to the
explicit common-base presentation. -/
def literalToConcreteDescentFunctor
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E) ⥤
      ConcreteCechDescentGroupoid q E where
  obj :=
    literalToConcreteDescentObject cover E
  map :=
    literalToConcreteDescentMap cover E
  map_id := by
    intro descent
    apply ConcreteCechDescentGroupoid.Hom.ext
    change
      (literalToConcreteDegreeRestriction q E 0).map
          (𝟙 descent.upstairs) =
        𝟙 ((literalToConcreteDegreeRestriction q E 0).obj
          descent.upstairs)
    exact (literalToConcreteDegreeRestriction q E 0).map_id
      descent.upstairs
  map_comp := by
    intro source middle target eta theta
    apply ConcreteCechDescentGroupoid.Hom.ext
    change
      (literalToConcreteDegreeRestriction q E 0).map
          (eta.upstairs.hom ≫ theta.upstairs.hom) =
        (literalToConcreteDegreeRestriction q E 0).map
            eta.upstairs.hom ≫
          (literalToConcreteDegreeRestriction q E 0).map
            theta.upstairs.hom
    exact (literalToConcreteDegreeRestriction q E 0).map_comp
      eta.upstairs.hom theta.upstairs.hom

@[simp]
theorem literalToConcreteDescentFunctor_comp_upstairs
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    literalToConcreteDescentFunctor cover E ⋙
        ConcreteCechDescentGroupoid.upstairsFunctor =
      CechDescentGroupoid.upstairsFunctor
          (canonicalCechSectionRestrictionData cover E) ⋙
        literalToConcreteDegreeRestriction q E 0 := by
  rfl

/-- Literal-to-concrete descent transfer is faithful because its
degree-zero section functor is an equivalence. -/
instance literalToConcreteDescentFunctor_faithful
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    (literalToConcreteDescentFunctor cover E).Faithful where
  map_injective := by
    intro source target eta theta h
    apply CechDescentGroupoid.Hom.ext
    apply
      (literalConcreteDegreeSectionEquivalence
        q E 0).fullyFaithfulFunctor.map_injective
    exact congrArg (fun k => k.upstairs.hom) h

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Literal-to-concrete descent transfer is full: degree zero lifts the upstairs modification,
while degree-one faithfulness reflects its overlap compatibility. -/
instance literalToConcreteDescentFunctor_full
    (cover : SelectedFiniteEffectiveCover q) (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    (literalToConcreteDescentFunctor cover E).Full where
  map_surjective := by
    intro source target eta
    let degreeZeroFF := (literalConcreteDegreeSectionEquivalence q E 0).fullyFaithfulFunctor
    let degreeOneFF := (literalConcreteDegreeSectionEquivalence q E 1).fullyFaithfulFunctor
    let liftedUpstairs : source.upstairs ≅ target.upstairs := degreeZeroFF.preimageIso eta.upstairs
    have liftedMap : (literalToConcreteDegreeRestriction q E 0).map liftedUpstairs.hom =
        eta.upstairs.hom := degreeZeroFF.map_preimage eta.upstairs.hom
    let leftSource := (eqToIso (literalToConcrete_pairLeft q E)).app source.upstairs
    let leftTarget := (eqToIso (literalToConcrete_pairLeft q E)).app target.upstairs
    let rightSource := (eqToIso (literalToConcrete_pairRight q E)).app source.upstairs
    let rightTarget := (eqToIso (literalToConcrete_pairRight q E)).app target.upstairs
    let leftMap := (literalToConcreteDegreeRestriction q E 0 ⋙
      concretePairLeftSectionRestriction q E).map liftedUpstairs.hom
    let rightMap := (literalToConcreteDegreeRestriction q E 0 ⋙
      concretePairRightSectionRestriction q E).map liftedUpstairs.hom
    let leftLifted := ((canonicalPairLeftRestriction q E).functor ⋙
      literalToConcreteDegreeRestriction q E 1).map liftedUpstairs.hom
    let rightLifted := ((canonicalPairRightRestriction q E).functor ⋙
      literalToConcreteDegreeRestriction q E 1).map liftedUpstairs.hom
    let sourceTranslated := (literalToConcreteDegreeRestriction q E 1).map source.overlap.hom
    let targetTranslated := (literalToConcreteDegreeRestriction q E 1).map target.overlap.hom
    have leftNat : leftMap ≫ leftTarget.hom = leftSource.hom ≫ leftLifted :=
      (eqToIso (literalToConcrete_pairLeft q E)).hom.naturality liftedUpstairs.hom
    have rightNat : rightLifted ≫ rightTarget.inv = rightSource.inv ≫ rightMap :=
      (eqToIso (literalToConcrete_pairRight q E)).inv.naturality liftedUpstairs.hom
    have concreteExpanded :
        leftMap ≫ (leftTarget.hom ≫ (targetTranslated ≫ rightTarget.inv)) =
          (leftSource.hom ≫ (sourceTranslated ≫ rightSource.inv)) ≫ rightMap := by
      have supplied :
          (concretePairLeftSectionRestriction q E).map eta.upstairs.hom ≫
              (literalToConcreteOverlapSection cover E target).hom =
            (literalToConcreteOverlapSection cover E source).hom ≫
              (concretePairRightSectionRestriction q E).map eta.upstairs.hom := by
        apply CartesianSectionGroupoid.Hom.ext
        exact eta.overlap_compatibility
      simpa only [literalToConcreteOverlapSection, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
        leftMap, rightMap, leftSource, leftTarget, rightSource, rightTarget,
        sourceTranslated, targetTranslated, Functor.comp_map, liftedMap] using supplied
    have conjugated :
        leftSource.hom ≫ (leftLifted ≫ (targetTranslated ≫ rightTarget.inv)) =
          leftSource.hom ≫ (sourceTranslated ≫ (rightLifted ≫ rightTarget.inv)) := by
      rw [← Category.assoc, ← leftNat, Category.assoc, concreteExpanded]
      simp only [Category.assoc, rightNat]
    have mappedCompatibility :
        (literalToConcreteDegreeRestriction q E 1).map
            ((canonicalPairLeftRestriction q E).functor.map liftedUpstairs.hom ≫ target.overlap.hom) =
          (literalToConcreteDegreeRestriction q E 1).map
            (source.overlap.hom ≫ (canonicalPairRightRestriction q E).functor.map liftedUpstairs.hom) := by
      simp only [Functor.map_comp]
      apply (cancel_epi leftSource.hom).1
      apply (cancel_mono rightTarget.inv).1
      simpa only [leftLifted, rightLifted, sourceTranslated, targetTranslated,
        Functor.comp_map, Category.assoc] using conjugated
    refine ⟨{ upstairs := liftedUpstairs
              overlap_compatibility := degreeOneFF.map_injective mappedCompatibility }, ?_⟩
    apply ConcreteCechDescentGroupoid.Hom.ext
    exact liftedMap

end VerificationKernel.Mechanics.Descent

end
