import VerificationKernel.Mechanics.Indexed.BranchStageTower
import VerificationKernel.Mechanics.Descent.FiniteCechEffectiveDescent

/-!
# Finite Čech effectivity at one branch stage

This file connects the generic concrete Čech effectivity theorem to the
conditional image theorem of `BranchStageTower`.

The bridge is deliberately presentation-relative.  It receives an actual
equivalence from global cartesian sections to the concrete Čech descent
groupoid, together with the exact equation identifying its forward functor
with canonical concrete restriction.  It does not assume that the Unit 5
restriction functor is effective.

The public heterogeneous witness below does not accept that Unit 8
equivalence as an additional hypothesis.  It carries a selected finite
effective cover and instantiates the general bridge with the canonical
equivalence proved from that cover.

`StageSectionPresentation.sections` is not identified with a marked stage
fiber here.  Any later comparison with a section presentation must be supplied
as an equivalence in its own right.
-/

noncomputable section

open CategoryTheory

universe vP vX vZ uP uX uZ u uF vF

namespace VerificationKernel.Mechanics.Indexed

open VerificationKernel.Mechanics.Descent
open VerificationKernel.Mechanics.Groupoid

variable {P : Type uP} [Groupoid.{vP} P]
variable {X : Type uX} [Category.{vX} X]
variable
  (T : BranchStageTower.{vP, vX, vZ, uP, uX, uZ} P X)

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B]
variable {q : U ⥤ B}
variable {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}

namespace BranchStageTower

/-! ## One grounded finite Čech bridge -/

/-- A provenance-locked realization of one Unit 5 descent candidate by the
generic concrete Čech effectivity mechanism.

The source and target are related by equivalences rather than by definitional
identification.  Each declared Unit 5 chart is grounded at a literal object of
the strict degree-zero common-base model, and its projection is required to be
exactly concrete upstairs evaluation after the target equivalence.
-/
structure FiniteCechStageDescent
    {α : PacketStage} {x : X}
    {branchCover : T.MarkedBranchCover x}
    (D : T.StageDescentCandidate α x branchCover)
    (unit8Equivalence :
      CartesianSectionGroupoid E ≌ ConcreteCechDescentGroupoid q E)
    (unit8Equivalence_functor :
      unit8Equivalence.functor =
        concreteCechRestrictionFunctor (q := q) (E := E)) where
  /-- The marked global stage fiber presents the global section groupoid. -/
  sourceEquivalence :
    T.stageFiber α x ≌ CartesianSectionGroupoid E
  /-- Concrete Čech descent presents the supplied Unit 5 descent groupoid. -/
  targetEquivalence :
    ConcreteCechDescentGroupoid q E ≌ D.descent
  /-- The strict degree-zero object grounding one declared Unit 5 chart. -/
  chartPoint :
    branchCover.Chart → ConcreteDegreeZero q
  /-- Evaluation at the grounded Čech point presents the literal marked chart
  fiber. -/
  chartGrounding :
    ∀ i : branchCover.Chart,
      (ConcreteDegreeTransport q E 0).Fiber (chartPoint i) ≌
        T.stageFiber α (branchCover.chartBranch i)
  /-- The supplied Unit 5 restriction is exactly the canonical effective
  restriction, transported across the source and target equivalences. -/
  restriction_factorization :
    D.restriction =
      sourceEquivalence.functor ⋙
        unit8Equivalence.functor ⋙
          targetEquivalence.functor
  /-- Every supplied Unit 5 chart projection is exactly concrete upstairs
  evaluation at its grounded degree-zero point. -/
  chartProjection_eq :
    ∀ i : branchCover.Chart,
      targetEquivalence.functor ⋙ D.chartProjection i =
        ConcreteCechDescentGroupoid.upstairsFunctor ⋙
          CartesianSectionGroupoid.evaluation
            (E := ConcreteDegreeTransport q E 0) (chartPoint i) ⋙
              (chartGrounding i).functor

namespace FiniteCechStageDescent

variable {T}
variable {α : PacketStage} {x : X}
variable {branchCover : T.MarkedBranchCover x}
variable {D : T.StageDescentCandidate α x branchCover}
variable
  {unit8Equivalence :
    CartesianSectionGroupoid E ≌ ConcreteCechDescentGroupoid q E}
variable
  {unit8Equivalence_functor :
    unit8Equivalence.functor =
      concreteCechRestrictionFunctor (q := q) (E := E)}

set_option backward.isDefEq.respectTransparency false in
/-- The strict Unit 5 chart restriction is forced by canonical concrete
restriction and evaluation at the grounded chart point. -/
theorem chartRestriction_eq
    (F :
      T.FiniteCechStageDescent D
        unit8Equivalence unit8Equivalence_functor)
    (i : branchCover.Chart) :
    D.chartRestriction i =
      F.sourceEquivalence.functor ⋙
        cartesianSectionRestriction E
          (ConcreteCechDegree.baseFunctor q 0) ⋙
            CartesianSectionGroupoid.evaluation
              (E := ConcreteDegreeTransport q E 0) (F.chartPoint i) ⋙
                (F.chartGrounding i).functor := by
  rw [← D.restriction_chart i]
  rw [F.restriction_factorization]
  rw [unit8Equivalence_functor]
  simp only [Functor.assoc]
  rw [F.chartProjection_eq i]
  have h :=
    concreteCechRestriction_comp_upstairs
      (q := q) (E := E)
  simpa only [Functor.assoc] using
    congrArg
      (fun H :
          CartesianSectionGroupoid E ⥤
            ConcreteDegreeSection q E 0 =>
        F.sourceEquivalence.functor ⋙ H ⋙
          CartesianSectionGroupoid.evaluation
            (E := ConcreteDegreeTransport q E 0) (F.chartPoint i) ⋙
              (F.chartGrounding i).functor)
      h

/-- Effectivity of the Unit 5 restriction is derived from the three supplied
equivalences; it is not a field of the bridge. -/
theorem restriction_isEquivalence
    (F :
      T.FiniteCechStageDescent D
        unit8Equivalence unit8Equivalence_functor) :
    D.restriction.IsEquivalence := by
  rw [F.restriction_factorization]
  infer_instance

end FiniteCechStageDescent

/-! ## Canonical cover-backed bridge -/

/-- A stage-descent bridge whose Unit 8 equivalence is the one proved from
an actual selected finite effective cover.

The remaining fields of `FiniteCechStageDescent` are still
presentation-relative: this alias fixes only the mathematical effectivity
operator and its exact forward-functor equation.
-/
abbrev CanonicalFiniteCechStageDescent
    {α : PacketStage} {x : X}
    {branchCover : T.MarkedBranchCover x}
    (D : T.StageDescentCandidate α x branchCover)
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :=
  T.FiniteCechStageDescent D
    (cover.concreteCechRestrictionEquivalence E)
    (cover.concreteCechRestrictionEquivalence_functor E)

/-! ## Heterogeneous pointwise effectivity witnesses -/

set_option linter.checkUnivs false in
/-- All concrete Čech data needed to prove effectivity at one marked branch.

The cover groupoids, cover functor, coefficient transport, and selected
finite effective cover are fields rather than global parameters.  The Unit 8
equivalence is derived from that cover, not supplied as an independent
witness.  Thus
different branch points may use genuinely different finite Čech
presentations without assuming a uniform presentation. -/
structure FiniteCechStageEffectivityWitness
    {α : PacketStage} {x : X}
    {branchCover : T.MarkedBranchCover x}
    (D : T.StageDescentCandidate α x branchCover) where
  U : Type u
  B : Type u
  [groupoidU : Groupoid.{u} U]
  [groupoidB : Groupoid.{u} B]
  q : U ⥤ B
  E : NormalizedGroupoidTransport.{u, u, uF, vF} B
  cover : SelectedFiniteEffectiveCover q
  bridge :
    T.CanonicalFiniteCechStageDescent D cover E

namespace FiniteCechStageEffectivityWitness

variable {T}
variable {α : PacketStage} {x : X}
variable {branchCover : T.MarkedBranchCover x}
variable {D : T.StageDescentCandidate α x branchCover}

/-- A pointwise witness supplies the exact effectivity premise needed by
Unit 5, even when its concrete Čech presentation varies with the point. -/
theorem restriction_isEquivalence
    (W : T.FiniteCechStageEffectivityWitness D) :
    D.restriction.IsEquivalence := by
  letI := W.groupoidU
  letI := W.groupoidB
  exact W.bridge.restriction_isEquivalence

end FiniteCechStageEffectivityWitness

/-! ## Exact stage-image consequences -/

/-- Pointwise grounded finite Čech witnesses discharge exactly the
effectivity premise of the existing Unit 5 image theorem. -/
theorem stageImage_actual_eq_descended
    (α : PacketStage)
    (branchCover : ∀ x : X, T.MarkedBranchCover x)
    (D :
      ∀ x : X,
        T.StageDescentCandidate α x (branchCover x))
    (witness :
      ∀ x : X,
        T.FiniteCechStageEffectivityWitness (D x)) :
    T.actualStageImage α branchCover D =
      T.descendedStageImage α branchCover D :=
  T.actual_eq_descended_stageImage α branchCover D
    (fun x =>
      (witness x).restriction_isEquivalence)

/-- Uniform-presentation specialization of
`stageImage_actual_eq_descended`.  This form is convenient when every branch
uses one common cover groupoid, coefficient transport, and Unit 8
effectivity equivalence. -/
theorem stageImage_actual_eq_descended_of_uniform
    (α : PacketStage)
    (branchCover : ∀ x : X, T.MarkedBranchCover x)
    (D :
      ∀ x : X,
        T.StageDescentCandidate α x (branchCover x))
    (unit8Equivalence :
      CartesianSectionGroupoid E ≌ ConcreteCechDescentGroupoid q E)
    (unit8Equivalence_functor :
      unit8Equivalence.functor =
        concreteCechRestrictionFunctor (q := q) (E := E))
    (bridge :
      ∀ x : X,
        T.FiniteCechStageDescent (D x)
          unit8Equivalence unit8Equivalence_functor) :
    T.actualStageImage α branchCover D =
      T.descendedStageImage α branchCover D :=
  T.actual_eq_descended_stageImage α branchCover D
    (fun x =>
      (bridge x).restriction_isEquivalence)

end BranchStageTower

end VerificationKernel.Mechanics.Indexed
