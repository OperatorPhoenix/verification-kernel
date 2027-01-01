import VerificationKernel.Mechanics.Indexed.BranchStageTower.DescentCandidatesAndTowers
import Mathlib.CategoryTheory.Whiskering

/-!
# Branch-indexed packet-stage towers — Global Section Groupoids

Global section groupoid presentations (`StageSectionPresentation`, `StageSectionTower`),
section-level lift criteria, and exact actual/descended/local stage image descent theorems.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

universe vP vX vZ vU uP uX uZ uU

namespace VerificationKernel.Mechanics.Indexed
namespace BranchStageTower

open VerificationKernel.Mechanics.Groupoid

variable {P : Type uP} [Groupoid.{vP} P]
variable {X : Type uX} [Category.{vX} X]
variable (T : BranchStageTower.{vP, vX, vZ, uP, uX, uZ} P X)

/-! ## Global section groupoids and section-level lift criteria -/

/-- Postcomposition by a stage map on the cores of functor categories.

This is the morphism-level semantics needed below: an isomorphism between
supplied sections is sent to the natural isomorphism obtained after forgetting
one stage of structure. -/
def postcomposeSectionCore
    {U : Type uU} [Category.{vU} U]
    {α β : PacketStage} (F : T.stage α ⥤ T.stage β) :
    Core (U ⥤ T.stage α) ⥤ Core (U ⥤ T.stage β) :=
  ((Functor.whiskeringRight U (T.stage α) (T.stage β)).obj F).core

/-- A supplied groupoid presentation whose objects are genuine functorial
stage cleavages over one declared branch domain.

`cleavageCore` is load-bearing: it interprets every arrow of the supplied
groupoid as an actual natural isomorphism between the represented lift
functors.  Thus the groupoid cannot acquire extension witnesses from
uninterpreted, artificially adjoined arrows. -/
structure StageSectionPresentation
    {U : Type uU} [Category.{vU} U]
    (α : PacketStage) (j : U ⥤ X) where
  sections : SelectedGroupoid.{vZ, uZ}
  asCleavage : sections → T.StageCleavage α j
  cleavageCore : sections ⥤ Core (U ⥤ T.stage α)
  cleavageCore_obj :
    ∀ s : sections,
      (cleavageCore.obj s).of = (asCleavage s).lift
  cleavageCore_shadow :
    ∀ {s t : sections} (η : s ⟶ t) (u : U),
      (T.stageProjection α).map
          ((eqToIso (cleavageCore_obj s).symm ≪≫
              (cleavageCore.map η).iso ≪≫
                eqToIso (cleavageCore_obj t)).hom.app u) =
        eqToHom ((asCleavage s).shadow_obj u) ≫
          eqToHom ((asCleavage t).shadow_obj u).symm

namespace StageSectionPresentation

variable {T}
variable {U : Type uU} [Category.{vU} U]
variable {α : PacketStage} {j : U ⥤ X}

/-- The natural isomorphism of lift functors denoted by a section-groupoid
arrow.  This derived map makes the semantic role of `cleavageCore` explicit. -/
def liftIso (S : T.StageSectionPresentation α j)
    {s t : S.sections} (η : s ⟶ t) :
    (S.asCleavage s).lift ≅ (S.asCleavage t).lift :=
  eqToIso (S.cleavageCore_obj s).symm ≪≫
    (S.cleavageCore.map η).iso ≪≫
      eqToIso (S.cleavageCore_obj t)

end StageSectionPresentation

/-- Three interpreted section groupoids with forgetful functors commuting
both on objects and on the natural isomorphisms between their lift functors. -/
structure StageSectionTower
    {U : Type uU} [Category.{vU} U]
    (j : U ⥤ X) where
  packet : T.StageSectionPresentation .pkt j
  real : T.StageSectionPresentation .real j
  adm : T.StageSectionPresentation .adm j
  realToPacket : real.sections ⥤ packet.sections
  admToReal : adm.sections ⥤ real.sections
  real_core :
    real.cleavageCore ⋙
        postcomposeSectionCore T T.realToPacket =
      realToPacket ⋙ packet.cleavageCore
  adm_core :
    adm.cleavageCore ⋙
        postcomposeSectionCore T T.admToReal =
      admToReal ⋙ real.cleavageCore
  real_agrees :
    ∀ r : real.sections,
      packet.asCleavage (realToPacket.obj r) =
        (real.asCleavage r).realToPacket
  adm_agrees :
    ∀ a : adm.sections,
      real.asCleavage (admToReal.obj a) =
        (adm.asCleavage a).admToReal

namespace StageSectionTower

variable {T}
variable {U : Type uU} [Category.{vU} U] {j : U ⥤ X}

/-- The realization-section lift groupoid over a selected packet section. -/
abbrev realizationSectionLiftFiber
    (S : T.StageSectionTower j) (packet : S.packet.sections) :=
  extensionHomotopyFiber S.realToPacket packet

/-- The admission-section lift groupoid over a selected realization
section. -/
abbrev admissionSectionLiftFiber
    (S : T.StageSectionTower j) (realized : S.real.sections) :=
  extensionHomotopyFiber S.admToReal realized

/-- A packet section lifts to a realization section exactly when the literal
section extension groupoid is nonempty. -/
theorem realizationSectionLift_exists_iff_nonempty
    (S : T.StageSectionTower j) (packet : S.packet.sections) :
    ExtensionExists S.realToPacket packet ↔
      Nonempty (S.realizationSectionLiftFiber packet) :=
  extensionExists_iff_nonempty _ _

/-- A realization section lifts to an admission section exactly when the
literal section extension groupoid is nonempty. -/
theorem admissionSectionLift_exists_iff_nonempty
    (S : T.StageSectionTower j) (realized : S.real.sections) :
    ExtensionExists S.admToReal realized ↔
      Nonempty (S.admissionSectionLiftFiber realized) :=
  extensionExists_iff_nonempty _ _

end StageSectionTower

variable {T}

/-- Actual image of a family of marked finite descent candidates. -/
def actualStageImage (α : PacketStage)
    (cover : ∀ x : X, T.MarkedBranchCover x)
    (D : ∀ x : X, T.StageDescentCandidate α x (cover x)) : Set X :=
  {x | (D x).Actual}

/-- Chartwise locally available image. -/
def localStageImage (α : PacketStage)
    (cover : ∀ x : X, T.MarkedBranchCover x)
    (D : ∀ x : X, T.StageDescentCandidate α x (cover x)) : Set X :=
  {x | (D x).Local}

/-- Image carrying a compatible descended object. -/
def descendedStageImage (α : PacketStage)
    (cover : ∀ x : X, T.MarkedBranchCover x)
    (D : ∀ x : X, T.StageDescentCandidate α x (cover x)) : Set X :=
  {x | (D x).Descended}

/-- Descended image is always contained in the chartwise local image. -/
theorem descendedStageImage_subset_localStageImage
    (α : PacketStage)
    (cover : ∀ x : X, T.MarkedBranchCover x)
    (D : ∀ x : X, T.StageDescentCandidate α x (cover x)) :
    T.descendedStageImage α cover D ⊆
      T.localStageImage α cover D :=
  fun x hx => (D x).descended_implies_local hx

/-- Actual marked objects always restrict to descended objects. -/
theorem actualStageImage_subset_descendedStageImage
    (α : PacketStage)
    (cover : ∀ x : X, T.MarkedBranchCover x)
    (D : ∀ x : X, T.StageDescentCandidate α x (cover x)) :
    T.actualStageImage α cover D ⊆
      T.descendedStageImage α cover D :=
  fun x hx => (D x).actual_implies_descended hx

/-- A supplied effective restriction equivalence gives exact equality of the
actual and descended images. -/
theorem actual_eq_descended_stageImage
    (α : PacketStage)
    (cover : ∀ x : X, T.MarkedBranchCover x)
    (D : ∀ x : X, T.StageDescentCandidate α x (cover x))
    (effective : ∀ x : X, (D x).restriction.IsEquivalence) :
    T.actualStageImage α cover D =
      T.descendedStageImage α cover D := by
  ext x
  letI := effective x
  exact (D x).actual_iff_descended

/-- The exact conditional image theorem of Unit 5. -/
theorem exact_stageImage_descent
    (α : PacketStage)
    (cover : ∀ x : X, T.MarkedBranchCover x)
    (D : ∀ x : X, T.StageDescentCandidate α x (cover x))
    (effective : ∀ x : X, (D x).restriction.IsEquivalence) :
    T.actualStageImage α cover D =
        T.descendedStageImage α cover D ∧
      T.descendedStageImage α cover D ⊆
        T.localStageImage α cover D :=
  ⟨T.actual_eq_descended_stageImage α cover D effective,
    T.descendedStageImage_subset_localStageImage α cover D⟩

end BranchStageTower
end VerificationKernel.Mechanics.Indexed
