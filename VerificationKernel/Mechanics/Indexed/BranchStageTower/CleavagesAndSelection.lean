import VerificationKernel.Mechanics.Indexed.BranchStageTower.TowerAndFiberFunctors
import Mathlib.Data.Fintype.Basic

/-!
# Branch-indexed packet-stage towers — Cleavages and Selection

Functorial stage cleavages (`StageCleavage`), selected finite covers (`SelectedCover`),
the scoped formation ladder, one-way cleavage propagation, branch selectors, and trajectories.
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

/-! ## Functorial cleavages and the formation ladder -/

/-- A strict stage cleavage over a declared branch-domain functor.

The domain may be all of `X` or a selected finite cover presentation.  Its
arrows carry the declared compatibility data. -/
structure StageCleavage
    {U : Type uU} [Category.{vU} U]
    (α : PacketStage) (j : U ⥤ X) where
  lift : U ⥤ T.stage α
  shadow_eq : lift ⋙ T.stageProjection α = j
  preservesCartesian :
    ∀ {u u' : U} (f : u ⟶ u'),
      (j ⋙ T.p).IsCartesian ((j ⋙ T.p).map f) f →
        (T.stageProjection α ⋙ T.p).IsCartesian
          ((T.stageProjection α ⋙ T.p).map (lift.map f))
          (lift.map f)
  preservesSpecialization :
    ∀ {u u' : U} (f : u ⟶ u'),
      VerticalSpecialization T.p (j.map f) →
        T.stageSpecialization α (lift.map f)

namespace StageCleavage

variable {T}
variable {U : Type uU} [Category.{vU} U]
variable {α : PacketStage} {j : U ⥤ X}

/-- The object equation exposed by a strict cleavage. -/
theorem shadow_obj (C : T.StageCleavage α j) (u : U) :
    (T.stageProjection α).obj (C.lift.obj u) = j.obj u :=
  Functor.congr_obj C.shadow_eq u

/-- The exact transported map equation exposed by a strict cleavage. -/
theorem shadow_hom (C : T.StageCleavage α j)
    {u u' : U} (f : u ⟶ u') :
    (T.stageProjection α).map (C.lift.map f) =
      eqToHom (C.shadow_obj u) ≫ j.map f ≫
        eqToHom (C.shadow_obj u').symm :=
  Functor.congr_hom C.shadow_eq f

end StageCleavage

/-- A finite selected cover presentation.  Its category is allowed to retain
the chosen overlap arrows; essential object coverage is used in the
local-to-full-image theorem. -/
structure SelectedCover
    (p : X ⥤ P) where
  Chart : Type uX
  [chartCategory : Category.{vX} Chart]
  [chartFinite : Fintype Chart]
  inclusion : Chart ⥤ X
  cartesianProjects :
    ∀ {u u' : Chart} (f : u ⟶ u'),
      (inclusion ⋙ p).IsCartesian ((inclusion ⋙ p).map f) f →
        p.IsCartesian (p.map (inclusion.map f)) (inclusion.map f)
  jointlyCovers :
    ∀ x : X, ∃ u : Chart, Nonempty (inclusion.obj u ≅ x)

/-- The category carried by a selected cover presentation. -/
instance SelectedCover.category {p : X ⥤ P} (cover : SelectedCover p) :
    Category.{vX} cover.Chart :=
  cover.chartCategory

/-- The selected chart roster is finite. -/
instance SelectedCover.fintype {p : X ⥤ P} (cover : SelectedCover p) :
    Fintype cover.Chart :=
  cover.chartFinite

/-- Compatible local cleavage on the selected cover presentation. -/
def LOCAL_FULL_CLEAVAGE (α : PacketStage) (cover : SelectedCover T.p) : Prop :=
  Nonempty (T.StageCleavage α cover.inclusion)

/-- Global cleavage is a strict functorial section over the whole branch
category, with cartesian and specialization preservation. -/
def GLOBAL_FULL_CLEAVAGE (α : PacketStage) : Prop :=
  Nonempty (T.StageCleavage α (𝟭 X))

/-- Restrict a global cleavage to a selected cover presentation. -/
def StageCleavage.restrictToCover
    {α : PacketStage} (C : T.StageCleavage α (𝟭 X))
    (cover : SelectedCover T.p) :
    T.StageCleavage α cover.inclusion where
  lift := cover.inclusion ⋙ C.lift
  shadow_eq := by rw [Functor.assoc, C.shadow_eq]; exact Functor.comp_id _
  preservesCartesian := fun f hf =>
    C.preservesCartesian (cover.inclusion.map f) (cover.cartesianProjects f hf)
  preservesSpecialization := fun f hf =>
    C.preservesSpecialization (cover.inclusion.map f) hf

/-- Global cleavage restricts to every selected cover. -/
theorem globalFullCleavage_implies_local
    (α : PacketStage) (cover : SelectedCover T.p) :
    T.GLOBAL_FULL_CLEAVAGE α → T.LOCAL_FULL_CLEAVAGE α cover :=
  fun ⟨C⟩ => ⟨StageCleavage.restrictToCover (T := T) C cover⟩

/-- A compatible cleavage on a jointly covering presentation supplies a
marked object over every branch object.  Essential coverage, rather than raw
object surjectivity, is enough because the point fiber retains its marking
isomorphism. -/
theorem localFullCleavage_implies_fullImage
    (α : PacketStage) (cover : SelectedCover T.p) :
    T.LOCAL_FULL_CLEAVAGE α cover → T.FULL_IMAGE α := fun ⟨C⟩ x => by
  rcases cover.jointlyCovers x with ⟨u, ⟨e⟩⟩
  exact ⟨extensionObject (T.stageProjection α).core (Core.mk x)
    (Core.mk (C.lift.obj u)) (Core.isoMk (eqToIso (C.shadow_obj u) ≪≫ e))⟩

/-- Full image implies pointwise formation at every selected branch. -/
theorem fullImage_implies_pointwise
    (α : PacketStage) (x : X) :
    T.FULL_IMAGE α → T.POINTWISE_FORMED α x :=
  fun h => h x

/-- The exact scoped formation ladder. -/
theorem formation_ladder
    (α : PacketStage) (cover : SelectedCover T.p) (x : X) :
    T.GLOBAL_FULL_CLEAVAGE α →
      T.LOCAL_FULL_CLEAVAGE α cover ∧
      T.FULL_IMAGE α ∧
      T.POINTWISE_FORMED α x := fun hGlobal =>
  have hLocal := T.globalFullCleavage_implies_local α cover hGlobal
  have hFull := T.localFullCleavage_implies_fullImage α cover hLocal
  ⟨hLocal, hFull, hFull x⟩

/-! ## One-way cleavage propagation -/

/-- Forget realization data in a cleavage. -/
def StageCleavage.realToPacket
    {U : Type uU} [Category.{vU} U] {j : U ⥤ X}
    (C : T.StageCleavage .real j) :
    T.StageCleavage .pkt j where
  lift := C.lift ⋙ T.realToPacket
  shadow_eq := by rw [Functor.assoc, T.realTriangle, C.shadow_eq]
  preservesCartesian := fun f hf => T.realToPacket_cartesian _ (C.preservesCartesian f hf)
  preservesSpecialization := fun f hf => T.realToPacket_specialization _ (C.preservesSpecialization f hf)

/-- Forget admission data in a cleavage. -/
def StageCleavage.admToReal
    {U : Type uU} [Category.{vU} U] {j : U ⥤ X}
    (C : T.StageCleavage .adm j) :
    T.StageCleavage .real j where
  lift := C.lift ⋙ T.admToReal
  shadow_eq := by rw [Functor.assoc, T.admTriangle, C.shadow_eq]
  preservesCartesian := fun f hf => T.admToReal_cartesian _ (C.preservesCartesian f hf)
  preservesSpecialization := fun f hf => T.admToReal_specialization _ (C.preservesSpecialization f hf)

/-- Local admission cleavage propagates to realization. -/
theorem localCleavage_adm_implies_real (cover : SelectedCover T.p) :
    T.LOCAL_FULL_CLEAVAGE .adm cover →
      T.LOCAL_FULL_CLEAVAGE .real cover :=
  fun ⟨C⟩ => ⟨C.admToReal⟩

/-- Local realization cleavage propagates to packet. -/
theorem localCleavage_real_implies_packet (cover : SelectedCover T.p) :
    T.LOCAL_FULL_CLEAVAGE .real cover →
      T.LOCAL_FULL_CLEAVAGE .pkt cover :=
  fun ⟨C⟩ => ⟨C.realToPacket⟩

/-- Global admission cleavage propagates to realization. -/
theorem globalCleavage_adm_implies_real :
    T.GLOBAL_FULL_CLEAVAGE .adm →
      T.GLOBAL_FULL_CLEAVAGE .real :=
  fun ⟨C⟩ => ⟨C.admToReal⟩

/-- Global realization cleavage propagates to packet. -/
theorem globalCleavage_real_implies_packet :
    T.GLOBAL_FULL_CLEAVAGE .real →
      T.GLOBAL_FULL_CLEAVAGE .pkt :=
  fun ⟨C⟩ => ⟨C.realToPacket⟩

/-! ## Branch selection and selected trajectories -/

/-- A parameter-indexed branch selector.  This is a section of `p`, not a
stage cleavage over all branch objects. -/
structure BranchSelector where
  selector : P ⥤ X
  shadow_eq : selector ⋙ T.p = 𝟭 P
  preservesCartesian :
    ∀ {a b : P} (f : a ⟶ b),
      (𝟭 P).IsCartesian ((𝟭 P).map f) f →
        T.p.IsCartesian (T.p.map (selector.map f)) (selector.map f)

namespace BranchSelector

/-- The exact transported map equation of a branch selector. -/
theorem shadow_hom (β : T.BranchSelector) {a b : P} (f : a ⟶ b) :
    T.p.map (β.selector.map f) =
      eqToHom (Functor.congr_obj β.shadow_eq a) ≫ f ≫
        eqToHom (Functor.congr_obj β.shadow_eq b).symm :=
  Functor.congr_hom β.shadow_eq f

end BranchSelector

/-- A selected stage trajectory consists of a branch selector and a stage
cleavage over that selector.  Neither component follows from a global stage
cleavage over `X`. -/
structure StageTrajectory (α : PacketStage) where
  branch : T.BranchSelector
  stage : T.StageCleavage α branch.selector

end BranchStageTower
end VerificationKernel.Mechanics.Indexed
