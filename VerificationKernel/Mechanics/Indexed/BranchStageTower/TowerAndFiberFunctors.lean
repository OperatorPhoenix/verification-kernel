import VerificationKernel.Mechanics.Groupoid.ExtensionHomotopyFiber
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.EqToHom

/-!
# Branch-indexed packet-stage towers — Tower and Marked-Fiber Functors

Core three-stage tower structure (`PacketStage`, `VerticalSpecialization`, `BranchStageTower`),
marked point fibers, strict marked-fiber functors, and one-way pointwise/full-image propagation.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

universe vP vX vZ vU uP uX uZ uU

namespace VerificationKernel.Mechanics.Indexed

open VerificationKernel.Mechanics.Groupoid

/-! ## The strict three-stage tower -/

/-- The packet tower is not a temporal-horizon index. -/
inductive PacketStage
  | pkt
  | real
  | adm
  deriving DecidableEq, Repr

/-- A noninvertible arrow internal to one branch fiber.

The equality `baseEq` identifies the two parameter objects.  The image of the
arrow is then the transported identity `eqToHom baseEq`. -/
structure VerticalSpecialization
    {P : Type uP} [Category.{vP} P]
    {X : Type uX} [Category.{vX} X]
    (p : X ⥤ P) {x y : X} (f : x ⟶ y) : Prop where
  baseEq : p.obj x = p.obj y
  map_eq : p.map f = eqToHom baseEq
  nonIso : ¬ IsIso f

set_option linter.checkUnivs false in
/-- A strict packet / realization / admission tower over a branch fibration.

`stageCartesianProjects` is the load-bearing compatibility between the two
fibration levels: a cartesian stage arrow projects to the cartesian branch
arrow which is literally its image under the stage projection.

`stageSpecialization` is separately supplied doctrine data.  Its projection
law prevents it from being confused with parameter cartesianness. -/
structure BranchStageTower
    (P : Type uP) [Groupoid.{vP} P]
    (X : Type uX) [Category.{vX} X] where
  stage : PacketStage → Cat.{vZ, uZ}
  p : X ⥤ P
  branchFibered : p.IsFibered
  stageProjection : (α : PacketStage) → stage α ⥤ X
  stageOverParameterFibered :
    ∀ α, (stageProjection α ⋙ p).IsFibered
  stageCartesianProjects :
    ∀ (α) {z z' : stage α} {R S : P}
      (g : R ⟶ S) (f : z ⟶ z'),
      (stageProjection α ⋙ p).IsCartesian
          g f →
        p.IsCartesian g ((stageProjection α).map f)
  stageSpecialization :
    ∀ (α) {z z' : stage α}, (z ⟶ z') → Prop
  stageSpecialization_projects :
    ∀ (α) {z z' : stage α} (f : z ⟶ z'),
      stageSpecialization α f →
        VerticalSpecialization p ((stageProjection α).map f)
  realToPacket : stage .real ⥤ stage .pkt
  admToReal : stage .adm ⥤ stage .real
  realTriangle :
    realToPacket ⋙ stageProjection .pkt = stageProjection .real
  admTriangle :
    admToReal ⋙ stageProjection .real = stageProjection .adm
  realToPacket_cartesian :
    ∀ {z z' : stage .real} (f : z ⟶ z'),
      (stageProjection .real ⋙ p).IsCartesian
          ((stageProjection .real ⋙ p).map f) f →
        (stageProjection .pkt ⋙ p).IsCartesian
          ((stageProjection .pkt ⋙ p).map (realToPacket.map f))
          (realToPacket.map f)
  admToReal_cartesian :
    ∀ {z z' : stage .adm} (f : z ⟶ z'),
      (stageProjection .adm ⋙ p).IsCartesian
          ((stageProjection .adm ⋙ p).map f) f →
        (stageProjection .real ⋙ p).IsCartesian
          ((stageProjection .real ⋙ p).map (admToReal.map f))
          (admToReal.map f)
  realToPacket_specialization :
    ∀ {z z' : stage .real} (f : z ⟶ z'),
      stageSpecialization .real f →
        stageSpecialization .pkt (realToPacket.map f)
  admToReal_specialization :
    ∀ {z z' : stage .adm} (f : z ⟶ z'),
      stageSpecialization .adm f →
        stageSpecialization .real (admToReal.map f)

namespace BranchStageTower

variable {P : Type uP} [Groupoid.{vP} P]
variable {X : Type uX} [Category.{vX} X]

variable (T : BranchStageTower.{vP, vX, vZ, uP, uX, uZ} P X)

/-- Expose the branch-fibration proof as a local instance when it is needed. -/
instance branchFiberedInstance : T.p.IsFibered :=
  T.branchFibered

/-- Expose the selected stage-to-parameter fibration as a local instance. -/
instance stageOverParameterFiberedInstance (α : PacketStage) :
    (T.stageProjection α ⋙ T.p).IsFibered :=
  T.stageOverParameterFibered α

/-- Every selected base arrow has a cartesian stage lift, and its literal
stage shadow is a cartesian lift of the same base arrow in the branch
fibration. -/
theorem exists_stageCartesianLift_projects
    (α : PacketStage) (z : T.stage α) (R : P)
    (g : R ⟶ T.p.obj ((T.stageProjection α).obj z)) :
    ∃ (z' : T.stage α) (φ : z' ⟶ z),
      (T.stageProjection α ⋙ T.p).IsCartesian g φ ∧
        T.p.IsCartesian g ((T.stageProjection α).map φ) := by
  letI := T.stageOverParameterFibered α
  obtain ⟨z', φ, hφ⟩ := IsPreFibered.exists_isCartesian (T.stageProjection α ⋙ T.p) rfl g
  exact ⟨z', φ, hφ, T.stageCartesianProjects α g φ hφ⟩

/-- The marked point fiber at stage `α`, retaining an isomorphism from the
stage object's branch shadow to the selected branch object `x`. -/
abbrev stageFiber (α : PacketStage) (x : X) :=
  extensionHomotopyFiber (T.stageProjection α).core (Core.mk x)

/-- Projection from a literal marked fiber to the core of its stage
category. -/
abbrev stageFiberProjection (α : PacketStage) (x : X) :
    T.stageFiber α x ⥤ Core (T.stage α) :=
  CostructuredArrow.proj (T.stageProjection α).core (Core.mk x)

/-- The underlying branch isomorphism carried by a marked stage object. -/
def stageFiberBoundaryIso {α : PacketStage} {x : X}
    (e : T.stageFiber α x) :
    (T.stageProjection α).obj e.left.of ≅ x :=
  (extensionBoundaryIso e).hom.iso

/-- Pointwise formation at one specified branch. -/
def POINTWISE_FORMED (α : PacketStage) (x : X) : Prop :=
  Nonempty (T.stageFiber α x)

/-- Full pointwise image of one stage projection. -/
def FULL_IMAGE (α : PacketStage) : Prop :=
  ∀ x : X, T.POINTWISE_FORMED α x

/-- Labels for the four distinct formation predicates.  They are not a
mutually-exclusive status enumeration. -/
inductive StageFormationStatus
  | pointwiseFormed
  | fullImage
  | localFullCleavage
  | globalFullCleavage
  deriving DecidableEq, Repr

/-! ## Strict marked-fiber functors and one-way stage propagation -/

/-- A strict triangle `F ⋙ s₂ = s₁` induces a functor on the literal marked
iso-comma fibers. -/
def markedFiberMap
    {Z₁ Z₂ : Type uZ} [Category.{vZ} Z₁] [Category.{vZ} Z₂]
    (F : Z₁ ⥤ Z₂) (s₁ : Z₁ ⥤ X) (s₂ : Z₂ ⥤ X)
    (h : F ⋙ s₂ = s₁) (x : X) :
    extensionHomotopyFiber s₁.core (Core.mk x) ⥤
      extensionHomotopyFiber s₂.core (Core.mk x) := by
  subst s₁
  exact CostructuredArrow.pre F.core s₂.core (Core.mk x)

/-- Forget realization data while retaining the marked branch shadow. -/
def realFiberToPacket (x : X) :
    T.stageFiber .real x ⥤ T.stageFiber .pkt x :=
  markedFiberMap T.realToPacket
    (T.stageProjection .real) (T.stageProjection .pkt)
    T.realTriangle x

/-- Forget admission data while retaining the marked branch shadow. -/
def admFiberToReal (x : X) :
    T.stageFiber .adm x ⥤ T.stageFiber .real x :=
  markedFiberMap T.admToReal
    (T.stageProjection .adm) (T.stageProjection .real)
    T.admTriangle x

/-- An admitted marked object always gives a realized marked object. -/
theorem pointwise_adm_implies_real (x : X) :
    T.POINTWISE_FORMED .adm x → T.POINTWISE_FORMED .real x :=
  Nonempty.map (T.admFiberToReal x).obj

/-- A realized marked object always gives a packet marked object. -/
theorem pointwise_real_implies_packet (x : X) :
    T.POINTWISE_FORMED .real x → T.POINTWISE_FORMED .pkt x :=
  Nonempty.map (T.realFiberToPacket x).obj

/-- Pointwise formation propagates down the whole stage tower. -/
theorem pointwise_adm_implies_packet (x : X) :
    T.POINTWISE_FORMED .adm x → T.POINTWISE_FORMED .pkt x :=
  fun h => T.pointwise_real_implies_packet x (T.pointwise_adm_implies_real x h)

/-- Full image propagates from admission to realization. -/
theorem fullImage_adm_implies_real :
    T.FULL_IMAGE .adm → T.FULL_IMAGE .real :=
  fun h x => T.pointwise_adm_implies_real x (h x)

/-- Full image propagates from realization to packet. -/
theorem fullImage_real_implies_packet :
    T.FULL_IMAGE .real → T.FULL_IMAGE .pkt :=
  fun h x => T.pointwise_real_implies_packet x (h x)

/-- Every pointwise marked stage fiber is a groupoid because it is the
literal Unit 4 extension homotopy fiber of groupoid cores. -/
noncomputable instance stageFiberGroupoid (α : PacketStage) (x : X) :
    Groupoid (T.stageFiber α x) :=
  Groupoid.ofIsGroupoid

/-- The realization-lift problem over one marked packet object is again the
literal Unit 4 extension homotopy fiber. -/
abbrev realizationLiftFiber {x : X} (packet : T.stageFiber .pkt x) :=
  extensionHomotopyFiber (T.realFiberToPacket x) packet

/-- The admission-lift problem over one marked realization is the literal
Unit 4 extension homotopy fiber. -/
abbrev admissionLiftFiber {x : X} (realized : T.stageFiber .real x) :=
  extensionHomotopyFiber (T.admFiberToReal x) realized

/-- Realization lift existence is exactly nonemptiness of its marked
extension groupoid. -/
theorem realizationLift_exists_iff_nonempty {x : X}
    (packet : T.stageFiber .pkt x) :
    ExtensionExists (T.realFiberToPacket x) packet ↔
      Nonempty (T.realizationLiftFiber packet) :=
  extensionExists_iff_nonempty _ _

/-- Admission lift existence is exactly nonemptiness of its marked extension
groupoid. -/
theorem admissionLift_exists_iff_nonempty {x : X}
    (realized : T.stageFiber .real x) :
    ExtensionExists (T.admFiberToReal x) realized ↔
      Nonempty (T.admissionLiftFiber realized) :=
  extensionExists_iff_nonempty _ _

end BranchStageTower

end VerificationKernel.Mechanics.Indexed
