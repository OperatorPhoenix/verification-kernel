import VerificationKernel.Mechanics.Indexed.BranchStageTower.CleavagesAndSelection

/-!
# Branch-indexed packet-stage towers — Descent Candidates and Towers

Bundled small groupoids (`SelectedGroupoid`), marked branch covers (`MarkedBranchCover`),
supplied finite descent candidates (`StageDescentCandidate`), and common-cover descent towers
(`StageDescentTower`).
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

/-! ## Supplied finite descent candidates and exact images -/

set_option linter.checkUnivs false in
/-- A small groupoid bundled without forgetting its chosen inverse
operation.  This avoids silently replacing a descent groupoid by a bare
category. -/
structure SelectedGroupoid where
  carrier : Type uZ
  groupoid : Groupoid.{vZ} carrier

instance SelectedGroupoid.coeSort :
    CoeSort (SelectedGroupoid.{vZ, uZ}) (Type uZ) :=
  ⟨SelectedGroupoid.carrier⟩

instance SelectedGroupoid.groupoidInstance
    (G : SelectedGroupoid.{vZ, uZ}) : Groupoid.{vZ} G :=
  G.groupoid

namespace SelectedGroupoid

/-- Bundle an already declared small groupoid. -/
def of (C : Type uZ) [Groupoid.{vZ} C] :
    SelectedGroupoid.{vZ, uZ} where
  carrier := C
  groupoid := inferInstance

end SelectedGroupoid

/-- A nonempty finite roster of declared observation charts for one marked
branch object.

At this Unit 5 boundary, `chartBranch i` is the supplied restriction
`x|_{Uᵢ}`.  It is deliberately *not* connected to `x` by a cartesian arrow in
`X`: parameter-cartesian arrows over the groupoid `P` are invertible, whereas
an observation-chart restriction need not be.  The typed restriction functors
in `StageDescentCandidate` below are the primitive doctrine data.  Unit 8 may
construct them from an actual Čech presentation. -/
structure MarkedBranchCover
    (T : BranchStageTower.{vP, vX, vZ, uP, uX, uZ} P X)
    (x : X) where
  Chart : Type uZ
  [chartFinite : Fintype Chart]
  [chartNonempty : Nonempty Chart]
  chartBranch : Chart → X

instance MarkedBranchCover.fintype
    {T : BranchStageTower.{vP, vX, vZ, uP, uX, uZ} P X} {x : X}
    (cover : T.MarkedBranchCover x) :
    Fintype cover.Chart :=
  cover.chartFinite

instance MarkedBranchCover.nonempty
    {T : BranchStageTower.{vP, vX, vZ, uP, uX, uZ} P X} {x : X}
    (cover : T.MarkedBranchCover x) :
    Nonempty cover.Chart :=
  cover.chartNonempty

/-- One supplied finite descent candidate over a marked global branch.

The global source is definitionally the literal Unit 4 marked fiber.
`chartRestriction i` is the supplied observation restriction from the marked
global fiber to the literal marked fiber over the declared chart branch; it is
not misidentified with either invertible parameter transport or a
noninvertible coefficient specialization.  Chart projections force a
descended object to carry an object in every literal chart fiber.  The
comparison ledger is a typed reader for all selected marks and separately
declared specialization comparisons.  Unit 8 may later construct these data
from a Čech groupoid; this unit only proves the consequences of a supplied
candidate. -/
structure StageDescentCandidate
    (α : PacketStage) (x : X) (cover : T.MarkedBranchCover x) where
  descent : SelectedGroupoid.{vZ, uZ}
  chartRestriction :
    (i : cover.Chart) →
      T.stageFiber α x ⥤ T.stageFiber α (cover.chartBranch i)
  chartProjection :
    (i : cover.Chart) →
      descent ⥤ T.stageFiber α (cover.chartBranch i)
  restriction : T.stageFiber α x ⥤ descent
  restriction_chart :
    ∀ i : cover.Chart,
      restriction ⋙ chartProjection i = chartRestriction i
  comparison : SelectedGroupoid.{vZ, uZ}
  stageComparison : T.stage α ⥤ comparison
  globalComparison : T.stageFiber α x ⥤ comparison
  chartComparison :
    (i : cover.Chart) →
      T.stageFiber α (cover.chartBranch i) ⥤ comparison
  descentComparison : descent ⥤ comparison
  globalComparison_stage :
    globalComparison =
      T.stageFiberProjection α x ⋙
        Core.inclusion (T.stage α) ⋙ stageComparison
  chartComparison_stage :
    ∀ i : cover.Chart,
      chartComparison i =
        T.stageFiberProjection α (cover.chartBranch i) ⋙
          Core.inclusion (T.stage α) ⋙ stageComparison
  chartRestriction_comparison :
    ∀ i : cover.Chart,
      chartRestriction i ⋙ chartComparison i = globalComparison
  chartProjection_comparison :
    ∀ i : cover.Chart,
      chartProjection i ⋙ chartComparison i = descentComparison
  restriction_comparison :
    restriction ⋙ descentComparison = globalComparison

namespace StageDescentCandidate

variable {T}
variable {α : PacketStage} {x : X}
variable {cover : T.MarkedBranchCover x}

/-- A separately declared specialization is read as a typed comparison
arrow by the candidate's full-stage comparison functor. -/
def SpecializationReading
    (D : T.StageDescentCandidate α x cover)
    {z z' : T.stage α} (f : z ⟶ z') : Prop :=
  T.stageSpecialization α f ∧
    Nonempty (D.stageComparison.obj z ⟶ D.stageComparison.obj z')

/-- Every declared specialization has its canonical comparison reading. -/
theorem stageSpecialization_has_reading
    (D : T.StageDescentCandidate α x cover)
    {z z' : T.stage α} (f : z ⟶ z')
    (h : T.stageSpecialization α f) :
    D.SpecializationReading f :=
  ⟨h, ⟨D.stageComparison.map f⟩⟩

/-- A genuine global marked stage object exists. -/
def Actual (_D : T.StageDescentCandidate α x cover) : Prop :=
  Nonempty (T.stageFiber α x)

/-- Every selected observation chart has a marked stage object. -/
def Local (_D : T.StageDescentCandidate α x cover) : Prop :=
  ∀ i : cover.Chart,
    Nonempty (T.stageFiber α (cover.chartBranch i))

/-- A compatible descended object exists. -/
def Descended (D : T.StageDescentCandidate α x cover) : Prop :=
  Nonempty D.descent

/-- Restriction sends an actual marked object to descent data. -/
theorem actual_implies_descended
    (D : T.StageDescentCandidate α x cover) :
    D.Actual → D.Descended :=
  Nonempty.map D.restriction.obj

/-- Forgetting compatibility through every chart projection gives local
nonemptiness. -/
theorem descended_implies_local
    (D : T.StageDescentCandidate α x cover) :
    D.Descended → D.Local :=
  fun ⟨d⟩ i => ⟨(D.chartProjection i).obj d⟩

/-- Effective restriction returns a descended object to the literal marked
global fiber. -/
theorem descended_implies_actual
    (D : T.StageDescentCandidate α x cover)
    [D.restriction.IsEquivalence] :
    D.Descended → D.Actual :=
  fun ⟨d⟩ => ⟨D.restriction.inv.obj d⟩

/-- Under effective restriction, actual and descended existence agree. -/
theorem actual_iff_descended
    (D : T.StageDescentCandidate α x cover)
    [D.restriction.IsEquivalence] :
    D.Actual ↔ D.Descended :=
  ⟨D.actual_implies_descended, D.descended_implies_actual⟩

end StageDescentCandidate

/-- A common-cover descent tower with the two one-way forgetful functors.
Its commuting laws retain both the global restriction and every literal
marked chart fiber. -/
structure StageDescentTower
    (x : X) (cover : T.MarkedBranchCover x) where
  packet : T.StageDescentCandidate .pkt x cover
  real : T.StageDescentCandidate .real x cover
  adm : T.StageDescentCandidate .adm x cover
  realToPacket : real.descent ⥤ packet.descent
  admToReal : adm.descent ⥤ real.descent
  realComparisonToPacket : real.comparison ⥤ packet.comparison
  admComparisonToReal : adm.comparison ⥤ real.comparison
  real_stageComparison :
    T.realToPacket ⋙ packet.stageComparison =
      real.stageComparison ⋙ realComparisonToPacket
  adm_stageComparison :
    T.admToReal ⋙ real.stageComparison =
      adm.stageComparison ⋙ admComparisonToReal
  real_restriction :
    real.restriction ⋙ realToPacket =
      T.realFiberToPacket x ⋙ packet.restriction
  adm_restriction :
    adm.restriction ⋙ admToReal =
      T.admFiberToReal x ⋙ real.restriction
  real_chart :
    ∀ i : cover.Chart,
      realToPacket ⋙ packet.chartProjection i =
        real.chartProjection i ⋙
          T.realFiberToPacket (cover.chartBranch i)
  adm_chart :
    ∀ i : cover.Chart,
      admToReal ⋙ real.chartProjection i =
        adm.chartProjection i ⋙
          T.admFiberToReal (cover.chartBranch i)
  real_globalComparison :
    real.globalComparison ⋙ realComparisonToPacket =
      T.realFiberToPacket x ⋙ packet.globalComparison
  adm_globalComparison :
    adm.globalComparison ⋙ admComparisonToReal =
      T.admFiberToReal x ⋙ real.globalComparison
  real_descentComparison :
    real.descentComparison ⋙ realComparisonToPacket =
      realToPacket ⋙ packet.descentComparison
  adm_descentComparison :
    adm.descentComparison ⋙ admComparisonToReal =
      admToReal ⋙ real.descentComparison
  real_chartComparison :
    ∀ i : cover.Chart,
      real.chartComparison i ⋙ realComparisonToPacket =
        T.realFiberToPacket (cover.chartBranch i) ⋙
          packet.chartComparison i
  adm_chartComparison :
    ∀ i : cover.Chart,
      adm.chartComparison i ⋙ admComparisonToReal =
        T.admFiberToReal (cover.chartBranch i) ⋙
          real.chartComparison i

namespace StageDescentTower

variable {T} {x : X} {cover : T.MarkedBranchCover x}

/-- Descended admission data forgets to descended realization data. -/
theorem descended_adm_implies_real
    (D : T.StageDescentTower x cover) :
    D.adm.Descended → D.real.Descended :=
  Nonempty.map D.admToReal.obj

/-- Descended realization data forgets to descended packet data. -/
theorem descended_real_implies_packet
    (D : T.StageDescentTower x cover) :
    D.real.Descended → D.packet.Descended :=
  Nonempty.map D.realToPacket.obj

/-- Descended admission data propagates through the whole stage tower. -/
theorem descended_adm_implies_packet
    (D : T.StageDescentTower x cover) :
    D.adm.Descended → D.packet.Descended :=
  fun h => D.descended_real_implies_packet (D.descended_adm_implies_real h)

/-- The realization lift groupoid over one descended packet section. -/
abbrev realizationDescendedLiftFiber
    (D : T.StageDescentTower x cover) (packet : D.packet.descent) :=
  extensionHomotopyFiber D.realToPacket packet

/-- The admission lift groupoid over one descended realization section. -/
abbrev admissionDescendedLiftFiber
    (D : T.StageDescentTower x cover) (realized : D.real.descent) :=
  extensionHomotopyFiber D.admToReal realized

/-- A descended packet section lifts exactly when its realization extension
groupoid is nonempty. -/
theorem realizationDescendedLift_exists_iff_nonempty
    (D : T.StageDescentTower x cover) (packet : D.packet.descent) :
    ExtensionExists D.realToPacket packet ↔
      Nonempty (D.realizationDescendedLiftFiber packet) :=
  extensionExists_iff_nonempty _ _

/-- A descended realization section lifts exactly when its admission
extension groupoid is nonempty. -/
theorem admissionDescendedLift_exists_iff_nonempty
    (D : T.StageDescentTower x cover) (realized : D.real.descent) :
    ExtensionExists D.admToReal realized ↔
      Nonempty (D.admissionDescendedLiftFiber realized) :=
  extensionExists_iff_nonempty _ _

end StageDescentTower

end BranchStageTower
end VerificationKernel.Mechanics.Indexed
