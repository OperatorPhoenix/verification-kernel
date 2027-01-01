import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence
import VerificationKernel.Mechanics.Packet.CompletePacketPasting
import VerificationKernel.Mechanics.Indexed.BranchStageTower
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Flat packet field: selected packet groupoids and indexed families

Selected complete-packet groupoids (`SelectedCompletePacketGroupoid`) and
parameter-indexed candidate families without a chosen global section
(`IndexedPacketFamily`).
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

universe
  vP vCandidate vPacket
  uP uCandidate uPacket uCompleteArrow uValue

namespace VerificationKernel.Mechanics.Indexed

open VerificationKernel.Mechanics.Packet

/-! ## Selected complete-packet groupoids -/

set_option linter.checkUnivs false in
set_option linter.unusedVariables false in
/-- A selected groupoid with a faithful typed representation of every hom.

`CompleteArrow source target` is not a token attached to a hom.  It has a
literal denotation back to the groupoid hom, a canonical lift of every hom,
and mutually inverse representation laws.  Its identity and composition
operations denote the actual categorical identity and composition, and the
canonical lifts preserve both strictly.

At a fixed packet doctrine, `CompleteArrow` may carry the corresponding
endpoint-indexed complete-packet equivalence together with its chosen
presentation.  The split denotation prevents a `PUnit` witness from silently
representing several distinct packet arrows.  No heterogeneous global sigma
of all packet doctrines is required. -/
structure SelectedCompletePacketGroupoid where
  base :
    BranchStageTower.SelectedGroupoid.{
      vPacket, uPacket}
  CompleteArrow :
    (source target : base) → Type uCompleteArrow
  denote :
    {source target : base} →
      CompleteArrow source target → (source ⟶ target)
  completeArrow :
    ∀ {source target : base} (f : source ⟶ target),
      CompleteArrow source target
  denote_completeArrow :
    ∀ {source target : base} (f : source ⟶ target),
      denote (completeArrow f) = f
  completeArrow_denote :
    ∀ {source target : base}
      (arrow : CompleteArrow source target),
      completeArrow (denote arrow) = arrow
  identity :
    ∀ source : base, CompleteArrow source source
  compose :
    ∀ {source middle target : base},
      CompleteArrow source middle →
        CompleteArrow middle target →
          CompleteArrow source target
  denote_identity :
    ∀ source : base,
      denote (identity source) = 𝟙 source
  denote_compose :
    ∀ {source middle target : base}
      (first : CompleteArrow source middle)
      (second : CompleteArrow middle target),
      denote (compose first second) =
        denote first ≫ denote second
  completeArrow_id :
    ∀ source : base,
      completeArrow (𝟙 source) = identity source
  completeArrow_comp :
    ∀ {source middle target : base}
      (first : source ⟶ middle) (second : middle ⟶ target),
      completeArrow (first ≫ second) =
        compose (completeArrow first) (completeArrow second)

instance SelectedCompletePacketGroupoid.coeSort :
    CoeSort
      (SelectedCompletePacketGroupoid.{
        vPacket, uPacket, uCompleteArrow})
      (Type uPacket) :=
  ⟨fun G => G.base⟩

instance SelectedCompletePacketGroupoid.groupoidInstance
    (G :
      SelectedCompletePacketGroupoid.{
        vPacket, uPacket, uCompleteArrow}) :
    Groupoid.{vPacket} G :=
  G.base.groupoid

namespace SelectedCompletePacketGroupoid

set_option linter.unusedVariables false in
/-- Bundle a faithful typed presentation of an already declared groupoid. -/
def of
    (C : Type uPacket) [Groupoid.{vPacket} C]
    (CompleteArrow : C → C → Type uCompleteArrow)
    (denote :
      {source target : C} →
        CompleteArrow source target → (source ⟶ target))
    (completeArrow :
      ∀ {source target : C} (f : source ⟶ target),
        CompleteArrow source target)
    (denote_completeArrow :
      ∀ {source target : C} (f : source ⟶ target),
        denote (completeArrow f) = f)
    (completeArrow_denote :
      ∀ {source target : C}
        (arrow : CompleteArrow source target),
        completeArrow (denote arrow) = arrow)
    (identity : ∀ source : C, CompleteArrow source source)
    (compose :
      ∀ {source middle target : C},
        CompleteArrow source middle →
          CompleteArrow middle target →
            CompleteArrow source target)
    (denote_identity :
      ∀ source : C, denote (identity source) = 𝟙 source)
    (denote_compose :
      ∀ {source middle target : C}
        (first : CompleteArrow source middle)
        (second : CompleteArrow middle target),
        denote (compose first second) =
          denote first ≫ denote second)
    (completeArrow_id :
      ∀ source : C,
        completeArrow (𝟙 source) = identity source)
    (completeArrow_comp :
      ∀ {source middle target : C}
        (first : source ⟶ middle) (second : middle ⟶ target),
        completeArrow (first ≫ second) =
          compose (completeArrow first) (completeArrow second)) :
    SelectedCompletePacketGroupoid.{
      vPacket, uPacket, uCompleteArrow} where
  base := BranchStageTower.SelectedGroupoid.of C
  CompleteArrow := CompleteArrow
  denote := denote
  completeArrow := completeArrow
  denote_completeArrow := denote_completeArrow
  completeArrow_denote := completeArrow_denote
  identity := identity
  compose := compose
  denote_identity := denote_identity
  denote_compose := denote_compose
  completeArrow_id := completeArrow_id
  completeArrow_comp := completeArrow_comp

end SelectedCompletePacketGroupoid

/-! ## Candidate families without a selected section -/

set_option linter.checkUnivs false in
/-- A parameter-indexed family of packet candidates.

There is intentionally no field of type
`(p : P) → candidate p`: formation of the candidate groupoids and selection
of a coherent packet section are different gates.

`TransportDeclared f` is an external arrow-indexed roster entry.  It records
that transport along `f` belongs to the selected doctrine; it does not say
that a functor of the same underlying type is mathematically impossible when
the entry is absent. -/
structure IndexedPacketFamily
    (P : Type uP) [Groupoid.{vP} P] where
  packet :
    P →
      SelectedCompletePacketGroupoid.{
        vPacket, uPacket, uCompleteArrow}
  candidate :
    P →
      BranchStageTower.SelectedGroupoid.{
        vCandidate, uCandidate}
  asPacket :
    (p : P) → candidate p ⥤ packet p
  TransportDeclared :
    {source target : P} → (source ⟶ target) → Prop

namespace IndexedPacketFamily

variable
    {P : Type uP} [Groupoid.{vP} P]
    (F :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P)

/-- A candidate arrow is interpreted by an arrow carrying the selected
typed complete-packet witness. -/
def completeArrowOfCandidate
    {p : P} {source target : F.candidate p}
    (f : source ⟶ target) :
    (F.packet p).CompleteArrow
      ((F.asPacket p).obj source)
      ((F.asPacket p).obj target) :=
  (F.packet p).completeArrow ((F.asPacket p).map f)

end IndexedPacketFamily

end VerificationKernel.Mechanics.Indexed
