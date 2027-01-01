import VerificationKernel.Mechanics.Groupoid.ExtensionHomotopyFiberReturn

/-!
# Generic realization-row return

This module packages the exact categorical data needed for the realization
row of the Unit 10 ladder:

* global and descended realization groupoids;
* global and descended packet groupoids;
* the two realization-to-packet functors;
* an actual equivalence of realization groupoids;
* an actual equivalence of packet groupoids; and
* the load-bearing extension-pullback square

`realizationComparison.functor ⋙ descendedToPacket ≅
  globalToPacket ⋙ packetComparison.functor`.

For a separately supplied packet-boundary isomorphism from the transported
global packet to the descended packet, generic homotopy-fiber base change
then supplies both the full realization extension-fiber equivalence and its
object-level `ExtensionExists` criterion.

Realization incidence is deliberately absent from this package.  Neither the
square nor either equivalence is inferred from a cover, packet return, or
carrier-changing datum.  No admission or capstone result is asserted.
-/

noncomputable section

open CategoryTheory

universe
  vGlobalRealization vDescendedRealization
  vGlobalPacket vDescendedPacket
  uGlobalRealization uDescendedRealization
  uGlobalPacket uDescendedPacket

namespace VerificationKernel.Mechanics.Descent

variable
    {GlobalRealization : Type uGlobalRealization}
    [CategoryTheory.Groupoid.{vGlobalRealization} GlobalRealization]
    {DescendedRealization : Type uDescendedRealization}
    [CategoryTheory.Groupoid.{vDescendedRealization} DescendedRealization]
    {GlobalPacket : Type uGlobalPacket}
    [CategoryTheory.Groupoid.{vGlobalPacket} GlobalPacket]
    {DescendedPacket : Type uDescendedPacket}
    [CategoryTheory.Groupoid.{vDescendedPacket} DescendedPacket]

/-- Complete generic data for realization return across a selected
comparison.

The groupoids are explicit parameters.  All four functorial/equivalence
fields are supplied data, and `extensionPullback` has the orientation
required by costructured-arrow base change.  This structure contains no
realization-incidence certificate. -/
structure RealizationReturn where
  globalToPacket :
    GlobalRealization ⥤ GlobalPacket
  descendedToPacket :
    DescendedRealization ⥤ DescendedPacket
  realizationComparison :
    GlobalRealization ≌ DescendedRealization
  packetComparison :
    GlobalPacket ≌ DescendedPacket
  extensionPullback :
    realizationComparison.functor ⋙ descendedToPacket ≅
      globalToPacket ⋙ packetComparison.functor

namespace RealizationReturn

variable
    (R :
      RealizationReturn
        (GlobalRealization := GlobalRealization)
        (DescendedRealization := DescendedRealization)
        (GlobalPacket := GlobalPacket)
        (DescendedPacket := DescendedPacket))
    {globalBoundary : GlobalPacket}
    {descendedBoundary : DescendedPacket}

/-- Realization extension fibers return along the supplied comparison square
and boundary isomorphism.

The boundary orientation is
`packetComparison.functor.obj globalBoundary ≅ descendedBoundary`. -/
noncomputable def extensionFiberEquivalence
    (boundary :
      R.packetComparison.functor.obj globalBoundary ≅
        descendedBoundary) :
    VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiber
        R.globalToPacket globalBoundary ≌
      VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiber
        R.descendedToPacket descendedBoundary :=
  VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiberBaseChangeEquivalence
    R.realizationComparison.functor
    R.packetComparison.functor
    R.extensionPullback
    boundary

/-- Exact existence criterion induced by the retained realization
extension-fiber equivalence. -/
theorem extensionExists_iff
    (boundary :
      R.packetComparison.functor.obj globalBoundary ≅
        descendedBoundary) :
    VerificationKernel.Mechanics.Groupoid.ExtensionExists
        R.globalToPacket globalBoundary ↔
      VerificationKernel.Mechanics.Groupoid.ExtensionExists
        R.descendedToPacket descendedBoundary :=
  VerificationKernel.Mechanics.Groupoid.extensionExists_baseChange_iff
    R.realizationComparison.functor
    R.packetComparison.functor
    R.extensionPullback
    boundary

end RealizationReturn

end VerificationKernel.Mechanics.Descent
