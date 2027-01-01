import VerificationKernel.Mechanics.Packet.CompletePacketRectangle.PresentationAndCellwiseRectangle

/-!
# Complete-packet rectangle: seam four-corner boundaries

Dependent formed-apex (`FormedApexPacketRectangleBoundary`) and undefined-seam
(`UndefinedSeamPacketRectangleBoundary`) boundary data for four-corner packet
rectangles.
-/

noncomputable section

universe uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core

variable
  {D : OutcomeDoctrine.{uDoctrine}} {G : GeneratorRoster D} {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
  {c : D.Color} {k : Type uScalar} [CommSemiring k]
  {A B C D' : CompletePacketPresentation.{uDoctrine, uState, uScalar, uOpen, uData, uAttach} (G := G) (O := O) c k}

/-- A formed-seam four-corner boundary exposing the literal apex comparison
carried by every edge.

The boundary is data only when all four already supplied endpoint formations
are formed.  It does not manufacture an apex from endpoint tag change.
-/
structure FormedApexPacketRectangleBoundary
    (top : A.Equivalence B)
    (right : B.Equivalence D')
    (left : A.Equivalence C)
    (bottom : C.Equivalence D') where
  apexA : A.SeamApex
  apexB : B.SeamApex
  apexC : C.SeamApex
  apexD : D'.SeamApex
  formationA_index :
    A.attachment.seam.formation = .formed apexA
  formationB_index :
    B.attachment.seam.formation = .formed apexB
  formationC_index :
    C.attachment.seam.formation = .formed apexC
  formationD_index :
    D'.attachment.seam.formation = .formed apexD
  presentationA :
    FormedSeamShadowPresentation
      A.attachment.shadow A.attachment.seam apexA
  presentationB :
    FormedSeamShadowPresentation
      B.attachment.shadow B.attachment.seam apexB
  presentationC :
    FormedSeamShadowPresentation
      C.attachment.shadow C.attachment.seam apexC
  presentationD :
    FormedSeamShadowPresentation
      D'.attachment.shadow D'.attachment.seam apexD
  presentationA_agrees :
    HEq A.attachment.seamPresentation
      (SeamFormationPresentation.formed apexA presentationA)
  presentationB_agrees :
    HEq B.attachment.seamPresentation
      (SeamFormationPresentation.formed apexB presentationB)
  presentationC_agrees :
    HEq C.attachment.seamPresentation
      (SeamFormationPresentation.formed apexC presentationC)
  presentationD_agrees :
    HEq D'.attachment.seamPresentation
      (SeamFormationPresentation.formed apexD presentationD)
  topEdge :
    ProvenanceApexEquivalence
      A.attachment.seam B.attachment.seam apexA apexB
      top.attachment.seam.requests
      top.attachment.seam.oldResults
      top.attachment.seam.newResults
  rightEdge :
    ProvenanceApexEquivalence
      B.attachment.seam D'.attachment.seam apexB apexD
      right.attachment.seam.requests
      right.attachment.seam.oldResults
      right.attachment.seam.newResults
  leftEdge :
    ProvenanceApexEquivalence
      A.attachment.seam C.attachment.seam apexA apexC
      left.attachment.seam.requests
      left.attachment.seam.oldResults
      left.attachment.seam.newResults
  bottomEdge :
    ProvenanceApexEquivalence
      C.attachment.seam D'.attachment.seam apexC apexD
      bottom.attachment.seam.requests
      bottom.attachment.seam.oldResults
      bottom.attachment.seam.newResults
  topFormation :
    HEq top.attachment.seam.formation
      (SeamFormationEquivalence.formed
        (reasons := top.attachment.seam.reasons)
        apexA apexB topEdge)
  rightFormation :
    HEq right.attachment.seam.formation
      (SeamFormationEquivalence.formed
        (reasons := right.attachment.seam.reasons)
        apexB apexD rightEdge)
  leftFormation :
    HEq left.attachment.seam.formation
      (SeamFormationEquivalence.formed
        (reasons := left.attachment.seam.reasons)
        apexA apexC leftEdge)
  bottomFormation :
    HEq bottom.attachment.seam.formation
      (SeamFormationEquivalence.formed
        (reasons := bottom.attachment.seam.reasons)
        apexC apexD bottomEdge)

/-- The corresponding explicit four-corner boundary when every endpoint
seam is undefined.

All four reasons and empty shadow-row witnesses remain visible.  Edge reason
maps are stated separately so that the endpoint presentations and the two
routes cannot drift apart.
-/
structure UndefinedSeamPacketRectangleBoundary
    (top : A.Equivalence B)
    (right : B.Equivalence D')
    (left : A.Equivalence C)
    (bottom : C.Equivalence D') where
  reasonA : A.attachment.seam.Reason
  reasonB : B.attachment.seam.Reason
  reasonC : C.attachment.seam.Reason
  reasonD : D'.attachment.seam.Reason
  emptyA : IsEmpty A.attachment.shadow.SeamRow
  emptyB : IsEmpty B.attachment.shadow.SeamRow
  emptyC : IsEmpty C.attachment.shadow.SeamRow
  emptyD : IsEmpty D'.attachment.shadow.SeamRow
  presentationA_agrees :
    HEq A.attachment.seamPresentation
      (SeamFormationPresentation.undefined reasonA emptyA)
  presentationB_agrees :
    HEq B.attachment.seamPresentation
      (SeamFormationPresentation.undefined reasonB emptyB)
  presentationC_agrees :
    HEq C.attachment.seamPresentation
      (SeamFormationPresentation.undefined reasonC emptyC)
  presentationD_agrees :
    HEq D'.attachment.seamPresentation
      (SeamFormationPresentation.undefined reasonD emptyD)
  topReason :
    top.attachment.seam.reasons reasonA = reasonB
  rightReason :
    right.attachment.seam.reasons reasonB = reasonD
  leftReason :
    left.attachment.seam.reasons reasonA = reasonC
  bottomReason :
    bottom.attachment.seam.reasons reasonC = reasonD
  topFormation :
    HEq top.attachment.seam.formation
      (SeamFormationEquivalence.undefined
        (requests := top.attachment.seam.requests)
        (oldResults := top.attachment.seam.oldResults)
        (newResults := top.attachment.seam.newResults)
        (reasons := top.attachment.seam.reasons)
        reasonA)
  rightFormation :
    HEq right.attachment.seam.formation
      (SeamFormationEquivalence.undefined
        (requests := right.attachment.seam.requests)
        (oldResults := right.attachment.seam.oldResults)
        (newResults := right.attachment.seam.newResults)
        (reasons := right.attachment.seam.reasons)
        reasonB)
  leftFormation :
    HEq left.attachment.seam.formation
      (SeamFormationEquivalence.undefined
        (requests := left.attachment.seam.requests)
        (oldResults := left.attachment.seam.oldResults)
        (newResults := left.attachment.seam.newResults)
        (reasons := left.attachment.seam.reasons)
        reasonA)
  bottomFormation :
    HEq bottom.attachment.seam.formation
      (SeamFormationEquivalence.undefined
        (requests := bottom.attachment.seam.requests)
        (oldResults := bottom.attachment.seam.oldResults)
        (newResults := bottom.attachment.seam.newResults)
        (reasons := bottom.attachment.seam.reasons)
        reasonC)

end VerificationKernel.Mechanics.Packet
