import VerificationKernel.Mechanics.Transport.ReceiptGraph
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Fixed-request support-birth seams

F3 Unit 7.  Two declaration endpoints are compared on one unchanged request
carrier.  The LIVE-support inclusion, the endpoint tag-change locus, an
ordinary tag-preserving full square, and a separately supplied
provenance-bearing apex are kept as different objects.

The final section contains only the finite complete-support function algebra
and finite free-support module attached to a singleton support complement.
It does not construct or transport a selected cyclic future module, marked
packet algebra, path, recovery, or complete packet.
-/

noncomputable section

universe
  uTag uPayload uRequest uOldLive uNewLive
  uRow uOldProvenance uNewProvenance uReason uCandidate uScalar

namespace VerificationKernel.Mechanics.Transport

/-! ## Endpoint tags and LIVE support -/

/-- The endpoint tag forgets a LIVE value and a nonlive payload, while
retaining the LIVE/nonlive coproduct summand and the exact nonlive tag. -/
inductive ErasedResultTag
    (N : NonliveSignature.{uTag, uPayload}) :
    Type uTag where
  | live
  | nonlive (tag : N.Tag)

namespace TypedResult

/-- Erase endpoint values and payloads but retain the exact outcome tag. -/
def erasedTag
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uOldLive} :
    TypedResult N Y → ErasedResultTag N
  | .live _ => .live
  | .nonlive tag _ => .nonlive tag

@[simp] theorem erasedTag_live
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uOldLive}
    (y : Y) :
    erasedTag (.live y : TypedResult N Y) =
      ErasedResultTag.live :=
  rfl

@[simp] theorem erasedTag_nonlive
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uOldLive}
    (tag : N.Tag)
    (payload : N.Payload tag) :
    erasedTag (.nonlive tag payload : TypedResult N Y) =
      ErasedResultTag.nonlive tag :=
  rfl

/-- Mapping a LIVE value cannot change the erased result tag. -/
@[simp] theorem erasedTag_map
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uOldLive}
    {Z : Type uNewLive}
    (f : Y → Z)
    (result : TypedResult N Y) :
    erasedTag (map f result) = erasedTag result := by
  cases result <;> rfl

/-- A result is LIVE exactly when it has a supplied LIVE value. -/
def IsLive
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uOldLive}
    (result : TypedResult N Y) :
    Prop :=
  ∃ y, result = .live y

@[simp] theorem isLive_live
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uOldLive}
    (y : Y) :
    IsLive (.live y : TypedResult N Y) :=
  ⟨y, rfl⟩

@[simp] theorem not_isLive_nonlive
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uOldLive}
    (tag : N.Tag)
    (payload : N.Payload tag) :
    ¬ IsLive (.nonlive tag payload : TypedResult N Y) := by
  rintro ⟨y, equality⟩
  cases equality

/-- LIVE membership is decidable by inspecting the supplied result; no
representative choice is involved. -/
instance instDecidableIsLive
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uOldLive}
    (result : TypedResult N Y) :
    Decidable (IsLive result) := by
  cases result with
  | live y =>
      exact isTrue ⟨y, rfl⟩
  | nonlive tag payload =>
      exact isFalse (not_isLive_nonlive tag payload)

theorem isLive_map_iff
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uOldLive}
    {Z : Type uNewLive}
    (f : Y → Z)
    (result : TypedResult N Y) :
    IsLive (map f result) ↔ IsLive result := by
  cases result with
  | live y =>
      exact ⟨fun _ => ⟨y, rfl⟩, fun _ => ⟨f y, rfl⟩⟩
  | nonlive tag payload =>
      simp only [map_nonlive]
      exact
        ⟨fun live => (not_isLive_nonlive tag payload live).elim,
          fun live => (not_isLive_nonlive tag payload live).elim⟩

end TypedResult

/-! ## One fixed-request endpoint comparison -/

/-- Two endpoint functions on the same request carrier, together with the
supplied LIVE-value map which is exact on every old LIVE request.

`common_exact` is restricted to old LIVE support.  It does not assert a full
square across a support-birth key. -/
structure SupportBirthComparison
    (N : NonliveSignature.{uTag, uPayload})
    (K : Type uRequest)
    (OldLive : Type uOldLive)
    (NewLive : Type uNewLive) where
  oldEndpoint : K → TypedResult N OldLive
  newEndpoint : K → TypedResult N NewLive
  liveMap : OldLive → NewLive
  common_exact :
    ∀ q,
      TypedResult.IsLive (oldEndpoint q) →
        TypedResult.map liveMap (oldEndpoint q) =
          newEndpoint q

namespace SupportBirthComparison

variable
    {N : NonliveSignature.{uTag, uPayload}}
    {K : Type uRequest}
    {OldLive : Type uOldLive}
    {NewLive : Type uNewLive}
    (C : SupportBirthComparison N K OldLive NewLive)

/-- The old LIVE support, as request keys carrying an old LIVE witness. -/
abbrev OldLiveSupport :=
  {q : K // TypedResult.IsLive (C.oldEndpoint q)}

/-- The new LIVE support, as request keys carrying a new LIVE witness. -/
abbrev NewLiveSupport :=
  {q : K // TypedResult.IsLive (C.newEndpoint q)}

/-- Exactness on old LIVE support proves new LIVE membership without
exporting any selected LIVE representative. -/
theorem oldLive_implies_newLive
    (q : K) :
    TypedResult.IsLive (C.oldEndpoint q) →
      TypedResult.IsLive (C.newEndpoint q) := by
  rintro ⟨value, realizes⟩
  refine ⟨C.liveMap value, ?_⟩
  simpa [realizes] using
    (C.common_exact q ⟨value, realizes⟩).symm

/-- The supplied common LIVE comparison induces the identity-on-request-key
support inclusion. -/
def liveSupportInclusion :
    C.OldLiveSupport ↪ C.NewLiveSupport where
  toFun q :=
    ⟨q.1, C.oldLive_implies_newLive q.1 q.2⟩
  inj' := by
    intro left right equality
    have keys : left.1 = right.1 :=
      congrArg
        (fun q : C.NewLiveSupport => q.1)
        equality
    exact Subtype.ext keys

@[simp] theorem liveSupportInclusion_key
    (q : C.OldLiveSupport) :
    (C.liveSupportInclusion q).1 = q.1 :=
  rfl

/-- The endpoint tag-change locus is computed from the endpoints alone. -/
def EndpointChangeLocus : Set K :=
  {q |
    TypedResult.erasedTag (C.oldEndpoint q) ≠
      TypedResult.erasedTag (C.newEndpoint q)}

/-- An ordinary full square uses only the supplied LIVE-value map and
identity transport of every nonlive tag and payload. -/
def FullSquare : Prop :=
  ∀ q,
    TypedResult.map C.liveMap (C.oldEndpoint q) =
      C.newEndpoint q

/-- Every ordinary full square has an empty endpoint tag-change locus. -/
theorem tag_eq_of_fullSquare
    (square : C.FullSquare)
    (q : K) :
    TypedResult.erasedTag (C.oldEndpoint q) =
      TypedResult.erasedTag (C.newEndpoint q) := by
  rw [← square q, TypedResult.erasedTag_map]

/-- An ordinary full square forces the endpoint tag-change locus to be
literally empty. -/
theorem endpointChangeLocus_eq_empty_of_fullSquare
    (square : C.FullSquare) :
    C.EndpointChangeLocus = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro q changes
  exact changes (C.tag_eq_of_fullSquare square q)

/-- A supplied old nonlive outcome and new LIVE outcome at one request key
rule out an ordinary full square, choice freely. -/
theorem old_nonlive_new_live_forbids_fullSquare
    (q : K)
    (tag : N.Tag)
    (payload : N.Payload tag)
    (newValue : NewLive)
    (old_nonlive :
      C.oldEndpoint q = .nonlive tag payload)
    (new_live :
      C.newEndpoint q = .live newValue) :
    ¬ C.FullSquare := by
  intro square
  have equality := square q
  rw [old_nonlive, new_live] at equality
  cases equality

/-- At an explicitly nonlive old endpoint there is no old LIVE witness. -/
theorem no_old_live_witness
    (q : K)
    (tag : N.Tag)
    (payload : N.Payload tag)
    (old_nonlive :
      C.oldEndpoint q = .nonlive tag payload) :
    ¬ TypedResult.IsLive (C.oldEndpoint q) := by
  rw [old_nonlive]
  exact TypedResult.not_isLive_nonlive tag payload

/-! ## A separately supplied provenance apex -/

set_option linter.checkUnivs false in
/-- A comparison apex is supplied independently of the endpoint functions.
Each row retains separately typed old and new provenance, its common request
key, and both outcome projections.  The endpoint-matching laws do not turn a
row into a function from its old outcome to its new outcome. -/
structure ProvenanceApex where
  Row : Type uRow
  key : Row → K
  oldProjection : Row → TypedResult N OldLive
  newProjection : Row → TypedResult N NewLive
  OldProvenance : Row → Type uOldProvenance
  NewProvenance : Row → Type uNewProvenance
  oldProvenance : (row : Row) → OldProvenance row
  newProvenance : (row : Row) → NewProvenance row
  old_matches :
    ∀ row, oldProjection row = C.oldEndpoint (key row)
  new_matches :
    ∀ row, newProjection row = C.newEndpoint (key row)

namespace ProvenanceApex

variable
    (A : ProvenanceApex C)

/-- Rows whose two supplied projections have different erased tags. -/
def ChangeRows : Set A.Row :=
  {row |
    TypedResult.erasedTag (A.oldProjection row) ≠
      TypedResult.erasedTag (A.newProjection row)}

/-- The witnessed seam is the request-key image of the apex change rows.
It is defined only from a supplied apex. -/
def WitnessedSeam : Set K :=
  A.key '' A.ChangeRows

/-- A witnessed seam key is necessarily an endpoint tag-change key.  The
converse is intentionally absent: endpoint comparison cannot manufacture
an apex row or its provenance. -/
theorem witnessedSeam_subset_endpointChangeLocus :
    A.WitnessedSeam ⊆ C.EndpointChangeLocus := by
  rintro q ⟨row, row_changes, rfl⟩
  change
    TypedResult.erasedTag (A.oldProjection row) ≠
      TypedResult.erasedTag (A.newProjection row)
    at row_changes
  change
    TypedResult.erasedTag (C.oldEndpoint (A.key row)) ≠
      TypedResult.erasedTag (C.newEndpoint (A.key row))
  simpa [A.old_matches row, A.new_matches row] using row_changes

end ProvenanceApex

end SupportBirthComparison

/-- Explicit formation state for a witnessed seam.  An unavailable apex
retains an `undefined` reason; no function in this file turns that state into
an empty seam. -/
inductive SeamFormation
    (Reason : Type uReason)
    (Candidate : Type uCandidate) :
    Type (max uReason uCandidate) where
  | undefined (reason : Reason)
  | formed (candidate : Candidate)

set_option linter.checkUnivs false in
/-- Formation status specialized to the actual provenance-apex candidate.
The row and provenance universes remain explicit; `undefined` therefore
cannot be confused with a formed apex whose witnessed seam happens to be
empty. -/
abbrev WitnessedSeamFormation
    {N : NonliveSignature.{uTag, uPayload}}
    {K : Type uRequest}
    {OldLive : Type uOldLive}
    {NewLive : Type uNewLive}
    (C : SupportBirthComparison N K OldLive NewLive)
    (Reason : Type uReason) :=
  SeamFormation Reason
    (SupportBirthComparison.ProvenanceApex.{
      uTag, uPayload, uRequest, uOldLive, uNewLive,
      uRow, uOldProvenance, uNewProvenance
    } C)

/-! ## Finite singleton-complement complete-support shadows -/

/-- Exact singleton-complement data for the two LIVE supports.  The common
comparison already supplies old-to-new support inclusion; these fields state
that `born` is new-LIVE, not old-LIVE, and is the only such key. -/
structure SingletonSupportBirth
    {N : NonliveSignature.{uTag, uPayload}}
    {K : Type uRequest}
    {OldLive : Type uOldLive}
    {NewLive : Type uNewLive}
    (C : SupportBirthComparison N K OldLive NewLive) where
  born : K
  old_not_live :
    ¬ TypedResult.IsLive (C.oldEndpoint born)
  new_live :
    TypedResult.IsLive (C.newEndpoint born)
  only_born :
    ∀ q,
      TypedResult.IsLive (C.newEndpoint q) →
        ¬ TypedResult.IsLive (C.oldEndpoint q) →
          q = born

namespace SupportBirthComparison

variable
    {N : NonliveSignature.{uTag, uPayload}}
    {K : Type uRequest}
    {OldLive : Type uOldLive}
    {NewLive : Type uNewLive}
    (C : SupportBirthComparison N K OldLive NewLive)

section FiniteCompleteSupport

-- Finiteness is an intentional scope guard even for pointwise lemmas whose
-- proofs do not consume enumeration.
set_option linter.unusedSectionVars false

variable
    [Fintype K]
    [DecidableEq K]
    (k : Type uScalar)
    [Field k]

/-- Contravariant restriction of the complete finite LIVE-support function
algebra along the identity-on-key support inclusion. -/
def completeRestriction :
    (C.NewLiveSupport → k) →ₐ[k]
      (C.OldLiveSupport → k) where
  toFun function request :=
    function (C.liveSupportInclusion request)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Linear zero extension from the old LIVE support to the new LIVE support.
This is a splitting of restriction as a linear map, not a unital algebra
section. -/
def zeroExtension :
    (C.OldLiveSupport → k) →ₗ[k]
      (C.NewLiveSupport → k) where
  toFun function request :=
    if old_live :
        TypedResult.IsLive (C.oldEndpoint request.1) then
      function ⟨request.1, old_live⟩
    else
      0
  map_add' := by
    intro left right
    funext request
    by_cases old_live :
        TypedResult.IsLive (C.oldEndpoint request.1)
    · simp [old_live]
    · simp [old_live]
  map_smul' := by
    intro scalar function
    funext request
    by_cases old_live :
        TypedResult.IsLive (C.oldEndpoint request.1)
    · simp [old_live]
    · simp [old_live]

/-- Restriction after zero extension is the identity on complete old-support
functions. -/
@[simp] theorem completeRestriction_zeroExtension
    (function : C.OldLiveSupport → k) :
    C.completeRestriction k (C.zeroExtension k function) =
      function := by
  funext request
  simp [completeRestriction, zeroExtension, request.2]

/-- The finite free-support inclusion is injective because restriction is its
explicit left inverse. -/
theorem zeroExtension_injective :
    Function.Injective (C.zeroExtension k) := by
  intro left right equality
  have restricted_equality :=
    congrArg
      (fun function => C.completeRestriction k function)
      equality
  simpa using restricted_equality

/-- Restriction of complete support functions is surjective. -/
theorem completeRestriction_surjective :
    Function.Surjective (C.completeRestriction k) := by
  intro function
  exact
    ⟨C.zeroExtension k function,
      C.completeRestriction_zeroExtension k function⟩

end FiniteCompleteSupport

end SupportBirthComparison

namespace SingletonSupportBirth

variable
    {N : NonliveSignature.{uTag, uPayload}}
    {K : Type uRequest}
    {OldLive : Type uOldLive}
    {NewLive : Type uNewLive}
    {C : SupportBirthComparison N K OldLive NewLive}
    (B : SingletonSupportBirth C)

/-- The born key as an element of the new LIVE support. -/
def bornSupport :
    C.NewLiveSupport :=
  ⟨B.born, B.new_live⟩

section FiniteCompleteSupport

-- Finiteness is an intentional scope guard even for pointwise lemmas whose
-- proofs do not consume enumeration.
set_option linter.unusedSectionVars false

variable
    [Fintype K]
    [DecidableEq K]
    (k : Type uScalar)
    [Field k]

/-- The complete-support one-hot detector of the born key. -/
def oneHot :
    C.NewLiveSupport → k :=
  fun request =>
    if request = B.bornSupport then 1 else 0

@[simp] theorem oneHot_bornSupport :
    B.oneHot k B.bornSupport = 1 := by
  simp [oneHot]

/-- The born one-hot is an idempotent in the complete support algebra. -/
theorem oneHot_idempotent :
    B.oneHot k * B.oneHot k = B.oneHot k := by
  funext request
  by_cases equality : request = B.bornSupport
  · simp [oneHot, equality]
  · simp [oneHot, equality]

/-- An old support key cannot equal the born new support key. -/
theorem inclusion_ne_bornSupport
    (request : C.OldLiveSupport) :
    C.liveSupportInclusion request ≠ B.bornSupport := by
  intro equality
  have key_equality : request.1 = B.born :=
    congrArg Subtype.val equality
  apply B.old_not_live
  simpa [key_equality] using request.2

/-- The born one-hot restricts to zero on the old LIVE support. -/
@[simp] theorem completeRestriction_oneHot :
    C.completeRestriction k (B.oneHot k) = 0 := by
  funext request
  simp [
    SupportBirthComparison.completeRestriction,
    oneHot,
    B.inclusion_ne_bornSupport request
  ]

/-- Every complete new-support function in the restriction kernel is a
unique scalar multiple of the born one-hot, and conversely. -/
theorem mem_completeRestriction_ker_iff
    (function : C.NewLiveSupport → k) :
    function ∈
        LinearMap.ker (C.completeRestriction k).toLinearMap ↔
      ∃ scalar : k, scalar • B.oneHot k = function := by
  constructor
  · intro in_kernel
    have restricted_zero :
        C.completeRestriction k function = 0 :=
      LinearMap.mem_ker.mp in_kernel
    refine ⟨function B.bornSupport, ?_⟩
    funext request
    by_cases is_born : request = B.bornSupport
    · subst request
      simp [oneHot]
    · have old_live :
          TypedResult.IsLive
            (C.oldEndpoint request.1) := by
        by_contra not_old_live
        have key_equality :=
          B.only_born request.1 request.2 not_old_live
        apply is_born
        exact Subtype.ext key_equality
      have value_zero :=
        congrFun restricted_zero
          (⟨request.1, old_live⟩ :
            C.OldLiveSupport)
      have included_request :
          C.liveSupportInclusion
              (⟨request.1, old_live⟩ :
                C.OldLiveSupport) =
            request :=
        Subtype.ext rfl
      change
        function
            (C.liveSupportInclusion
              (⟨request.1, old_live⟩ :
                C.OldLiveSupport)) =
          0
        at value_zero
      rw [included_request] at value_zero
      simp [oneHot, is_born, value_zero]
  · rintro ⟨scalar, rfl⟩
    apply LinearMap.mem_ker.mpr
    simp

/-- The complete-support restriction kernel is exactly the submodule
generated by the born one-hot. -/
theorem completeRestriction_ker :
    LinearMap.ker (C.completeRestriction k).toLinearMap =
      k ∙ B.oneHot k := by
  ext function
  rw [
    B.mem_completeRestriction_ker_iff k,
    Submodule.mem_span_singleton
  ]

include B

/-- The linear zero-extension splitting is not unital when the complement is
proper: it sends the old unit to zero at the born key. -/
theorem zeroExtension_one_ne_one :
    C.zeroExtension k
        (1 : C.OldLiveSupport → k) ≠
      (1 : C.NewLiveSupport → k) := by
  intro equality
  have at_born := congrFun equality B.bornSupport
  change
    (if old_live :
        TypedResult.IsLive (C.oldEndpoint B.born) then
      (1 : C.OldLiveSupport → k)
        ⟨B.born, old_live⟩
    else
      0) =
      (1 : k)
    at at_born
  rw [dif_neg B.old_not_live] at at_born
  exact zero_ne_one at_born

omit B

/-- Finite free-support covariant inclusion.  For finite supports, functions
are the free coordinate modules; this map sends every old basis coordinate
to the identically keyed new coordinate and vanishes on the complement. -/
abbrev freeSupportInclusion :
    (C.OldLiveSupport → k) →ₗ[k]
      (C.NewLiveSupport → k) :=
  C.zeroExtension k

/-- The finite free-support inclusion is injective. -/
theorem freeSupportInclusion_injective :
    Function.Injective
      (freeSupportInclusion (C := C) k) :=
  C.zeroExtension_injective k

include B

/-- Evaluation at the born coordinate. -/
def bornCoefficient :
    (C.NewLiveSupport → k) →ₗ[k] k where
  toFun function := function B.bornSupport
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Born-coordinate evaluation is onto. -/
theorem bornCoefficient_surjective :
    Function.Surjective (B.bornCoefficient k) := by
  intro scalar
  refine ⟨scalar • B.oneHot k, ?_⟩
  simp [bornCoefficient]

/-- If the born coefficient vanishes, restriction followed by zero extension
recovers the whole complete-support function. -/
theorem zeroExtension_restriction_of_bornCoefficient_zero
    (function : C.NewLiveSupport → k)
    (born_zero : B.bornCoefficient k function = 0) :
    C.zeroExtension k (C.completeRestriction k function) =
      function := by
  funext request
  by_cases old_live :
      TypedResult.IsLive (C.oldEndpoint request.1)
  · change
      (if old_live' :
          TypedResult.IsLive
            (C.oldEndpoint request.1) then
        function
          (C.liveSupportInclusion
            (⟨request.1, old_live'⟩ :
              C.OldLiveSupport))
      else
        0) =
        function request
    rw [dif_pos old_live]
    congr 1
  · have key_equality :=
      B.only_born request.1 request.2 old_live
    have request_equality :
        request = B.bornSupport :=
      Subtype.ext key_equality
    rw [request_equality]
    change
      (if old_live' :
          TypedResult.IsLive
            (C.oldEndpoint B.born) then
        C.completeRestriction k function
          (⟨B.born, old_live'⟩ :
            C.OldLiveSupport)
      else
        0) =
        function B.bornSupport
    rw [dif_neg B.old_not_live]
    change function B.bornSupport = 0 at born_zero
    exact born_zero.symm

/-- The free-support inclusion range is exactly the kernel of born-coordinate
evaluation. -/
theorem bornCoefficient_ker_eq_freeSupportInclusion_range :
    LinearMap.ker (B.bornCoefficient k) =
      LinearMap.range
        (freeSupportInclusion (C := C) k) := by
  ext function
  constructor
  · intro in_kernel
    have born_zero :
        B.bornCoefficient k function = 0 :=
      LinearMap.mem_ker.mp in_kernel
    refine
      ⟨C.completeRestriction k function, ?_⟩
    exact
      B.zeroExtension_restriction_of_bornCoefficient_zero
        k function born_zero
  · rintro ⟨old_function, rfl⟩
    apply LinearMap.mem_ker.mpr
    change
      C.zeroExtension k old_function B.bornSupport = 0
    change
      (if old_live :
          TypedResult.IsLive (C.oldEndpoint B.born) then
        old_function ⟨B.born, old_live⟩
      else
        0) =
        0
    rw [dif_neg B.old_not_live]

/-- The actual cokernel of the finite free-support inclusion is linearly
equivalent to the one-dimensional born coordinate. -/
def freeSupportCokernelEquiv :
    ((C.NewLiveSupport → k) ⧸
        LinearMap.range
          (freeSupportInclusion (C := C) k)) ≃ₗ[k]
      k := by
  let equivalence :=
    (B.bornCoefficient k).quotKerEquivOfSurjective
      (B.bornCoefficient_surjective k)
  rw [
    B.bornCoefficient_ker_eq_freeSupportInclusion_range k
  ] at equivalence
  exact equivalence

/-- The finite free-support cokernel has rank one. -/
theorem freeSupportCokernel_finrank :
    Module.finrank k
        ((C.NewLiveSupport → k) ⧸
          LinearMap.range
            (freeSupportInclusion (C := C) k)) =
      1 := by
  rw [
    LinearEquiv.finrank_eq
      (B.freeSupportCokernelEquiv k),
    CommSemiring.finrank_self
  ]

end FiniteCompleteSupport

end SingletonSupportBirth

end VerificationKernel.Mechanics.Transport
