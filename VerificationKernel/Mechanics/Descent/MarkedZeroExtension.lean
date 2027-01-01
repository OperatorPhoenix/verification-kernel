import VerificationKernel.Mechanics.Topology.BooleanGuardStone
import Mathlib.Algebra.Ring.Pi

/-!
# Marked zero-extended pullbacks

F3 Unit 12, subproof 2 only.  This file bridges the concrete Boolean
partial-pullback data of Unit 8 to the marked algebraic pullback

```
G♯ f (x) = if x lies in the admitted domain then f (G x) else 0.
```

The admitted-domain guard remains separate data.  The outside value `0` is
an algebraic extension convention; it is not a refusal, termination, or
outcome label.

Domain membership is equipped with an explicit decision procedure.  No
classical pointwise split is hidden in the definition.  The abstract
results require no finite carrier, finite guard algebra, decidable equality
on carriers, or quotient representative.  Decidable target equality is
assumed only by the explicitly marked missed-target noninjectivity
certificate.

This file proves only the zero-extended function calculus.  It does not
perform atom patching, assemble packet cells, or assert operation-closure
and descent interchange.
-/

open Function

universe uX uY uZ uK uB₀ uB₁ uB₂

namespace VerificationKernel.Mechanics.Descent

open VerificationKernel.Mechanics.Topology

/-- A Unit 8 admitted guard map together with an explicit decision
procedure for its marked domain.

The mark is still `P.domain`; the extra field supplies only the
pointwise decision needed to define a literal zero extension. -/
structure MarkedAdmittedGuardMap
    {X : Type uX}
    {Y : Type uY}
    (Bsrc : ConcreteGuardAlgebra X)
    (Btgt : ConcreteGuardAlgebra Y)
    (P : PartialBooleanPullback Bsrc Btgt) where
  toAdmittedGuardMap : AdmittedGuardMap Bsrc Btgt P
  domainDecidable :
    ∀ x : X,
      Decidable
        (x ∈ ((P.domain : Bsrc) : Set X))

/-- Canonical noncomputable presentation of any Unit 8 admitted map.

This uses classical excluded middle only to decide the already supplied
domain predicate pointwise.  It adds no mathematical condition to the
admitted map.  The zero-extended function is proved below to be independent
of which decision procedure presents that predicate. -/
noncomputable def MarkedAdmittedGuardMap.ofAdmitted
    {X : Type uX}
    {Y : Type uY}
    {Bsrc : ConcreteGuardAlgebra X}
    {Btgt : ConcreteGuardAlgebra Y}
    {P : PartialBooleanPullback Bsrc Btgt}
    (A : AdmittedGuardMap Bsrc Btgt P) :
    MarkedAdmittedGuardMap Bsrc Btgt P where
  toAdmittedGuardMap := A
  domainDecidable := by
    classical
    exact fun _ => inferInstance

namespace MarkedAdmittedGuardMap

variable
    {X : Type uX}
    {Y : Type uY}
    {Z : Type uZ}
    {Bsrc : ConcreteGuardAlgebra X}
    {Bmid : ConcreteGuardAlgebra Y}
    {Btgt : ConcreteGuardAlgebra Z}
    {P : PartialBooleanPullback Bsrc Bmid}
    {Q : PartialBooleanPullback Bmid Btgt}

/-- The actual admitted-domain subtype. -/
abbrev Domain
    (G : MarkedAdmittedGuardMap Bsrc Bmid P) :=
  G.toAdmittedGuardMap.Domain

/-- The native partial operation on the admitted-domain subtype. -/
abbrev nativeMap
    (G : MarkedAdmittedGuardMap Bsrc Bmid P) :
    G.Domain → Y :=
  G.toAdmittedGuardMap.map

/-- The domain mark, retained independently of all zero-extended
function values. -/
def domainMark
    (_G : MarkedAdmittedGuardMap Bsrc Bmid P) :
    Bsrc :=
  P.domain

@[simp]
theorem domainMark_eq
    (G : MarkedAdmittedGuardMap Bsrc Bmid P) :
    G.domainMark = P.domain :=
  rfl

/-- Marked zero-extended pullback of a scalar-valued target function. -/
def zeroExtended
    {𝕜 : Type uK}
    [Zero 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (f : Y → 𝕜) :
    X → 𝕜 :=
  fun x =>
    letI :
        Decidable
          (x ∈ ((P.domain : Bsrc) : Set X)) :=
      G.domainDecidable x
    if hx : x ∈ ((P.domain : Bsrc) : Set X) then
      f (G.nativeMap ⟨x, hx⟩)
    else
      0

/-- Inside the marked domain, zero extension is native pullback. -/
@[simp]
theorem zeroExtended_of_mem
    {𝕜 : Type uK}
    [Zero 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (f : Y → 𝕜)
    (x : X)
    (hx : x ∈ ((P.domain : Bsrc) : Set X)) :
    G.zeroExtended f x =
      f (G.nativeMap ⟨x, hx⟩) := by
  simp [zeroExtended, hx]

/-- Outside the marked domain, zero extension is algebraically zero. -/
@[simp]
theorem zeroExtended_of_not_mem
    {𝕜 : Type uK}
    [Zero 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (f : Y → 𝕜)
    (x : X)
    (hx : x ∉ ((P.domain : Bsrc) : Set X)) :
    G.zeroExtended f x = 0 := by
  simp [zeroExtended, hx]

/-- The zero-extended function is independent of the decision procedure
used to present the same marked admitted map. -/
theorem zeroExtended_independent_of_domain_decider
    {𝕜 : Type uK}
    [Zero 𝕜]
    (G H : MarkedAdmittedGuardMap Bsrc Bmid P)
    (sameNative :
      ∀ x :
          {x : X //
            x ∈ ((P.domain : Bsrc) : Set X)},
        G.nativeMap x = H.nativeMap x)
    (f : Y → 𝕜) :
    G.zeroExtended f = H.zeroExtended f := by
  funext x
  letI :
      Decidable
        (x ∈ ((P.domain : Bsrc) : Set X)) :=
    G.domainDecidable x
  by_cases hx : x ∈ ((P.domain : Bsrc) : Set X)
  · rw [G.zeroExtended_of_mem f x hx,
      H.zeroExtended_of_mem f x hx,
      sameNative ⟨x, hx⟩]
  · rw [G.zeroExtended_of_not_mem f x hx,
      H.zeroExtended_of_not_mem f x hx]

/-- The scalar characteristic function of the separately retained
domain mark. -/
def domainMask
    {𝕜 : Type uK}
    [Zero 𝕜]
    [One 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P) :
    X → 𝕜 :=
  G.zeroExtended (fun _ => 1)

@[simp]
theorem domainMask_of_mem
    {𝕜 : Type uK}
    [Zero 𝕜]
    [One 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (x : X)
    (hx : x ∈ ((P.domain : Bsrc) : Set X)) :
    G.domainMask (𝕜 := 𝕜) x = 1 := by
  simp [domainMask, hx]

@[simp]
theorem domainMask_of_not_mem
    {𝕜 : Type uK}
    [Zero 𝕜]
    [One 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (x : X)
    (hx : x ∉ ((P.domain : Bsrc) : Set X)) :
    G.domainMask (𝕜 := 𝕜) x = 0 := by
  simp [domainMask, hx]

/-- Every zero-extended pullback is supported inside its marked domain. -/
theorem support_zeroExtended_subset_domain
    {𝕜 : Type uK}
    [Zero 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (f : Y → 𝕜) :
    Function.support (G.zeroExtended f) ⊆
      ((P.domain : Bsrc) : Set X) := by
  intro x hx
  by_contra outside
  exact hx (G.zeroExtended_of_not_mem f x outside)

/-- Zero-extended pullback preserves the zero function. -/
@[simp]
theorem zeroExtended_zero
    {𝕜 : Type uK}
    [AddMonoid 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P) :
    G.zeroExtended (0 : Y → 𝕜) = 0 := by
  funext x
  letI :
      Decidable
        (x ∈ ((P.domain : Bsrc) : Set X)) :=
    G.domainDecidable x
  by_cases hx : x ∈ ((P.domain : Bsrc) : Set X)
  · simp [hx]
  · simp [hx]

/-- Zero-extended pullback is additive. -/
theorem zeroExtended_add
    {𝕜 : Type uK}
    [AddMonoid 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (f g : Y → 𝕜) :
    G.zeroExtended (f + g) =
      G.zeroExtended f + G.zeroExtended g := by
  funext x
  letI :
      Decidable
        (x ∈ ((P.domain : Bsrc) : Set X)) :=
    G.domainDecidable x
  by_cases hx : x ∈ ((P.domain : Bsrc) : Set X)
  · simp [hx]
  · simp [hx]

/-- Zero-extended pullback is multiplicative. -/
theorem zeroExtended_mul
    {𝕜 : Type uK}
    [Semiring 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (f g : Y → 𝕜) :
    G.zeroExtended (f * g) =
      G.zeroExtended f * G.zeroExtended g := by
  funext x
  letI :
      Decidable
        (x ∈ ((P.domain : Bsrc) : Set X)) :=
    G.domainDecidable x
  by_cases hx : x ∈ ((P.domain : Bsrc) : Set X)
  · simp [hx]
  · simp [hx]

/-- The image of target one is exactly the domain mask. -/
@[simp]
theorem zeroExtended_one
    {𝕜 : Type uK}
    [Zero 𝕜]
    [One 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P) :
    G.zeroExtended (1 : Y → 𝕜) =
      G.domainMask := by
  rfl

/-- The domain mask acts as a left corner identity on every
zero-extended pullback. -/
theorem domainMask_mul_zeroExtended
    {𝕜 : Type uK}
    [Semiring 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (f : Y → 𝕜) :
    G.domainMask * G.zeroExtended f =
      G.zeroExtended f := by
  funext x
  letI :
      Decidable
        (x ∈ ((P.domain : Bsrc) : Set X)) :=
    G.domainDecidable x
  by_cases hx : x ∈ ((P.domain : Bsrc) : Set X)
  · simp [hx]
  · simp [hx]

/-- The domain mask acts as a right corner identity on every
zero-extended pullback. -/
theorem zeroExtended_mul_domainMask
    {𝕜 : Type uK}
    [Semiring 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (f : Y → 𝕜) :
    G.zeroExtended f * G.domainMask =
      G.zeroExtended f := by
  funext x
  letI :
      Decidable
        (x ∈ ((P.domain : Bsrc) : Set X)) :=
    G.domainDecidable x
  by_cases hx : x ∈ ((P.domain : Bsrc) : Set X)
  · simp [hx]
  · simp [hx]

/-- The separately marked domain mask is an idempotent in the pointwise
function semiring. -/
theorem domainMask_idempotent
    {𝕜 : Type uK}
    [Semiring 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P) :
    G.domainMask * G.domainMask =
      (G.domainMask : X → 𝕜) := by
  simpa using
    (G.domainMask_mul_zeroExtended
      (1 : Y → 𝕜))

/-- Exact unitality criterion: marked zero extension preserves one exactly
for a full admitted domain. -/
theorem zeroExtended_one_eq_one_iff
    {𝕜 : Type uK}
    [Semiring 𝕜]
    [Nontrivial 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P) :
    G.zeroExtended (1 : Y → 𝕜) = 1 ↔
      ∀ x : X,
        x ∈ ((P.domain : Bsrc) : Set X) := by
  constructor
  · intro equality x
    by_contra outside
    have at_x := congrFun equality x
    rw [G.zeroExtended_of_not_mem
      (1 : Y → 𝕜) x outside] at at_x
    exact zero_ne_one at_x
  · intro full
    funext x
    rw [G.zeroExtended_of_mem
      (1 : Y → 𝕜) x (full x)]
    rfl

/-- A displayed outside point certifies the usual nonunital case. -/
theorem zeroExtended_not_unital_of_exists_outside
    {𝕜 : Type uK}
    [Semiring 𝕜]
    [Nontrivial 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (outside :
      ∃ x : X,
        x ∉ ((P.domain : Bsrc) : Set X)) :
    G.zeroExtended (1 : Y → 𝕜) ≠ 1 := by
  intro unital
  obtain ⟨x, hx⟩ := outside
  exact hx ((G.zeroExtended_one_eq_one_iff).1 unital x)

/-- Surjectivity of the native admitted map is sufficient for injectivity
of zero-extended pullback on all scalar-valued functions. -/
theorem zeroExtended_injective_of_native_surjective
    {𝕜 : Type uK}
    [Zero 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (surjective : Function.Surjective G.nativeMap) :
    Function.Injective
      (G.zeroExtended : (Y → 𝕜) → X → 𝕜) := by
  intro f g equality
  funext y
  obtain ⟨x, hx⟩ := surjective y
  have at_x := congrFun equality x.1
  rw [G.zeroExtended_of_mem f x.1 x.2,
    G.zeroExtended_of_mem g x.1 x.2] at at_x
  simpa [hx] using at_x

/-- Exact kernel criterion: two target functions have the same
zero-extended pullback precisely when they agree on the native admitted
image.  This is the generic image-level reason injectivity can fail. -/
theorem zeroExtended_eq_iff_agree_on_native_image
    {𝕜 : Type uK}
    [Zero 𝕜]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (f g : Y → 𝕜) :
    G.zeroExtended f = G.zeroExtended g ↔
      ∀ x : G.Domain,
        f (G.nativeMap x) =
          g (G.nativeMap x) := by
  constructor
  · intro equality x
    have at_x := congrFun equality x.1
    rw [G.zeroExtended_of_mem f x.1 x.2,
      G.zeroExtended_of_mem g x.1 x.2] at at_x
    exact at_x
  · intro agree
    funext x
    letI :
        Decidable
          (x ∈ ((P.domain : Bsrc) : Set X)) :=
      G.domainDecidable x
    by_cases hx : x ∈ ((P.domain : Bsrc) : Set X)
    · rw [G.zeroExtended_of_mem f x hx,
        G.zeroExtended_of_mem g x hx]
      exact agree ⟨x, hx⟩
    · rw [G.zeroExtended_of_not_mem f x hx,
        G.zeroExtended_of_not_mem g x hx]

/-- A displayed target point missed by the native admitted map certifies
noninjectivity.  Decidable target equality is assumed exactly to construct
the point-mass witness. -/
theorem zeroExtended_not_injective_of_missed_target
    {𝕜 : Type uK}
    [Zero 𝕜]
    [One 𝕜]
    [DecidableEq Y]
    (G : MarkedAdmittedGuardMap Bsrc Bmid P)
    (y₀ : Y)
    (missed :
      ∀ x : G.Domain,
        G.nativeMap x ≠ y₀)
    (one_ne_zero : (1 : 𝕜) ≠ 0) :
    ¬ Function.Injective
      (G.zeroExtended : (Y → 𝕜) → X → 𝕜) := by
  let spike : Y → 𝕜 :=
    fun y => if y = y₀ then 1 else 0
  have spike_ne_zero :
      spike ≠ 0 := by
    intro equality
    have at_y₀ := congrFun equality y₀
    simp [spike] at at_y₀
    exact one_ne_zero at_y₀
  have same_pullback :
      G.zeroExtended spike =
        G.zeroExtended (0 : Y → 𝕜) := by
    funext x
    letI :
        Decidable
          (x ∈ ((P.domain : Bsrc) : Set X)) :=
      G.domainDecidable x
    by_cases hx : x ∈ ((P.domain : Bsrc) : Set X)
    · rw [G.zeroExtended_of_mem spike x hx,
        G.zeroExtended_of_mem (0 : Y → 𝕜) x hx]
      simp [spike, missed ⟨x, hx⟩]
    · simp [hx]
  intro injective
  exact spike_ne_zero (injective same_pullback)

/-! ## Identity -/

/-- The marked admitted identity.  Its domain mark is top and its domain
decision is constructive. -/
def id
    {X : Type uX}
    (B : ConcreteGuardAlgebra X) :
    MarkedAdmittedGuardMap B B
      (PartialBooleanPullback.id B) where
  toAdmittedGuardMap := {
    map := fun x => x.1
    pull_exact := by
      intro U x hx
      rfl
  }
  domainDecidable := fun x =>
    isTrue (by simp)

@[simp]
theorem id_domainMark
    {X : Type uX}
    (B : ConcreteGuardAlgebra X) :
    (id B).domainMark = ⊤ :=
  rfl

/-- Marked zero extension for the admitted identity is literal identity. -/
@[simp]
theorem zeroExtended_id
    {X : Type uX}
    {𝕜 : Type uK}
    [Zero 𝕜]
    (B : ConcreteGuardAlgebra X)
    (f : X → 𝕜) :
    (id B).zeroExtended f = f := by
  funext x
  rw [(id B).zeroExtended_of_mem f x (by simp)]
  rfl

/-! ## Exact partial composition -/

/-- The exact Unit 8 composite-domain membership formula. -/
theorem mem_composite_domain_iff
    (A : MarkedAdmittedGuardMap Bsrc Bmid P)
    (_B : MarkedAdmittedGuardMap Bmid Btgt Q)
    (x : X) :
    x ∈ (((P.comp Q).domain : Bsrc) : Set X) ↔
      ∃ hx :
          x ∈ ((P.domain : Bsrc) : Set X),
        A.nativeMap ⟨x, hx⟩ ∈
          ((Q.domain : Bmid) : Set Y) := by
  constructor
  · intro composite
    have first :
        x ∈ ((P.domain : Bsrc) : Set X) :=
      (P.monotone le_top) composite
    exact
      ⟨first,
        (A.toAdmittedGuardMap.pull_exact
          Q.domain x first).1 composite⟩
  · rintro ⟨first, second⟩
    exact
      (A.toAdmittedGuardMap.pull_exact
        Q.domain x first).2 second

/-- The exact composite domain has a constructive decision procedure
derived from the two marked decisions and the Unit 8 pullback law. -/
def compositeDomainDecidable
    (A : MarkedAdmittedGuardMap Bsrc Bmid P)
    (B : MarkedAdmittedGuardMap Bmid Btgt Q)
    (x : X) :
    Decidable
      (x ∈ (((P.comp Q).domain : Bsrc) : Set X)) := by
  cases firstDecision : A.domainDecidable x with
  | isFalse outside =>
      exact isFalse fun composite =>
        outside ((P.monotone le_top) composite)
  | isTrue first =>
      cases secondDecision :
          B.domainDecidable (A.nativeMap ⟨x, first⟩) with
      | isFalse outside =>
          exact isFalse fun composite =>
            outside
              ((A.toAdmittedGuardMap.pull_exact
                Q.domain x first).1 composite)
      | isTrue second =>
          exact isTrue
            ((A.toAdmittedGuardMap.pull_exact
              Q.domain x first).2 second)

/-- Contravariant composition of marked admitted maps.  Its guard is
definitionally Unit 8's composite pullback, hence carries the exact
composite domain `P Q.domain`. -/
def comp
    (A : MarkedAdmittedGuardMap Bsrc Bmid P)
    (B : MarkedAdmittedGuardMap Bmid Btgt Q) :
    MarkedAdmittedGuardMap Bsrc Btgt (P.comp Q) where
  toAdmittedGuardMap :=
    A.toAdmittedGuardMap.comp B.toAdmittedGuardMap
  domainDecidable :=
    A.compositeDomainDecidable B

@[simp]
theorem comp_domainMark
    (A : MarkedAdmittedGuardMap Bsrc Bmid P)
    (B : MarkedAdmittedGuardMap Bmid Btgt Q) :
    (A.comp B).domainMark =
      P Q.domain :=
  rfl

/-- The same exact composite domain as an intersection in the source
Boolean algebra. -/
theorem comp_domainMark_eq_inf
    (A : MarkedAdmittedGuardMap Bsrc Bmid P)
    (B : MarkedAdmittedGuardMap Bmid Btgt Q) :
    (A.comp B).domainMark =
      P.domain ⊓ P Q.domain := by
  exact P.comp_domain_eq_inf Q

/-- Zero-extended pullback composes contravariantly with the exact partial
composite domain. -/
theorem zeroExtended_comp
    {𝕜 : Type uK}
    [Zero 𝕜]
    (A : MarkedAdmittedGuardMap Bsrc Bmid P)
    (B : MarkedAdmittedGuardMap Bmid Btgt Q)
    (f : Z → 𝕜) :
    (A.comp B).zeroExtended f =
      A.zeroExtended (B.zeroExtended f) := by
  funext x
  letI :
      Decidable
        (x ∈ ((P.domain : Bsrc) : Set X)) :=
    A.domainDecidable x
  by_cases first :
      x ∈ ((P.domain : Bsrc) : Set X)
  · letI :
        Decidable
          (A.nativeMap ⟨x, first⟩ ∈
            ((Q.domain : Bmid) : Set Y)) :=
      B.domainDecidable (A.nativeMap ⟨x, first⟩)
    by_cases second :
        A.nativeMap ⟨x, first⟩ ∈
          ((Q.domain : Bmid) : Set Y)
    · have composite :
          x ∈ (((P.comp Q).domain : Bsrc) : Set X) :=
        (A.toAdmittedGuardMap.pull_exact
          Q.domain x first).2 second
      rw [(A.comp B).zeroExtended_of_mem f x composite,
        A.zeroExtended_of_mem (B.zeroExtended f) x first,
        B.zeroExtended_of_mem f
          (A.nativeMap ⟨x, first⟩) second]
      rfl
    · have notComposite :
          x ∉ (((P.comp Q).domain : Bsrc) : Set X) := by
        intro composite
        exact second
          ((A.toAdmittedGuardMap.pull_exact
            Q.domain x first).1 composite)
      rw [(A.comp B).zeroExtended_of_not_mem
          f x notComposite,
        A.zeroExtended_of_mem
          (B.zeroExtended f) x first,
        B.zeroExtended_of_not_mem f
          (A.nativeMap ⟨x, first⟩) second]
  · have notComposite :
        x ∉ (((P.comp Q).domain : Bsrc) : Set X) := by
      intro composite
      exact first ((P.monotone le_top) composite)
    rw [(A.comp B).zeroExtended_of_not_mem
        f x notComposite,
      A.zeroExtended_of_not_mem
        (B.zeroExtended f) x first]

end MarkedAdmittedGuardMap

end VerificationKernel.Mechanics.Descent
