import VerificationKernel.Mechanics.Core.Crystallization
import VerificationKernel.Mechanics.Core.TaggedDescent

/-!
# Conservative grammar refinement

Assistant-level encoding of `FMF-LOCAL-014` through `FMF-LOCAL-016`.

All grammars in this file are literal subrosters of one fixed typed outcome
doctrine.  Consequently colors, carriers, observations, outcome constructors,
tags, labels, payload grains, and structural exclusion are shared
definitionally.  An inclusion only proves that every old ambient generator is
also admitted by the finer roster.

The fine system is already interpreted.  Reduct forgets added evaluators; this
file does not infer a forward interpretation of any added generator.
Fine-to-coarse surjectivity uses the fixed common carrier and makes no claim
about carrier-changing coverage extensions.

Roster membership is proposition-valued and need not be decidable.  The main
state-neutrality theorem therefore quantifies constructively over every fine
generator.  Old-generator compatibility is automatic.  The source's
"newly-added generators only" test is exposed under an explicit
`OldOrAdded` cover, rather than by silently invoking excluded middle.

State neutrality here is only equality of the crystallized state relation and
descended deterministic law.  It does not imply neutrality of a selected
future module, function algebra, literal path roster, or provenance packet.
-/

universe uSemantic uState

namespace VerificationKernel.Mechanics.Core

namespace GeneratorRoster

variable {D : OutcomeDoctrine.{uSemantic}}

/-- Literal inclusion of one selected generator roster in another roster of
the same ambient outcome doctrine.  Since both rosters use the same ambient
generator, every retained tag, label, payload grain, target color, and
exclusion declaration is preserved without transport data. -/
structure Inclusion (G H : GeneratorRoster D) : Prop where
  admitted :
    ∀ {c : D.Color} {a : D.Generator c},
      G.Admitted a → H.Admitted a

namespace Inclusion

variable
    {G H K : GeneratorRoster D}

/-- Identity literal roster inclusion. -/
theorem refl (G : GeneratorRoster D) : Inclusion G G :=
  ⟨fun h => h⟩

/-- Composition of literal roster inclusions. -/
theorem trans (u : Inclusion G H) (v : Inclusion H K) : Inclusion G K :=
  ⟨fun h => v.admitted (u.admitted h)⟩

/-- Regard an old admitted generator as the same ambient generator in the
finer roster. -/
def mapGenerator
    (u : Inclusion G H)
    {c : D.Color}
    (a : G.Generator c) :
    H.Generator c :=
  ⟨a.1, u.admitted a.2⟩

@[simp] theorem mapGenerator_val
    (u : Inclusion G H)
    {c : D.Color}
    (a : G.Generator c) :
    (u.mapGenerator a).1 = a.1 :=
  rfl

@[simp] theorem mapGenerator_refl
    {c : D.Color}
    (a : G.Generator c) :
    (refl G).mapGenerator a = a := by
  apply Subtype.ext
  rfl

@[simp] theorem mapGenerator_trans
    (u : Inclusion G H)
    (v : Inclusion H K)
    {c : D.Color}
    (a : G.Generator c) :
    (u.trans v).mapGenerator a =
      v.mapGenerator (u.mapGenerator a) := by
  apply Subtype.ext
  rfl

end Inclusion

end GeneratorRoster

namespace DeterministicSystem

variable
    {D : OutcomeDoctrine.{uSemantic}}
    {G H K : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}

namespace Grammar

abbrev Inclusion
    (G H : GeneratorRoster D) :=
  GeneratorRoster.Inclusion G H

namespace Inclusion

/-- Strict reduct of one already interpreted fine system.  State carriers and
present observations are definitionally unchanged; evaluation is merely
restricted to the old literal subroster. -/
def reduct
    (u : Inclusion G H)
    (X : DeterministicSystem D H O) :
    DeterministicSystem D G O where
  State := X.State
  observe := X.observe
  evaluate := fun a => X.evaluate (u.mapGenerator a)

@[simp] theorem reduct_observe
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    {c : D.Color}
    (i : O.Name c)
    (x : X.State c) :
    (u.reduct X).observe i x = X.observe i x :=
  rfl

@[simp] theorem reduct_evaluate
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    {c : D.Color}
    (a : G.Generator c)
    (x : X.State c) :
    (u.reduct X).evaluate a x =
      X.evaluate (u.mapGenerator a) x :=
  rfl

@[simp] theorem reduct_refl
    (X : DeterministicSystem D G O) :
    reduct (GeneratorRoster.Inclusion.refl G) X = X := by
  cases X
  rfl

@[simp] theorem reduct_trans
    (u : Inclusion G H)
    (v : Inclusion H K)
    (X : DeterministicSystem D K O) :
    reduct (u.trans v) X = u.reduct (v.reduct X) := by
  cases X
  rfl

/-- Strict reduct of a fine-system morphism.  It has the identical state map
and merely forgets the naturality equations for added generators. -/
def reductHom
    (u : Inclusion G H)
    {X Y : DeterministicSystem D H O}
    (f : Hom X Y) :
    Hom (u.reduct X) (u.reduct Y) where
  toState := f.toState
  observe_naturality := f.observe_naturality
  evaluate_naturality := by
    intro c a x
    exact f.evaluate_naturality (u.mapGenerator a) x

end Inclusion

/-! ## Fine-to-coarse future refinement -/

/-- Every fine complete-future equivalence is an old-grammar complete-future
equivalence after strict reduct.  The proof uses greatestness: the fine
relation is already a sound congruence for every retained old evaluator. -/
theorem fineFuture_le_coarse
    (u : Inclusion G H)
    (X : DeterministicSystem D H O) :
    ∀ c x y,
      FutureEquivalent X c x y →
        FutureEquivalent (u.reduct X) c x y := by
  let R : RelationFamily (u.reduct X) :=
    fun c x y => FutureEquivalent X c x y
  have sound : IsSoundFutureCongruence (u.reduct X) R := by
    exact {
      refl := fun c x => futureEquivalent_refl (X := X) c x
      symm := fun _ _ _ hxy =>
        futureEquivalent_symm (X := X) hxy
      trans := fun _ _ _ _ hxy hyz =>
        futureEquivalent_trans (X := X) hxy hyz
      stable := by
        intro c a x y hxy
        exact futureEquivalent_sound.stable (u.mapGenerator a) hxy
      observes := by
        intro c x y hxy
        exact hxy 0
    }
  exact soundCongruence_le_futureEquivalent sound

/-- Canonical fine-to-coarse state comparison on effective future quotients:
`[x]_H ↦ [x]_G`. -/
def refinementState
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    (c : D.Color) :
    CrystalState X c → CrystalState (u.reduct X) c :=
  Quotient.lift
    (crystalQuotient (u.reduct X) c)
    (fun _ _ hxy =>
      Quotient.sound (fineFuture_le_coarse u X _ _ _ hxy))

@[simp] theorem refinementState_mk
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    (c : D.Color)
    (x : X.State c) :
    refinementState u X c (crystalQuotient X c x) =
      crystalQuotient (u.reduct X) c x :=
  rfl

/-- Fixed-carrier load-bearing consequence: every coarse class has the fine
class of the same raw state as a preimage. -/
theorem refinementState_surjective
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    (c : D.Color) :
    Function.Surjective (refinementState u X c) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨crystalQuotient X c x, rfl⟩

/-- The identity roster inclusion induces the identity class map
propositionally. -/
theorem refinementState_refl
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    refinementState (GeneratorRoster.Inclusion.refl G) X c =
      id := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  rfl

/-- Fine-to-coarse class maps compose propositionally along a nested literal
roster chain. -/
theorem refinementState_trans
    (u : Inclusion G H)
    (v : Inclusion H K)
    (X : DeterministicSystem D K O)
    (c : D.Color) :
    refinementState (u.trans v) X c =
      refinementState u (v.reduct X) c ∘
        refinementState v X c := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  rfl

/-- The state comparison is an old-grammar deterministic-system morphism:
it preserves every old observation and commutes with every old totalized
evaluator, including exact tags, labels, payloads, and exclusion. -/
def refinementHom
    (u : Inclusion G H)
    (X : DeterministicSystem D H O) :
    Hom
      (u.reduct (crystalSystem X))
      (crystalSystem (u.reduct X)) where
  toState := refinementState u X
  observe_naturality := by
    intro c i q
    refine Quotient.inductionOn q ?_
    intro x
    rfl
  evaluate_naturality := by
    intro c a q
    refine Quotient.inductionOn q ?_
    intro x
    change
      OutcomeDoctrine.Outcome.map
          (refinementState u X)
          (crystalEvaluate X (u.mapGenerator a)
            (crystalQuotient X c x)) =
        crystalEvaluate (u.reduct X) a
          (crystalQuotient (u.reduct X) c x)
    rw [crystalEvaluate_mk, crystalEvaluate_mk]
    change
      OutcomeDoctrine.Outcome.map
          (refinementState u X)
          (OutcomeDoctrine.Outcome.map
            (crystalQuotient X)
            (X.evaluate (u.mapGenerator a) x)) =
        OutcomeDoctrine.Outcome.map
          (crystalQuotient (u.reduct X))
          (X.evaluate (u.mapGenerator a) x)
    cases X.evaluate (u.mapGenerator a) x <;> rfl

@[simp] theorem refinementHom_toState
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    (c : D.Color)
    (q : CrystalState X c) :
    (refinementHom u X).toState c q =
      refinementState u X c q :=
  rfl

/-- Identity law for the structure-preserving comparison. -/
theorem refinementHom_refl
    (X : DeterministicSystem D G O) :
    refinementHom (GeneratorRoster.Inclusion.refl G) X =
      Hom.id (crystalSystem X) := by
  apply Hom.ext
  intro c q
  exact congrFun (refinementState_refl X c) q

/-- Composition law for the structure-preserving comparisons.  The fine
comparison is first strictly reduced to the oldest roster. -/
theorem refinementHom_trans
    (u : Inclusion G H)
    (v : Inclusion H K)
    (X : DeterministicSystem D K O) :
    refinementHom (u.trans v) X =
      Hom.comp
        (refinementHom u (v.reduct X))
        (Inclusion.reductHom u (refinementHom v X)) := by
  apply Hom.ext
  intro c q
  exact congrFun (refinementState_trans u v X c) q

/-! ## Exact state-neutrality and forward descent -/

/-- Pointwise equality of the fine and coarse complete-future relations.  This
is the foundation-light encoding of `E_H = E_G`; no proposition
extensionality is required. -/
def StateNeutral
    (u : Inclusion G H)
    (X : DeterministicSystem D H O) : Prop :=
  ∀ c x y,
    FutureEquivalent X c x y ↔
      FutureEquivalent (u.reduct X) c x y

/-- Every fine primitive evaluator preserves the coarse future relation,
constructor for constructor and with quotient congruence only on live
successors. -/
def AllFineEvaluatorsPreserve
    (u : Inclusion G H)
    (X : DeterministicSystem D H O) : Prop :=
  ∀ {c : D.Color} (a : H.Generator c),
    ConstructorCompatible
      (X := X)
      (fun d => futureSetoid (u.reduct X) d)
      a

/-- One fine primitive evaluator admits the exact unique tagged
factorization through the old effective future quotient. -/
def EvaluatorDescends
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    {c : D.Color}
    (a : H.Generator c) : Prop :=
  ∃ descended :
      QuotientState (X := X)
          (fun d => futureSetoid (u.reduct X) d) c →
        D.Outcome
          (QuotientState (X := X)
            (fun d => futureSetoid (u.reduct X) d))
          a.1,
    IsTaggedFactorization
        (X := X)
        (fun d => futureSetoid (u.reduct X) d)
        a
        descended ∧
      ∀ other,
        IsTaggedFactorization
            (X := X)
            (fun d => futureSetoid (u.reduct X) d)
            a
            other →
          other = descended

/-- Every fine primitive evaluator descends uniquely through the coarse
future quotient. -/
def AllFineEvaluatorsDescend
    (u : Inclusion G H)
    (X : DeterministicSystem D H O) : Prop :=
  ∀ {c : D.Color} (a : H.Generator c),
    EvaluatorDescends u X a

/-- An admitted fine generator is newly added exactly when its ambient
generator is absent from the old roster. -/
def IsAdded
    (_u : Inclusion G H)
    {c : D.Color}
    (a : H.Generator c) : Prop :=
  ¬ G.Admitted a.1

/-- Explicit constructive cover needed to reduce a universal fine-generator
test to the newly-added generators.  No decidability of roster membership is
inferred from proposition-valued admission. -/
def OldOrAdded
    (u : Inclusion G H) : Prop :=
  ∀ {c : D.Color} (a : H.Generator c),
    G.Admitted a.1 ∨ IsAdded u a

/-- Compatibility tests restricted to the constructively identified newly
added primitives. -/
def AddedEvaluatorsPreserve
    (u : Inclusion G H)
    (X : DeterministicSystem D H O) : Prop :=
  ∀ {c : D.Color} (a : H.Generator c),
    IsAdded u a →
      ConstructorCompatible
        (X := X)
        (fun d => futureSetoid (u.reduct X) d)
        a

/-- Unique tagged descent tests restricted to constructively identified newly
added primitives. -/
def AddedEvaluatorsDescend
    (u : Inclusion G H)
    (X : DeterministicSystem D H O) : Prop :=
  ∀ {c : D.Color} (a : H.Generator c),
    IsAdded u a →
      EvaluatorDescends u X a

/-- Retained old evaluators automatically preserve the coarse future
relation. -/
theorem oldEvaluator_preserves
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    {c : D.Color}
    (a : G.Generator c) :
    ConstructorCompatible
      (X := X)
      (fun d => futureSetoid (u.reduct X) d)
      (u.mapGenerator a) := by
  intro x y hxy
  exact futureEquivalent_sound.stable a hxy

/-- Fine and coarse state relations agree exactly when the coarse relation is
stable under every fine primitive evaluator. -/
theorem stateNeutral_iff_allFinePreserve
    (u : Inclusion G H)
    (X : DeterministicSystem D H O) :
    StateNeutral u X ↔ AllFineEvaluatorsPreserve u X := by
  constructor
  · intro neutral c a x y hxy
    have fineXY : FutureEquivalent X c x y :=
      (neutral c x y).2 hxy
    exact OutcomeDoctrine.Outcome.Rel.mono
      (fun d p q hp => (neutral d p q).1 hp)
      (futureEquivalent_sound.stable a fineXY)
  · intro preserves c x y
    constructor
    · exact fineFuture_le_coarse u X c x y
    · intro coarseXY
      let R : RelationFamily X :=
        fun d p q => FutureEquivalent (u.reduct X) d p q
      have sound : IsSoundFutureCongruence X R := by
        exact {
          refl := fun d p =>
            futureEquivalent_refl (X := u.reduct X) d p
          symm := fun _ _ _ hpq =>
            futureEquivalent_symm (X := u.reduct X) hpq
          trans := fun _ _ _ _ hpq hqr =>
            futureEquivalent_trans (X := u.reduct X) hpq hqr
          stable := by
            intro d a p q hpq
            exact preserves a hpq
          observes := by
            intro d p q hpq
            exact hpq 0
        }
      exact soundCongruence_le_futureEquivalent sound c x y coarseXY

/-- For one primitive, constructor-exact preservation is equivalent to unique
effective-quotient descent. -/
theorem evaluatorDescends_iff_preserves
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    {c : D.Color}
    (a : H.Generator c) :
    EvaluatorDescends u X a ↔
      ConstructorCompatible
        (X := X)
        (fun d => futureSetoid (u.reduct X) d)
        a :=
  (taggedFactorization_iff_constant
      (X := X)
      (fun d => futureSetoid (u.reduct X) d)
      a).trans
    (taggedConstant_iff_constructorCompatible
      (X := X)
      (fun d => futureSetoid (u.reduct X) d)
      a)

/-- Universal fine-generator preservation and universal unique descent are
equivalent pointwise; no global choice of descended operations is made. -/
theorem allFineDescend_iff_allFinePreserve
    (u : Inclusion G H)
    (X : DeterministicSystem D H O) :
    AllFineEvaluatorsDescend u X ↔
      AllFineEvaluatorsPreserve u X := by
  constructor
  · intro descends c a
    exact (evaluatorDescends_iff_preserves u X a).1 (descends a)
  · intro preserves c a
    exact (evaluatorDescends_iff_preserves u X a).2 (preserves a)

/-- Exact all-fine forward-descent locus. -/
theorem stateNeutral_iff_allFineDescend
    (u : Inclusion G H)
    (X : DeterministicSystem D H O) :
    StateNeutral u X ↔ AllFineEvaluatorsDescend u X :=
  (stateNeutral_iff_allFinePreserve u X).trans
    (allFineDescend_iff_allFinePreserve u X).symm

/-- Under an explicit constructive old-or-added cover, old compatibility is
automatic and only newly-added primitive evaluators need be tested. -/
theorem allFinePreserve_iff_addedPreserve
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    (cover : OldOrAdded u) :
    AllFineEvaluatorsPreserve u X ↔
      AddedEvaluatorsPreserve u X := by
  constructor
  · intro all c a _
    exact all a
  · intro added c a
    rcases cover a with old | fresh
    · let oldGenerator : G.Generator c := ⟨a.1, old⟩
      have same :
          u.mapGenerator oldGenerator = a := by
        apply Subtype.ext
        rfl
      simpa only [same] using
        (oldEvaluator_preserves u X oldGenerator)
    · exact added a fresh

/-- Under the same constructive cover, unique descent likewise only needs to
be checked on newly-added primitives. -/
theorem allFineDescend_iff_addedDescend
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    (cover : OldOrAdded u) :
    AllFineEvaluatorsDescend u X ↔
      AddedEvaluatorsDescend u X := by
  constructor
  · intro all c a _
    exact all a
  · intro added c a
    apply (evaluatorDescends_iff_preserves u X a).2
    have allPreserves :
        AllFineEvaluatorsPreserve u X :=
      (allFinePreserve_iff_addedPreserve u X cover).2
        (fun b fresh =>
          (evaluatorDescends_iff_preserves u X b).1
            (added b fresh))
    exact allPreserves a

/-- Source-form exact primitive test: relation equality is equivalent to
preservation by every newly-added evaluator, provided the literal roster split
is supplied constructively. -/
theorem stateNeutral_iff_addedPreserve
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    (cover : OldOrAdded u) :
    StateNeutral u X ↔ AddedEvaluatorsPreserve u X :=
  (stateNeutral_iff_allFinePreserve u X).trans
    (allFinePreserve_iff_addedPreserve u X cover)

/-- Source-form exact forward descent: relation equality is equivalent to
unique descent of every newly-added evaluator through the old crystal. -/
theorem stateNeutral_iff_addedDescend
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    (cover : OldOrAdded u) :
    StateNeutral u X ↔ AddedEvaluatorsDescend u X :=
  (stateNeutral_iff_allFineDescend u X).trans
    (allFineDescend_iff_addedDescend u X cover)

/-- State neutrality is exactly bijectivity of every colorwise
fine-to-coarse refinement map.  Surjectivity is already forced by the common
raw carrier; injectivity is precisely equality of the two effective kernels. -/
theorem stateNeutral_iff_refinementState_bijective
    (u : Inclusion G H)
    (X : DeterministicSystem D H O) :
    StateNeutral u X ↔
      ∀ c,
        Function.Injective (refinementState u X c) ∧
          Function.Surjective (refinementState u X c) := by
  constructor
  · intro neutral c
    refine ⟨?_, refinementState_surjective u X c⟩
    intro q₁ q₂ equalImages
    refine Quotient.inductionOn q₁ ?_ q₂ equalImages
    intro x q₂ equalImages
    refine Quotient.inductionOn q₂ ?_ equalImages
    intro y equalImages
    apply Quotient.sound
    apply (neutral c x y).2
    exact Quotient.exact equalImages
  · intro bijective c x y
    constructor
    · exact fineFuture_le_coarse u X c x y
    · intro coarseXY
      apply (crystalQuotient_eq_iff X c x y).1
      apply (bijective c).1
      exact Quotient.sound coarseXY

/-- Consolidated exact forward-descent locus at the frozen constructive
hypotheses.  Under a supplied old-or-added cover, equality of fine and coarse
future relations is equivalent both to preservation and to unique tagged
descent for every newly-added primitive, and also to colorwise bijectivity of
the canonical fine-to-coarse class map. -/
theorem forwardDescentLocus
    (u : Inclusion G H)
    (X : DeterministicSystem D H O)
    (cover : OldOrAdded u) :
    (StateNeutral u X ↔ AddedEvaluatorsPreserve u X) ∧
      (StateNeutral u X ↔ AddedEvaluatorsDescend u X) ∧
      (StateNeutral u X ↔
        ∀ c,
          Function.Injective (refinementState u X c) ∧
            Function.Surjective (refinementState u X c)) :=
  ⟨stateNeutral_iff_addedPreserve u X cover,
    stateNeutral_iff_addedDescend u X cover,
    stateNeutral_iff_refinementState_bijective u X⟩

end Grammar

end DeterministicSystem

end VerificationKernel.Mechanics.Core
