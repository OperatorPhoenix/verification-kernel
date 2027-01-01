import VerificationKernel.Mechanics.Core.Crystallization
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Extensional polynomial future algebra and the typed fiber bridge

Assistant-level encoding of `FMF-LOCAL-017` through `FMF-LOCAL-019`.

The ambient mechanics fixes a field, a carrier, an extensional algebra of
declared polynomial functions, polynomial self-maps through their pullback
action, and scalar observations.  A grammar is an arbitrary
`GeneratorRoster` inside the one-color total all-live doctrine.  Consequently
the same ambient mechanics supports literal coarse/fine grammar comparison.

For that roster this file defines word maps and pullbacks, the linear future
module

`F_G = span {T_w^* o}`,

and the generated embedded function algebra

`A_G = k[F_G]`.

It then proves the exact bridge from the existing typed
`FutureEquivalent` relation and complete finite-future signature to scalar
word fibers, future-module fibers, and future-algebra fibers.  Finally it
descends algebra evaluation through the effective quotient, proves the image
leg injective, and identifies its range exactly with the realized evaluation
range.

This file does not choose a basis or quotient representative, introduce a
coordinate presentation, or assert any semialgebraic or growth-taxonomy
result.
-/

universe uSemantic uState

namespace VerificationKernel.Mechanics.Polynomial

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-- Fixed ambient extensional polynomial mechanics.

`functionAlgebra` consists of actual functions on `State`; distinct syntax
which induces the same function is therefore already identified.  Polynomial
self-map status is expressed by closure of that algebra under generator
pullback. -/
structure PolynomialMechanics
    (k : Type uSemantic) [Field k] where
  Generator : Type uSemantic
  Observation : Type uSemantic
  State : Type uState
  functionAlgebra : Subalgebra k (State → k)
  transition : Generator → State → State
  pullback_mem :
    ∀ (a : Generator) (f : functionAlgebra),
      (fun x => (f : State → k) (transition a x)) ∈ functionAlgebra
  observe : Observation → functionAlgebra

variable
    {k : Type uSemantic}
    [Field k]
    (P : PolynomialMechanics k)

/-! ## One-color total all-live specialization -/

/-- The one-color total all-live outcome doctrine of the ambient mechanics.
Every ambient generator has one unlabelled live branch, no semantic nonlive
branch, and no structural-exclusion branch. -/
def totalDoctrine : OutcomeDoctrine.{uSemantic} where
  Color := PUnit
  Generator := fun _ => P.Generator
  LiveTag := fun _ => PUnit
  target := fun _ _ => PUnit.unit
  LiveLabel := fun _ _ => PUnit
  NonliveTag := fun _ => PEmpty
  NonlivePayload := fun _ tag => PEmpty.elim tag
  hasExclusion := fun _ => false

/-- Scalar observations of the extensional polynomial mechanics. -/
def scalarObservationDoctrine :
    ObservationDoctrine (totalDoctrine P) where
  Name := fun _ => P.Observation
  Value := fun _ => k

variable (G : GeneratorRoster (totalDoctrine P))

/-- The deterministic typed system obtained by interpreting exactly the
ambient generators admitted by `G`. -/
def typedSystem :
    DeterministicSystem
      (totalDoctrine P) G (scalarObservationDoctrine P) where
  State := fun _ => P.State
  observe := fun i x => (P.observe i : P.State → k) x
  evaluate := fun a x =>
    .live PUnit.unit PUnit.unit (P.transition a.1 x)

/-! ## Words and extensional pullbacks -/

/-- Execute an admitted-generator word from left to right.

Thus `w ++ [a]` means execute `w`, then execute `a`, and its map is
`T_a ∘ T_w`, exactly the convention in (8.0). -/
def wordMap :
    List (G.Generator PUnit.unit) → P.State → P.State
  | [], x => x
  | a :: w, x => wordMap w (P.transition a.1 x)

@[simp] theorem wordMap_nil (x : P.State) :
    wordMap P G [] x = x :=
  rfl

@[simp] theorem wordMap_cons
    (a : G.Generator PUnit.unit)
    (w : List (G.Generator PUnit.unit))
    (x : P.State) :
    wordMap P G (a :: w) x =
      wordMap P G w (P.transition a.1 x) :=
  rfl

/-- Exact source convention `T_{wa} = T_a ∘ T_w`. -/
@[simp] theorem wordMap_append_singleton
    (w : List (G.Generator PUnit.unit))
    (a : G.Generator PUnit.unit)
    (x : P.State) :
    wordMap P G (w ++ [a]) x =
      P.transition a.1 (wordMap P G w x) := by
  induction w generalizing x with
  | nil =>
      rfl
  | cons b w ih =>
      exact ih (P.transition b.1 x)

/-- Pullback by one ambient generator as an endomorphism of the declared
extensional function algebra. -/
def generatorPullback
    (a : P.Generator) :
    P.functionAlgebra →ₐ[k] P.functionAlgebra where
  toFun f :=
    ⟨fun x => (f : P.State → k) (P.transition a x),
      P.pullback_mem a f⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem generatorPullback_apply
    (a : P.Generator)
    (f : P.functionAlgebra)
    (x : P.State) :
    (generatorPullback P a f : P.State → k) x =
      (f : P.State → k) (P.transition a x) :=
  rfl

/-- Pullback by a word.  The recursion is contravariant: after executing
`a`, then `w`, a function is first pulled back by `w` and then by `a`. -/
def wordPullback :
    List (G.Generator PUnit.unit) →
      P.functionAlgebra →ₐ[k] P.functionAlgebra
  | [] => AlgHom.id k P.functionAlgebra
  | a :: w =>
      (generatorPullback P a.1).comp (wordPullback w)

@[simp] theorem wordPullback_nil
    (f : P.functionAlgebra) :
    wordPullback P G [] f = f :=
  rfl

@[simp] theorem wordPullback_cons
    (a : G.Generator PUnit.unit)
    (w : List (G.Generator PUnit.unit))
    (f : P.functionAlgebra) :
    wordPullback P G (a :: w) f =
      generatorPullback P a.1 (wordPullback P G w f) :=
  rfl

@[simp] theorem wordPullback_apply
    (w : List (G.Generator PUnit.unit))
    (f : P.functionAlgebra)
    (x : P.State) :
    (wordPullback P G w f : P.State → k) x =
      (f : P.State → k) (wordMap P G w x) := by
  induction w generalizing x with
  | nil =>
      rfl
  | cons a w ih =>
      exact ih (P.transition a.1 x)

/-! ## `FMF-LOCAL-017`: future module and generated algebra -/

/-- The exact set of scalar word-pullback observations. -/
def futureGeneratorSet : Set P.functionAlgebra :=
  {f | ∃ (w : List (G.Generator PUnit.unit)) (o : P.Observation),
      wordPullback P G w (P.observe o) = f}

/-- The cyclic linear future module
`F_G = span_k {T_w^* o}`. -/
def futureModule : Submodule k P.functionAlgebra :=
  Submodule.span k (futureGeneratorSet P G)

/-- The embedded generated function algebra
`A_G = k[F_G] ⊆ R_X`. -/
def futureAlgebra : Subalgebra k P.functionAlgebra :=
  Algebra.adjoin k (futureModule P G : Set P.functionAlgebra)

theorem wordPullback_mem_futureGeneratorSet
    (w : List (G.Generator PUnit.unit))
    (o : P.Observation) :
    wordPullback P G w (P.observe o) ∈
      futureGeneratorSet P G :=
  ⟨w, o, rfl⟩

theorem futureGenerator_mem_futureModule
    {f : P.functionAlgebra}
    (hf : f ∈ futureGeneratorSet P G) :
    f ∈ futureModule P G :=
  Submodule.subset_span hf

/-- Definition-level elimination rule for the span.  This is not the
pullback-stable minimality theorem reserved for `FMF-LOCAL-019`. -/
theorem futureModule_le
    (M : Submodule k P.functionAlgebra)
    (hM :
      ∀ (w : List (G.Generator PUnit.unit)) (o : P.Observation),
        wordPullback P G w (P.observe o) ∈ M) :
    futureModule P G ≤ M := by
  apply Submodule.span_le.2
  intro f hf
  rcases hf with ⟨w, o, rfl⟩
  exact hM w o

/-! ## `FMF-LOCAL-019`: least pullback-stable closures -/

/-- Every admitted observation belongs to the cyclic future module, through
the empty word. -/
theorem observe_mem_futureModule
    (o : P.Observation) :
    P.observe o ∈ futureModule P G := by
  exact
    futureGenerator_mem_futureModule P G
      (wordPullback_mem_futureGeneratorSet P G [] o)

/-- Pullback by an admitted primitive preserves the cyclic future module.

The word recursion is contravariant: primitive pullback prepends the
primitive to the stored execution word. -/
theorem generatorPullback_mem_futureModule
    (a : G.Generator PUnit.unit)
    {f : P.functionAlgebra}
    (hf : f ∈ futureModule P G) :
    generatorPullback P a.1 f ∈ futureModule P G := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
      rcases hf with ⟨w, o, rfl⟩
      exact
        futureGenerator_mem_futureModule P G
          (wordPullback_mem_futureGeneratorSet P G (a :: w) o)
  | zero =>
      exact (futureModule P G).zero_mem
  | add f g _ _ ihf ihg =>
      exact (futureModule P G).add_mem ihf ihg
  | smul r f _ ih =>
      exact (futureModule P G).smul_mem r ih

/-- The cyclic future module is the least vector subspace containing every
admitted observation and stable under every admitted primitive pullback. -/
theorem futureModule_le_of_observe_mem_of_pullback_stable
    (M : Submodule k P.functionAlgebra)
    (observe_mem : ∀ o : P.Observation, P.observe o ∈ M)
    (pullback_stable :
      ∀ (a : G.Generator PUnit.unit) {f : P.functionAlgebra},
        f ∈ M → generatorPullback P a.1 f ∈ M) :
    futureModule P G ≤ M := by
  apply futureModule_le P G M
  intro w o
  induction w with
  | nil =>
      simpa only [wordPullback_nil] using observe_mem o
  | cons a w ih =>
      simpa only [wordPullback_cons] using pullback_stable a ih

/-- The future module is contained in the unital algebra it generates. -/
theorem futureModule_le_futureAlgebra :
    futureModule P G ≤ (futureAlgebra P G).toSubmodule := by
  intro f hf
  exact Algebra.subset_adjoin hf

/-- Pullback by an admitted primitive preserves the generated future
algebra. -/
theorem generatorPullback_mem_futureAlgebra
    (a : G.Generator PUnit.unit)
    {f : P.functionAlgebra}
    (hf : f ∈ futureAlgebra P G) :
    generatorPullback P a.1 f ∈ futureAlgebra P G := by
  let stablePreimage : Subalgebra k P.functionAlgebra :=
    (futureAlgebra P G).comap (generatorPullback P a.1)
  have hle : futureAlgebra P G ≤ stablePreimage := by
    unfold futureAlgebra
    apply Algebra.adjoin_le
    intro g hg
    change generatorPullback P a.1 g ∈ futureAlgebra P G
    exact
      futureModule_le_futureAlgebra P G
        (generatorPullback_mem_futureModule P G a hg)
  exact hle hf

/-- The generated future algebra is the least unital subalgebra containing
every admitted observation and stable under every admitted primitive
pullback. -/
theorem futureAlgebra_le_of_observe_mem_of_pullback_stable
    (B : Subalgebra k P.functionAlgebra)
    (observe_mem : ∀ o : P.Observation, P.observe o ∈ B)
    (pullback_stable :
      ∀ (a : G.Generator PUnit.unit) {f : P.functionAlgebra},
        f ∈ B → generatorPullback P a.1 f ∈ B) :
    futureAlgebra P G ≤ B := by
  have hmodule :
      futureModule P G ≤ B.toSubmodule :=
    futureModule_le_of_observe_mem_of_pullback_stable P G
      B.toSubmodule observe_mem pullback_stable
  apply Algebra.adjoin_le
  intro f hf
  exact hmodule hf

/-- Every admitted observation belongs to the generated future algebra. -/
theorem observe_mem_futureAlgebra
    (o : P.Observation) :
    P.observe o ∈ futureAlgebra P G :=
  futureModule_le_futureAlgebra P G (observe_mem_futureModule P G o)

/-! ## Point fibers -/

/-- Equality on every scalar word-pullback observation. -/
def WordFiber (x y : P.State) : Prop :=
  ∀ (w : List (G.Generator PUnit.unit)) (o : P.Observation),
    (P.observe o : P.State → k) (wordMap P G w x) =
      (P.observe o : P.State → k) (wordMap P G w y)

/-- Equality on every element of the linear future module. -/
def ModuleFiber (x y : P.State) : Prop :=
  ∀ f : futureModule P G,
    (f.1 : P.State → k) x = (f.1 : P.State → k) y

/-- Equality on every element of the generated function algebra. -/
def AlgebraFiber (x y : P.State) : Prop :=
  ∀ f : futureAlgebra P G,
    (f.1 : P.State → k) x = (f.1 : P.State → k) y

/-- The subalgebra of ambient functions whose evaluations at `x` and `y`
agree.  It is the choice-free target used to prove that generated-algebra
closure does not refine module point fibers. -/
def evaluationEqualizer (x y : P.State) :
    Subalgebra k P.functionAlgebra where
  carrier :=
    {f | (f : P.State → k) x = (f : P.State → k) y}
  mul_mem' hf hg := congrArg₂ (· * ·) hf hg
  add_mem' hf hg := congrArg₂ (· + ·) hf hg
  algebraMap_mem' _ := rfl

/-- The scalar-word relation as a relation family on the one-color typed
system. -/
def scalarWordRelation :
    RelationFamily (typedSystem P G) :=
  fun _ x y => WordFiber P G x y

/-- Scalar-word equality is a sound typed future congruence. -/
theorem scalarWordRelation_sound :
    IsSoundFutureCongruence
      (typedSystem P G) (scalarWordRelation P G) where
  refl := by
    intro c x
    cases c
    intro w o
    rfl
  symm := by
    intro c x y hxy
    cases c
    intro w o
    exact (hxy w o).symm
  trans := by
    intro c x y z hxy hyz
    cases c
    intro w o
    exact (hxy w o).trans (hyz w o)
  stable := by
    intro c a x y hxy
    cases c
    change
      OutcomeDoctrine.Outcome.Rel (scalarWordRelation P G)
        (.live PUnit.unit PUnit.unit (P.transition a.1 x))
        (.live PUnit.unit PUnit.unit (P.transition a.1 y))
    exact @OutcomeDoctrine.Outcome.Rel.live
      (totalDoctrine P)
      (fun _ => P.State)
      (fun _ => P.State)
      PUnit.unit
      a.1
      (scalarWordRelation P G)
      PUnit.unit
      PUnit.unit
      (P.transition a.1 x)
      (P.transition a.1 y)
      (by
        intro w o
        exact hxy (a :: w) o)
  observes := by
    intro c x y hxy
    cases c
    intro o
    exact hxy [] o

/-! ## `FMF-LOCAL-018`: typed/scalar and fiber agreement -/

/-- Every all-word scalar fiber is contained in the greatest sound typed
future congruence. -/
theorem wordFiber_implies_futureEquivalent
    {x y : P.State}
    (hxy : WordFiber P G x y) :
    FutureEquivalent (typedSystem P G) PUnit.unit x y :=
  soundCongruence_le_futureEquivalent
    (X := typedSystem P G)
    (scalarWordRelation_sound P G)
    PUnit.unit x y hxy

/-- Typed future equivalence forces equality after every admitted word. -/
theorem futureEquivalent_implies_wordFiber
    {x y : P.State}
    (hxy : FutureEquivalent (typedSystem P G) PUnit.unit x y) :
    WordFiber P G x y := by
  intro w
  induction w generalizing x y with
  | nil =>
      intro o
      exact hxy 0 o
  | cons a w ih =>
      intro o
      have hs :=
        (futureEquivalent_sound (X := typedSystem P G)).stable a hxy
      cases hs with
      | live tag label related =>
          exact ih related o

/-- The typed relation is exactly the common scalar-word kernel. -/
theorem futureEquivalent_iff_wordFiber
    (x y : P.State) :
    FutureEquivalent (typedSystem P G) PUnit.unit x y ↔
      WordFiber P G x y :=
  ⟨futureEquivalent_implies_wordFiber P G,
    wordFiber_implies_futureEquivalent P G⟩

/-- Pointwise form of (8.0a): the kernel of the complete typed signature is
the intersection of the scalar word-observation kernels. -/
theorem completeSignature_eq_iff_wordFiber
    (x y : P.State) :
    completeSignature (typedSystem P G) PUnit.unit x =
        completeSignature (typedSystem P G) PUnit.unit y ↔
      WordFiber P G x y := by
  constructor
  · intro h
    exact futureEquivalent_implies_wordFiber P G
      ((futureEquivalent_iff_completeSignature_eq
        (X := typedSystem P G) PUnit.unit x y).2 h)
  · intro h
    exact
      (futureEquivalent_iff_completeSignature_eq
        (X := typedSystem P G) PUnit.unit x y).1
        (wordFiber_implies_futureEquivalent P G h)

/-- Taking the linear span of the scalar word observations does not change
their joint point fibers. -/
theorem wordFiber_iff_moduleFiber
    (x y : P.State) :
    WordFiber P G x y ↔ ModuleFiber P G x y := by
  constructor
  · intro hword f
    rcases f with ⟨f, hf⟩
    change (f : P.State → k) x = (f : P.State → k) y
    induction hf using Submodule.span_induction with
    | mem f hf =>
        rcases hf with ⟨w, o, rfl⟩
        simpa only [wordPullback_apply] using hword w o
    | zero =>
        rfl
    | add f g hf hg ihf ihg =>
        exact congrArg₂ (· + ·) ihf ihg
    | smul r f hf ih =>
        exact congrArg (fun z => r * z) ih
  · intro hmodule w o
    have hf :
        wordPullback P G w (P.observe o) ∈
          futureModule P G :=
      futureGenerator_mem_futureModule P G
        (wordPullback_mem_futureGeneratorSet P G w o)
    have h :=
      hmodule
        ⟨wordPullback P G w (P.observe o), hf⟩
    simpa only [wordPullback_apply] using h

/-- Adjoining polynomial combinations of the future module does not change
its joint point fibers. -/
theorem moduleFiber_iff_algebraFiber
    (x y : P.State) :
    ModuleFiber P G x y ↔ AlgebraFiber P G x y := by
  constructor
  · intro hmodule f
    have hle :
        futureAlgebra P G ≤ evaluationEqualizer P x y := by
      exact Algebra.adjoin_le fun g hg =>
        hmodule ⟨g, hg⟩
    exact hle f.2
  · intro halgebra f
    exact halgebra
      ⟨f.1, Algebra.subset_adjoin f.2⟩

/-- Exact typed/module/algebra fiber agreement (8.3). -/
theorem typed_to_polynomial_fiber_agreement
    (x y : P.State) :
    FutureEquivalent (typedSystem P G) PUnit.unit x y ↔
      ModuleFiber P G x y ∧ AlgebraFiber P G x y := by
  constructor
  · intro h
    have hw := (futureEquivalent_iff_wordFiber P G x y).1 h
    have hm := (wordFiber_iff_moduleFiber P G x y).1 hw
    exact ⟨hm, (moduleFiber_iff_algebraFiber P G x y).1 hm⟩
  · intro h
    exact (futureEquivalent_iff_wordFiber P G x y).2
      ((wordFiber_iff_moduleFiber P G x y).2 h.1)

theorem futureEquivalent_iff_moduleFiber
    (x y : P.State) :
    FutureEquivalent (typedSystem P G) PUnit.unit x y ↔
      ModuleFiber P G x y := by
  rw [futureEquivalent_iff_wordFiber, wordFiber_iff_moduleFiber]

theorem futureEquivalent_iff_algebraFiber
    (x y : P.State) :
    FutureEquivalent (typedSystem P G) PUnit.unit x y ↔
      AlgebraFiber P G x y := by
  rw [futureEquivalent_iff_moduleFiber, moduleFiber_iff_algebraFiber]

/-! ## Representative-free realized algebra-evaluation image -/

/-- Evaluation of the generated embedded algebra at one realized source
state. -/
def algebraEvaluation
    (x : P.State) :
    futureAlgebra P G →ₐ[k] k where
  toFun f := (f.1 : P.State → k) x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem algebraEvaluation_apply
    (x : P.State)
    (f : futureAlgebra P G) :
    algebraEvaluation P G x f = (f.1 : P.State → k) x :=
  rfl

/-- The algebra-evaluation image leg descended through the effective future
quotient.  Its definition uses `Quotient.lift`, never a selected
representative. -/
def crystalAlgebraEvaluation :
    CrystalState (typedSystem P G) PUnit.unit →
      (futureAlgebra P G →ₐ[k] k) :=
  Quotient.lift
    (algebraEvaluation P G)
    (fun x y hxy =>
      AlgHom.ext fun f =>
        (futureEquivalent_iff_algebraFiber P G x y).1 hxy f)

@[simp] theorem crystalAlgebraEvaluation_factorization
    (x : P.State) :
    crystalAlgebraEvaluation P G
        (crystalQuotient (typedSystem P G) PUnit.unit x) =
      algebraEvaluation P G x :=
  rfl

/-- The quotient-to-evaluation image leg is injective. -/
theorem crystalAlgebraEvaluation_injective :
    Function.Injective (crystalAlgebraEvaluation P G) := by
  intro q q' hqq'
  revert hqq'
  refine Quotient.inductionOn q ?_
  intro x
  refine Quotient.inductionOn q' ?_
  intro y hxy
  apply Quotient.sound
  apply (futureEquivalent_iff_algebraFiber P G x y).2
  intro f
  exact congrArg (fun e => e f) hxy

/-- The image leg has exactly the literal realized range of algebra
evaluation.  This is the representative-free range form of
`Q_G ≅ ev_{A_G}(X)`. -/
theorem crystalAlgebraEvaluation_range_iff
    (e : futureAlgebra P G →ₐ[k] k) :
    (∃ q : CrystalState (typedSystem P G) PUnit.unit,
        crystalAlgebraEvaluation P G q = e) ↔
      ∃ x : P.State, algebraEvaluation P G x = e := by
  constructor
  · intro h
    rcases h with ⟨q, hq⟩
    revert hq
    refine Quotient.inductionOn q ?_
    intro x hx
    exact ⟨x, hx⟩
  · intro h
    rcases h with ⟨x, hx⟩
    exact
      ⟨crystalQuotient (typedSystem P G) PUnit.unit x, hx⟩

end VerificationKernel.Mechanics.Polynomial
