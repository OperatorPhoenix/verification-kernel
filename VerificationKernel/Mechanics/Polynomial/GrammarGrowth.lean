import VerificationKernel.Mechanics.Core.Grammar
import VerificationKernel.Mechanics.Polynomial.FutureAlgebra

/-!
# Fixed-carrier polynomial grammar growth

Generic encoding of `FMF-LOCAL-021` at its exact three-layer scope.

For two literal generator rosters on one fixed polynomial mechanics, this
file transports old words into the fine roster, proves monotonicity of the
cyclic future module, generated future algebra, and future-state relation,
and isolates the three strict-growth propositions.  The two strictness
implications force exactly the four patterns `000`, `001`, `011`, and `111`.

The growth propositions are not computable Boolean decisions: equality of
the generally infinite submodules, subalgebras, and future relations is not
assumed decidable.  Literal path growth and algebraic dimension are separate
axes and do not enter the three flags.

This file proves no semialgebraic realized-image theorem, no control
instantiation, no carrier-changing comparison, and no packet theorem.
-/

universe uSemantic uState

namespace VerificationKernel.Mechanics.Polynomial

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

variable
    {k : Type uSemantic}
    [Field k]
    (P : PolynomialMechanics k)
    {G H : GeneratorRoster (totalDoctrine P)}

/-! ## Exact transport of retained words -/

/-- Map an old literal word to the fine roster without changing any ambient
generator or the order of execution. -/
def rosterWordMap
    (u : GeneratorRoster.Inclusion G H) :
    List (G.Generator PUnit.unit) →
      List (H.Generator PUnit.unit) :=
  List.map u.mapGenerator

@[simp] theorem rosterWordMap_nil
    (u : GeneratorRoster.Inclusion G H) :
    rosterWordMap P u [] = [] :=
  rfl

@[simp] theorem rosterWordMap_cons
    (u : GeneratorRoster.Inclusion G H)
    (a : G.Generator PUnit.unit)
    (w : List (G.Generator PUnit.unit)) :
    rosterWordMap P u (a :: w) =
      u.mapGenerator a :: rosterWordMap P u w :=
  rfl

/-- Transporting a word along a literal roster inclusion preserves its
extensional state map exactly. -/
@[simp] theorem wordMap_rosterWordMap
    (u : GeneratorRoster.Inclusion G H)
    (w : List (G.Generator PUnit.unit))
    (x : P.State) :
    wordMap P H (rosterWordMap P u w) x =
      wordMap P G w x := by
  induction w generalizing x with
  | nil =>
      rfl
  | cons a w ih =>
      change
        wordMap P H (rosterWordMap P u w)
            (P.transition a.1 x) =
          wordMap P G w (P.transition a.1 x)
      exact ih (P.transition a.1 x)

/-- Contravariant pullback also transports exactly.  Since list cons is
preserved, primitive pullback still prepends the retained generator. -/
@[simp] theorem wordPullback_rosterWordMap
    (u : GeneratorRoster.Inclusion G H)
    (w : List (G.Generator PUnit.unit))
    (f : P.functionAlgebra) :
    wordPullback P H (rosterWordMap P u w) f =
      wordPullback P G w f := by
  induction w with
  | nil =>
      rfl
  | cons a w ih =>
      change
        generatorPullback P a.1
            (wordPullback P H (rosterWordMap P u w) f) =
          generatorPullback P a.1
            (wordPullback P G w f)
      rw [ih]

/-! ## Fixed-carrier monotonicity -/

/-- Strict reduct of the fine polynomial system is definitionally the
polynomial system interpreted on the old roster. -/
@[simp] theorem reduct_typedSystem
    (u : GeneratorRoster.Inclusion G H) :
    DeterministicSystem.Grammar.Inclusion.reduct u
        (typedSystem P H) =
      typedSystem P G :=
  rfl

/-- Every old scalar word-observation is literally a fine
word-observation. -/
theorem futureGeneratorSet_mono
    (u : GeneratorRoster.Inclusion G H) :
    futureGeneratorSet P G ⊆ futureGeneratorSet P H := by
  intro f hf
  rcases hf with ⟨w, o, rfl⟩
  refine ⟨rosterWordMap P u w, o, ?_⟩
  exact wordPullback_rosterWordMap P u w (P.observe o)

/-- Grammar extension enlarges, or leaves fixed, the cyclic future module. -/
theorem futureModule_mono
    (u : GeneratorRoster.Inclusion G H) :
    futureModule P G ≤ futureModule P H := by
  apply Submodule.span_mono
  exact futureGeneratorSet_mono P u

/-- Grammar extension enlarges, or leaves fixed, the embedded generated
future algebra. -/
theorem futureAlgebra_mono
    (u : GeneratorRoster.Inclusion G H) :
    futureAlgebra P G ≤ futureAlgebra P H := by
  unfold futureAlgebra
  exact Algebra.adjoin_mono (futureModule_mono P u)

/-- Every fine future equivalence remains an old-roster future equivalence
on the identical carrier. -/
theorem fineFuture_le_coarse_polynomial
    (u : GeneratorRoster.Inclusion G H)
    {x y : P.State}
    (hxy :
      FutureEquivalent (typedSystem P H) PUnit.unit x y) :
    FutureEquivalent (typedSystem P G) PUnit.unit x y := by
  have coarse :=
    DeterministicSystem.Grammar.fineFuture_le_coarse
      u (typedSystem P H) PUnit.unit x y hxy
  simpa only [reduct_typedSystem] using coarse

/-! ## The three strict-growth flags -/

/-- Strict state growth means that some old future-equivalence class is
split by the fine grammar.  Fine-to-coarse containment is supplied
separately by `fineFuture_le_coarse_polynomial`. -/
def StateGrows
    (_u : GeneratorRoster.Inclusion G H) : Prop :=
  ∃ x y : P.State,
    FutureEquivalent (typedSystem P G) PUnit.unit x y ∧
      ¬ FutureEquivalent (typedSystem P H) PUnit.unit x y

/-- Strict growth of the embedded generated future algebra. -/
def AlgebraGrows
    (_u : GeneratorRoster.Inclusion G H) : Prop :=
  futureAlgebra P G < futureAlgebra P H

/-- Strict growth of the cyclic linear future module. -/
def ModuleGrows
    (_u : GeneratorRoster.Inclusion G H) : Prop :=
  futureModule P G < futureModule P H

/-- State refinement forces strict algebra growth.  If the two embedded
algebras were equal, their exact joint-fiber relations would be equal. -/
theorem stateGrows_implies_algebraGrows
    (u : GeneratorRoster.Inclusion G H) :
    StateGrows P u → AlgebraGrows P u := by
  rintro ⟨x, y, hcoarse, hnotFine⟩
  apply lt_of_le_of_ne (futureAlgebra_mono P u)
  intro hEq
  apply hnotFine
  apply (futureEquivalent_iff_algebraFiber P H x y).2
  unfold AlgebraFiber
  rw [← hEq]
  exact (futureEquivalent_iff_algebraFiber P G x y).1 hcoarse

/-- Strict algebra growth forces strict module growth because each future
algebra is exactly the unital algebra generated by its future module. -/
theorem algebraGrows_implies_moduleGrows
    (u : GeneratorRoster.Inclusion G H) :
    AlgebraGrows P u → ModuleGrows P u := by
  intro hAlgebra
  apply lt_of_le_of_ne (futureModule_mono P u)
  intro hModuleEq
  apply (ne_of_lt hAlgebra)
  unfold futureAlgebra
  rw [hModuleEq]

/-- Proposition-level form of
`delta_Q ≤ delta_A ≤ delta_F`. -/
theorem growthFlags_ordered
    (u : GeneratorRoster.Inclusion G H) :
    (StateGrows P u → AlgebraGrows P u) ∧
      (AlgebraGrows P u → ModuleGrows P u) :=
  ⟨stateGrows_implies_algebraGrows P u,
    algebraGrows_implies_moduleGrows P u⟩

/-- The three ordered strict-growth propositions allow only the four words
`000`, `001`, `011`, and `111`. -/
theorem growthPatterns_exhaustive
    (u : GeneratorRoster.Inclusion G H) :
    let q := StateGrows P u
    let a := AlgebraGrows P u
    let f := ModuleGrows P u
    (¬ q ∧ ¬ a ∧ ¬ f) ∨
      (¬ q ∧ ¬ a ∧ f) ∨
      (¬ q ∧ a ∧ f) ∨
      (q ∧ a ∧ f) := by
  classical
  dsimp
  by_cases hq : StateGrows P u
  · exact Or.inr (Or.inr (Or.inr
      ⟨hq,
        stateGrows_implies_algebraGrows P u hq,
        algebraGrows_implies_moduleGrows P u
          (stateGrows_implies_algebraGrows P u hq)⟩))
  · by_cases ha : AlgebraGrows P u
    · exact Or.inr (Or.inr (Or.inl
        ⟨hq, ha, algebraGrows_implies_moduleGrows P u ha⟩))
    · by_cases hf : ModuleGrows P u
      · exact Or.inr (Or.inl ⟨hq, ha, hf⟩)
      · exact Or.inl ⟨hq, ha, hf⟩

/-! ## Exact one-operation specialization -/

/-- A literal fine roster is obtained from the old roster by adjoining the
single ambient operation `U`.  This is a manifest-facing scope guard; the
three-layer ordering itself holds for every literal roster inclusion. -/
def AdjoinsOne
    (_u : GeneratorRoster.Inclusion G H)
    (U : P.Generator) : Prop :=
  ¬ G.Admitted (c := PUnit.unit) U ∧
    H.Admitted (c := PUnit.unit) U ∧
    ∀ a : P.Generator,
      H.Admitted (c := PUnit.unit) a ↔
        G.Admitted (c := PUnit.unit) a ∨ a = U

/-- Manifest-facing one-operation form of the exact four-pattern theorem. -/
theorem singleOperation_growthPatterns
    (u : GeneratorRoster.Inclusion G H)
    {U : P.Generator}
    (_single : AdjoinsOne P u U) :
    let q := StateGrows P u
    let a := AlgebraGrows P u
    let f := ModuleGrows P u
    (¬ q ∧ ¬ a ∧ ¬ f) ∨
      (¬ q ∧ ¬ a ∧ f) ∨
      (¬ q ∧ a ∧ f) ∨
      (q ∧ a ∧ f) :=
  growthPatterns_exhaustive P u

end VerificationKernel.Mechanics.Polynomial
