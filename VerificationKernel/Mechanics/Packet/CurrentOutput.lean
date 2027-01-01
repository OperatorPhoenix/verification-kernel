import VerificationKernel.Mechanics.Core.Crystallization

/-!
# Current-output quotients beneath deterministic future state

Encoding of F2 unit 025.

An arbitrary current output or score receives a map from crystallized future
state only under the explicit hypothesis that it is constant on complete
future-equivalence classes.  Registered depth-zero observations discharge
that hypothesis directly.  The resulting map is a canonical surjection from
the future quotient to the output-kernel quotient.

This file selects no quotient representative, constructs no inverse, and
does not identify current-output state with future state.  It proves no
packet comparison, exact-score interpretation, or carrier-changing result.
-/

universe uSemantic uState uValue

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

variable
    {D : OutcomeDoctrine.{uSemantic}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}

/-- An arbitrary current output is admissible for the future-to-output
comparison exactly when it is constant on complete future classes. -/
def DescendsThroughFuture
    (X : DeterministicSystem D G O)
    (c : D.Color)
    {V : Type uValue}
    (o : X.State c → V) : Prop :=
  ∀ x y, FutureEquivalent X c x y → o x = o y

/-- The kernel setoid of a declared output.  This is the local spelling of
`Setoid.ker o` for the present Lean environment, whose imported API does not
export that name. -/
def outputSetoid
    {S : Type uState}
    {V : Type uValue}
    (o : S → V) :
    Setoid S where
  r x y := o x = o y
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun hxy hyz => hxy.trans hyz
  }

/-- Current-output state is the effective quotient by equality of the
declared output value. -/
def OutputState
    {S : Type uState}
    {V : Type uValue}
    (o : S → V) :
    Type uState :=
  Quotient (outputSetoid o)

/-- Canonical projection to current-output state. -/
def outputQuotient
    {S : Type uState}
    {V : Type uValue}
    (o : S → V) :
    S → OutputState o :=
  Quotient.mk (outputSetoid o)

/-- The canonical comparison from complete future state to current-output
state, defined without selecting a source representative. -/
def futureToOutputState
    (X : DeterministicSystem D G O)
    (c : D.Color)
    {V : Type uValue}
    (o : X.State c → V)
    (descends : DescendsThroughFuture X c o) :
    CrystalState X c → OutputState o :=
  Quotient.lift
    (outputQuotient o)
    (fun x y hxy =>
      Quotient.sound (descends x y hxy))

/-- The comparison factors the source output projection through the future
quotient. -/
@[simp] theorem futureToOutputState_factorization
    (X : DeterministicSystem D G O)
    (c : D.Color)
    {V : Type uValue}
    (o : X.State c → V)
    (descends : DescendsThroughFuture X c o)
    (x : X.State c) :
    futureToOutputState X c o descends
        (crystalQuotient X c x) =
      outputQuotient o x :=
  rfl

/-- Function-level source triangle. -/
theorem futureToOutputState_triangle
    (X : DeterministicSystem D G O)
    (c : D.Color)
    {V : Type uValue}
    (o : X.State c → V)
    (descends : DescendsThroughFuture X c o) :
    futureToOutputState X c o descends ∘
        crystalQuotient X c =
      outputQuotient o := by
  funext x
  rfl

/-- Every output-kernel class is reached by the future class of the same
source state. -/
theorem futureToOutputState_surjective
    (X : DeterministicSystem D G O)
    (c : D.Color)
    {V : Type uValue}
    (o : X.State c → V)
    (descends : DescendsThroughFuture X c o) :
    Function.Surjective
      (futureToOutputState X c o descends) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨crystalQuotient X c x, rfl⟩

/-- The source triangle uniquely determines the future-to-output comparison.
No inverse or representative selector is used. -/
theorem futureToOutputState_unique
    (X : DeterministicSystem D G O)
    (c : D.Color)
    {V : Type uValue}
    (o : X.State c → V)
    (descends : DescendsThroughFuture X c o)
    (f : CrystalState X c → OutputState o)
    (triangle :
      f ∘ crystalQuotient X c = outputQuotient o) :
    f = futureToOutputState X c o descends := by
  funext q
  obtain ⟨x, rfl⟩ := crystalQuotient_surjective X c q
  calc
    f (crystalQuotient X c x) =
        outputQuotient o x := by
          simpa [Function.comp_apply] using congrFun triangle x
    _ =
        futureToOutputState X c o descends
          (crystalQuotient X c x) :=
      (futureToOutputState_factorization X c o descends x).symm

/-! ## Registered depth-zero observations -/

/-- Every registered present observation is constant on complete future
classes, by the depth-zero component of `FutureEquivalent`. -/
theorem observation_descendsThroughFuture
    (X : DeterministicSystem D G O)
    {c : D.Color}
    (i : O.Name c) :
    DescendsThroughFuture X c (X.observe i) := by
  intro x y hxy
  exact hxy 0 i

/-- Canonical future-to-current-state comparison for one registered
observation. -/
def futureToObservationState
    (X : DeterministicSystem D G O)
    {c : D.Color}
    (i : O.Name c) :
    CrystalState X c → OutputState (X.observe i) :=
  futureToOutputState X c (X.observe i)
    (observation_descendsThroughFuture X i)

@[simp] theorem futureToObservationState_factorization
    (X : DeterministicSystem D G O)
    {c : D.Color}
    (i : O.Name c)
    (x : X.State c) :
    futureToObservationState X i
        (crystalQuotient X c x) =
      outputQuotient (X.observe i) x :=
  rfl

/-- For every registered observation, the future quotient canonically
surjects onto the quotient by the observation kernel:
`X / E_infinity → X / ker(o_i)`. -/
theorem futureToObservationState_surjective
    (X : DeterministicSystem D G O)
    {c : D.Color}
    (i : O.Name c) :
    Function.Surjective
      (futureToObservationState X i) :=
  futureToOutputState_surjective X c (X.observe i)
    (observation_descendsThroughFuture X i)

end VerificationKernel.Mechanics.Packet
