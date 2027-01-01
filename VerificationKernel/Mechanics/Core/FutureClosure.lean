import Mathlib.Order.Defs.PartialOrder
import VerificationKernel.Mechanics.Core.FutureCongruence

/-!
# Right-adjoint future closure

Assistant-level encoding of `FMF-LOCAL-009`.

Equivalence-relation families and structural congruences are ordered by
pointwise inclusion.  For an equivalence family `K`, `futureClosure X K` is
the greatest structural congruence contained in `K`.  Its construction is the
intersection of all finite continuation tests generated from `K`.

Arbitrary meets below are internal meets of structural congruences.  A raw
pointwise intersection computes such a meet only when an index is explicitly
supplied.  No nullary raw-intersection or join-preservation theorem is stated.
-/

universe uSemantic uState uIndex

namespace VerificationKernel.Mechanics.Core
namespace DeterministicSystem

variable
    {D : OutcomeDoctrine.{uSemantic}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}
    {X : DeterministicSystem D G O}

/-- A color-indexed equivalence relation. -/
structure EquivalenceFamily
    (X : DeterministicSystem D G O) where
  rel : RelationFamily X
  refl : ∀ c x, rel c x x
  symm : ∀ c x y, rel c x y → rel c y x
  trans : ∀ c x y z, rel c x y → rel c y z → rel c x z

namespace EquivalenceFamily

/-- Equivalence families are equal when their relations agree pointwise. -/
@[ext] theorem ext
    {R S : EquivalenceFamily X}
    (h : ∀ c x y, R.rel c x y ↔ S.rel c x y) :
    R = S := by
  cases R with
  | mk r rRefl rSymm rTrans =>
      cases S with
      | mk s sRefl sSymm sTrans =>
          have hrs : r = s := by
            funext c x y
            exact propext (h c x y)
          cases hrs
          rfl

/-- The order on equivalence families is literal relation inclusion. -/
instance : PartialOrder (EquivalenceFamily X) where
  le R S := ∀ c x y, R.rel c x y → S.rel c x y
  le_refl := fun _ _ _ _ h => h
  le_trans := fun _ _ _ hRS hST c x y hxy => hST c x y (hRS c x y hxy)
  le_antisymm := by
    intro R S hRS hSR
    apply ext
    intro c x y
    exact ⟨hRS c x y, hSR c x y⟩

/-- Raw pointwise intersection of an arbitrary family of equivalence
relations.  For an empty index this is the universal equivalence relation. -/
def meet
    {ι : Type uIndex}
    (K : ι → EquivalenceFamily X) :
    EquivalenceFamily X where
  rel := fun c x y => ∀ i, (K i).rel c x y
  refl := fun c x i => (K i).refl c x
  symm := fun c x y h i => (K i).symm c x y (h i)
  trans := fun c x y z hxy hyz i =>
    (K i).trans c x y z (hxy i) (hyz i)

theorem meet_le
    {ι : Type uIndex}
    (K : ι → EquivalenceFamily X)
    (i : ι) :
    meet K ≤ K i :=
  fun _ _ _ h => h i

theorem le_meet
    {ι : Type uIndex}
    {K : ι → EquivalenceFamily X}
    {R : EquivalenceFamily X}
    (h : ∀ i, R ≤ K i) :
    R ≤ meet K :=
  fun c x y hxy i => h i c x y hxy

end EquivalenceFamily

/-- A structural congruence, with no observation-soundness field. -/
structure StructuralCongruence
    (X : DeterministicSystem D G O) where
  rel : RelationFamily X
  isStructural : IsStructuralCongruence X rel

namespace StructuralCongruence

/-- Structural congruences are equal when their relations agree pointwise. -/
@[ext] theorem ext
    {C B : StructuralCongruence X}
    (h : ∀ c x y, C.rel c x y ↔ B.rel c x y) :
    C = B := by
  cases C with
  | mk c hc =>
      cases B with
      | mk b hb =>
          have hcb : c = b := by
            funext d x y
            exact propext (h d x y)
          cases hcb
          rfl

/-- The order on structural congruences is literal relation inclusion. -/
instance : PartialOrder (StructuralCongruence X) where
  le C B := ∀ c x y, C.rel c x y → B.rel c x y
  le_refl := fun _ _ _ _ h => h
  le_trans := fun _ _ _ hCB hBA c x y hxy => hBA c x y (hCB c x y hxy)
  le_antisymm := by
    intro C B hCB hBC
    apply ext
    intro c x y
    exact ⟨hCB c x y, hBC c x y⟩

/-- Inclusion of structural congruences into equivalence families. -/
def inclusion (C : StructuralCongruence X) : EquivalenceFamily X where
  rel := C.rel
  refl := C.isStructural.refl
  symm := C.isStructural.symm
  trans := C.isStructural.trans

@[simp] theorem inclusion_rel
    (C : StructuralCongruence X)
    (c : D.Color)
    (x y : X.State c) :
    (inclusion C).rel c x y ↔ C.rel c x y :=
  Iff.rfl

theorem inclusion_mono
    {C B : StructuralCongruence X}
    (h : C ≤ B) :
    inclusion C ≤ inclusion B :=
  h

end StructuralCongruence

/-- Structural one-step preservation, without an observation bound. -/
def StructuralStep
    (X : DeterministicSystem D G O)
    (R : RelationFamily X) :
    RelationFamily X :=
  fun c x y =>
    ∀ a : G.Generator c,
      OutcomeDoctrine.Outcome.Rel R (X.evaluate a x) (X.evaluate a y)

/-- Finite continuation tests relative to an arbitrary equivalence family.
The same ambient bound `K` is retained at every depth. -/
def RelativeDepth
    (X : DeterministicSystem D G O)
    (K : EquivalenceFamily X) :
    Nat → RelationFamily X
  | 0 => K.rel
  | Nat.succ n =>
      fun c x y =>
        K.rel c x y ∧ StructuralStep X (RelativeDepth X K n) c x y

private theorem outcomeRel_refl
    {R : RelationFamily X}
    (hR : ∀ c x, R c x x)
    {c : D.Color}
    {a : D.Generator c}
    (u : D.Outcome X.State a) :
    OutcomeDoctrine.Outcome.Rel R u u := by
  cases u with
  | live tag label next =>
      exact .live tag label (hR _ next)
  | nonlive tag payload =>
      exact .nonlive tag payload
  | excluded witness =>
      exact .excluded witness witness

private theorem outcomeRel_symm
    {R : RelationFamily X}
    (hR : ∀ c x y, R c x y → R c y x)
    {c : D.Color}
    {a : D.Generator c}
    {u v : D.Outcome X.State a}
    (huv : OutcomeDoctrine.Outcome.Rel R u v) :
    OutcomeDoctrine.Outcome.Rel R v u := by
  cases huv with
  | live tag label related =>
      exact .live tag label (hR _ _ _ related)
  | nonlive tag payload =>
      exact .nonlive tag payload
  | excluded left right =>
      exact .excluded right left

private theorem outcomeRel_trans
    {R : RelationFamily X}
    (hR : ∀ c x y z, R c x y → R c y z → R c x z)
    {c : D.Color}
    {a : D.Generator c}
    {u v w : D.Outcome X.State a}
    (huv : OutcomeDoctrine.Outcome.Rel R u v)
    (hvw : OutcomeDoctrine.Outcome.Rel R v w) :
    OutcomeDoctrine.Outcome.Rel R u w := by
  cases huv with
  | live tag label hxy =>
      cases hvw with
      | live _ _ hyz =>
          exact .live tag label (hR _ _ _ _ hxy hyz)
  | nonlive tag payload =>
      cases hvw with
      | nonlive _ _ =>
          exact .nonlive tag payload
  | excluded left middle =>
      cases hvw with
      | excluded _ right =>
          exact .excluded left right

theorem relativeDepth_refl
    (K : EquivalenceFamily X)
    (n : Nat)
    (c : D.Color)
    (x : X.State c) :
    RelativeDepth X K n c x x := by
  induction n generalizing c x with
  | zero =>
      exact K.refl c x
  | succ n ih =>
      exact ⟨K.refl c x, fun a =>
        outcomeRel_refl
          (R := RelativeDepth X K n)
          (fun d y => ih d y)
          (X.evaluate a x)⟩

theorem relativeDepth_symm
    (K : EquivalenceFamily X)
    (n : Nat)
    {c : D.Color}
    {x y : X.State c}
    (hxy : RelativeDepth X K n c x y) :
    RelativeDepth X K n c y x := by
  induction n generalizing c x y with
  | zero =>
      exact K.symm c x y hxy
  | succ n ih =>
      exact ⟨K.symm c x y hxy.1, fun a =>
        outcomeRel_symm
          (fun d u v huv =>
            ih (c := d) (x := u) (y := v) huv)
          (hxy.2 a)⟩

theorem relativeDepth_trans
    (K : EquivalenceFamily X)
    (n : Nat)
    {c : D.Color}
    {x y z : X.State c}
    (hxy : RelativeDepth X K n c x y)
    (hyz : RelativeDepth X K n c y z) :
    RelativeDepth X K n c x z := by
  induction n generalizing c x y z with
  | zero =>
      exact K.trans c x y z hxy hyz
  | succ n ih =>
      exact ⟨K.trans c x y z hxy.1 hyz.1, fun a =>
        outcomeRel_trans
          (fun d u v w huv hvw =>
            ih (c := d) (x := u) (y := v) (z := w) huv hvw)
          (hxy.2 a)
          (hyz.2 a)⟩

/-- The greatest structural congruence contained in `K`. -/
def futureClosure
    (X : DeterministicSystem D G O)
    (K : EquivalenceFamily X) :
    StructuralCongruence X where
  rel := fun c x y => ∀ n, RelativeDepth X K n c x y
  isStructural := {
    refl := fun c x n => relativeDepth_refl K n c x
    symm := fun c x y hxy n => relativeDepth_symm K n (hxy n)
    trans := fun c x y z hxy hyz n =>
      relativeDepth_trans K n (hxy n) (hyz n)
    stable := by
      intro c a x y hxy
      exact
        (outcomeRel_forall_iff
          (X := X)
          0
          (fun n => RelativeDepth X K n)
          (X.evaluate a x)
          (X.evaluate a y)).2
          (fun n => (hxy (Nat.succ n)).2 a)
  }

theorem futureClosure_le
    (K : EquivalenceFamily X) :
    StructuralCongruence.inclusion (futureClosure X K) ≤ K :=
  fun _ _ _ hxy => hxy 0

private theorem structural_le_relativeDepth
    (C : StructuralCongruence X)
    (K : EquivalenceFamily X)
    (hCK : StructuralCongruence.inclusion C ≤ K) :
    ∀ n c x y, C.rel c x y → RelativeDepth X K n c x y := by
  intro n
  induction n with
  | zero =>
      exact fun c x y hxy => hCK c x y hxy
  | succ n ih =>
      intro c x y hxy
      exact ⟨hCK c x y hxy, fun a =>
        OutcomeDoctrine.Outcome.Rel.mono
          (fun d u v huv => ih d u v huv)
          (C.isStructural.stable a hxy)⟩

/-- Exact order orientation of the right adjunction:
`j(C) ≤ K` if and only if `C ≤ Γ(K)`. -/
theorem inclusion_le_iff_le_futureClosure
    (C : StructuralCongruence X)
    (K : EquivalenceFamily X) :
    StructuralCongruence.inclusion C ≤ K ↔
      C ≤ futureClosure X K := by
  constructor
  · intro hCK c x y hxy n
    exact structural_le_relativeDepth C K hCK n c x y hxy
  · intro hCK
    exact le_trans
      (StructuralCongruence.inclusion_mono hCK)
      (futureClosure_le K)

/-- Monotonicity of right-adjoint future closure. -/
theorem futureClosure_mono
    {K L : EquivalenceFamily X}
    (hKL : K ≤ L) :
    futureClosure X K ≤ futureClosure X L := by
  exact
    (inclusion_le_iff_le_futureClosure (futureClosure X K) L).1
      (le_trans (futureClosure_le K) hKL)

/-- The present-observation kernel as an equivalence family. -/
def presentEquivalence
    (X : DeterministicSystem D G O) :
    EquivalenceFamily X where
  rel := PresentEquivalent X
  refl := fun _ _ _ => rfl
  symm := fun _ _ _ h i => (h i).symm
  trans := fun _ _ _ _ hxy hyz i => (hxy i).trans (hyz i)

/-- The already-established complete-future relation as a structural
congruence. -/
def completeFutureCongruence
    (X : DeterministicSystem D G O) :
    StructuralCongruence X where
  rel := FutureEquivalent X
  isStructural := futureEquivalent_sound.toIsStructuralCongruence

/-- The greatest future congruence is closure of present equality:
`E_G = Γ_G(E^(0))`. -/
theorem completeFutureCongruence_eq_futureClosure_present :
    completeFutureCongruence X =
      futureClosure X (presentEquivalence X) := by
  apply le_antisymm
  · exact
      (inclusion_le_iff_le_futureClosure
        (completeFutureCongruence X)
        (presentEquivalence X)).1
        (fun _ _ _ hxy => hxy 0)
  · intro c x y hxy
    exact soundCongruence_le_futureEquivalent
      {
        (futureClosure X (presentEquivalence X)).isStructural with
        observes := fun h => futureClosure_le (presentEquivalence X) _ _ _ h
      }
      c x y hxy

/-- Arbitrary internal meet of structural congruences.  At an empty index this
is `Γ(top)`, not a raw universal structural relation. -/
def structuralMeet
    {ι : Type uIndex}
    (C : ι → StructuralCongruence X) :
    StructuralCongruence X :=
  futureClosure X
    (EquivalenceFamily.meet (fun i => StructuralCongruence.inclusion (C i)))

theorem structuralMeet_le
    {ι : Type uIndex}
    (C : ι → StructuralCongruence X)
    (i : ι) :
    structuralMeet C ≤ C i := by
  intro c x y hxy
  exact
    (futureClosure_le
      (EquivalenceFamily.meet
        (fun i => StructuralCongruence.inclusion (C i))))
      c x y hxy i

theorem le_structuralMeet
    {ι : Type uIndex}
    {C : ι → StructuralCongruence X}
    {B : StructuralCongruence X}
    (h : ∀ i, B ≤ C i) :
    B ≤ structuralMeet C := by
  apply
    (inclusion_le_iff_le_futureClosure B
      (EquivalenceFamily.meet
        (fun i => StructuralCongruence.inclusion (C i)))).1
  exact EquivalenceFamily.le_meet
    (fun i => StructuralCongruence.inclusion_mono (h i))

/-- Right-adjoint future closure preserves arbitrary meets, where the
codomain meet is the internal structural-congruence meet. -/
theorem futureClosure_meet
    {ι : Type uIndex}
    (K : ι → EquivalenceFamily X) :
    futureClosure X (EquivalenceFamily.meet K) =
      structuralMeet (fun i => futureClosure X (K i)) := by
  apply le_antisymm
  · apply le_structuralMeet
    intro i
    exact futureClosure_mono (EquivalenceFamily.meet_le K i)
  · apply
      (inclusion_le_iff_le_futureClosure
        (structuralMeet (fun i => futureClosure X (K i)))
        (EquivalenceFamily.meet K)).1
    apply EquivalenceFamily.le_meet
    intro i c x y hxy
    exact futureClosure_le (K i) c x y
      (structuralMeet_le (fun i => futureClosure X (K i)) i c x y hxy)

/-- For an explicitly nonempty family, its raw pointwise intersection is
itself a structural congruence. -/
def rawNonemptyStructuralMeet
    {ι : Type uIndex}
    (i0 : ι)
    (C : ι → StructuralCongruence X) :
    StructuralCongruence X where
  rel := fun c x y => ∀ i, (C i).rel c x y
  isStructural := {
    refl := fun c x i => (C i).isStructural.refl c x
    symm := fun c x y hxy i => (C i).isStructural.symm c x y (hxy i)
    trans := fun c x y z hxy hyz i =>
      (C i).isStructural.trans c x y z (hxy i) (hyz i)
    stable := by
      intro c a x y hxy
      exact
        (outcomeRel_forall_iff
          (X := X)
          i0
          (fun i => (C i).rel)
          (X.evaluate a x)
          (X.evaluate a y)).2
          (fun i => (C i).isStructural.stable a (hxy i))
  }

/-- Raw pointwise intersection computes the internal meet when a witness of
nonemptiness is supplied. -/
theorem structuralMeet_eq_rawNonempty
    {ι : Type uIndex}
    (i0 : ι)
    (C : ι → StructuralCongruence X) :
    structuralMeet C = rawNonemptyStructuralMeet i0 C := by
  apply le_antisymm
  · intro c x y hxy i
    exact structuralMeet_le C i c x y hxy
  · apply le_structuralMeet
    intro i c x y hxy
    exact hxy i

theorem structuralMeet_rel_iff
    {ι : Type uIndex}
    (i0 : ι)
    (C : ι → StructuralCongruence X)
    (c : D.Color)
    (x y : X.State c) :
    (structuralMeet C).rel c x y ↔
      ∀ i, (C i).rel c x y := by
  rw [structuralMeet_eq_rawNonempty i0 C]
  rfl

/-- In the explicitly nonempty case, meet preservation is the familiar raw
pointwise-intersection formula. -/
theorem futureClosure_rawMeet_iff
    {ι : Type uIndex}
    (i0 : ι)
    (K : ι → EquivalenceFamily X)
    (c : D.Color)
    (x y : X.State c) :
    (futureClosure X (EquivalenceFamily.meet K)).rel c x y ↔
      ∀ i, (futureClosure X (K i)).rel c x y := by
  rw [futureClosure_meet K]
  exact structuralMeet_rel_iff i0 _ c x y

end DeterministicSystem
end VerificationKernel.Mechanics.Core
