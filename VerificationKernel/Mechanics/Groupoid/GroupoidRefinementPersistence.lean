import VerificationKernel.Mechanics.Groupoid.ExtensionHomotopyFiber
import VerificationKernel.Mechanics.Groupoid.FiniteGroupoidStatus
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Groupoid refinement persistence

F4 Unit 6, raw declaration-refinement layer.

For a stronger extension groupoid `Strong` and a weaker extension groupoid
`Weak`, the canonical variance retained here is only a functor

`U : Strong ⥤ Weak`.

The marked strong lifts of a weak object are the literal Unit 4 iso-comma
groupoid `extensionHomotopyFiber U x`.  Their nonemptiness is deliberately
separate from the extension gate: the extension gate says only that
nonemptiness of the weak groupoid persists to the strong groupoid.

The component and gauge gates are also independent.  They are respectively
injectivity on exact connected components and injectivity on every vertex
automorphism group.  The eight gate masks retain their separate consequences;
they are not collapsed into one persistence Boolean.

This file does not choose a weak-to-strong functor, a coherent section of the
iso-comma projection, a marked component representative, an orbit--stabilizer
presentation, a declaration-order frontier, or a coarse quotient.  It makes
no finiteness assertion.  Pointwise nonempty lift fibers still do not supply
the functorial arrow data required by a reverse refinement functor.
-/

noncomputable section

open CategoryTheory

universe vS vW vC uS uW uC

namespace VerificationKernel.Mechanics.Groupoid

variable {Strong : Type uS} [CategoryTheory.Groupoid.{vS} Strong]
variable {Weak : Type uW} [CategoryTheory.Groupoid.{vW} Weak]

/-! ## Raw variance and literal marked lift fibers -/

/-- The raw declaration-refinement datum is exactly the strong-to-weak
forgetful functor.  No reverse refinement or gate is bundled into it. -/
abbrev GroupoidRefinementPersistence
    (Strong : Type uS) [CategoryTheory.Groupoid.{vS} Strong]
    (Weak : Type uW) [CategoryTheory.Groupoid.{vW} Weak] :=
  Strong ⥤ Weak

/-- The marked strong lifts of `x` are the literal Unit 4 iso-comma
extension groupoid. -/
abbrev refinementLiftFiber
    (U : GroupoidRefinementPersistence Strong Weak)
    (x : Weak) :=
  extensionHomotopyFiber U x

/-- Existence of a strong lift at one specified weak object.  This is
strictly stronger than the global extension gate in general. -/
def LiftExistsAt
    (U : GroupoidRefinementPersistence Strong Weak)
    (x : Weak) : Prop :=
  Nonempty (refinementLiftFiber U x)

/-- The marked-lift predicate is exactly Unit 4 essential-image existence. -/
theorem liftExistsAt_iff_extensionExists
    (U : GroupoidRefinementPersistence Strong Weak)
    (x : Weak) :
    LiftExistsAt U x ↔ ExtensionExists U x := by
  simpa only [LiftExistsAt, refinementLiftFiber] using
    (extensionExists_iff_nonempty U x).symm

/-! ## The three independent gates -/

/-- E: a nonempty weak extension groupoid remains nonempty after imposing the
stronger declaration.  This is not pointwise essential surjectivity of `U`. -/
def ExtensionGate
    (_U : GroupoidRefinementPersistence Strong Weak) : Prop :=
  Nonempty Weak → Nonempty Strong

/-- C: distinct strong connected components do not merge after forgetting to
the weaker declaration. -/
def ComponentGate
    (U : GroupoidRefinementPersistence Strong Weak) : Prop :=
  Function.Injective U.mapConnectedComponents

/-- G: no automorphism at a retained strong object is killed after forgetting
to the weaker declaration. -/
def GaugeGate
    (U : GroupoidRefinementPersistence Strong Weak) : Prop :=
  ∀ y : Strong, Function.Injective (U.mapAut y)

/-! ## Structural status predicates -/

variable (C : Type uC) [CategoryTheory.Groupoid.{vC} C]

/-- The component set is empty or a singleton. -/
def AtMostOneComponent : Prop :=
  Subsingleton (ConnectedComponents C)

/-- The groupoid is nonempty and every vertex isotropy group is trivial. -/
def GaugeRigid : Prop :=
  Nonempty C ∧ TrivialIsotropy C

/-- The exact at-most-forced status: impossible or coherently forced. -/
def AtMostForced : Prop :=
  ¬ Nonempty C ∨ CoherentlyContractible C

variable {C}

/-- One component is exactly nonemptiness plus at most one component. -/
theorem hasOneComponent_iff_nonempty_atMostOneComponent :
    HasOneComponent C ↔
      Nonempty C ∧ AtMostOneComponent C := by
  constructor
  · rintro ⟨hne, hhom⟩
    refine ⟨hne, ?_⟩
    constructor
    intro a b
    rcases Quotient.exists_rep a with ⟨X, rfl⟩
    rcases Quotient.exists_rep b with ⟨Y, rfl⟩
    exact connectedComponents_mk_eq_iff_nonempty_hom.mpr (hhom X Y)
  · rintro ⟨hne, hcomponents⟩
    refine ⟨hne, fun X Y => ?_⟩
    exact connectedComponents_mk_eq_iff_nonempty_hom.mp
      (hcomponents.elim (ConnectedComponents.mk X) (ConnectedComponents.mk Y))

/-- At-most-forcedness is exactly the conjunction of the two structural
at-most conditions.  This is why E is absent from the C+G persistence row. -/
theorem atMostForced_iff_atMostOneComponent_and_trivialIsotropy :
    AtMostForced C ↔
      AtMostOneComponent C ∧ TrivialIsotropy C := by
  constructor
  · intro h
    rcases h with hEmpty | hContractible
    · refine ⟨?_, ?_⟩
      · constructor
        intro a b
        rcases Quotient.exists_rep a with ⟨X, rfl⟩
        exact (hEmpty ⟨X⟩).elim
      · intro X g
        exact (hEmpty ⟨X⟩).elim
    · have h :=
        (coherentlyContractible_iff_oneComponent_and_trivialIsotropy
          (C := C)).mp hContractible
      exact
        ⟨(hasOneComponent_iff_nonempty_atMostOneComponent.mp h.1).2,
          h.2⟩
  · rintro ⟨hcomponents, hgauge⟩
    by_cases hne : Nonempty C
    · exact Or.inr <|
        (coherentlyContractible_iff_oneComponent_and_trivialIsotropy
          (C := C)).mpr
          ⟨hasOneComponent_iff_nonempty_atMostOneComponent.mpr
              ⟨hne, hcomponents⟩,
            hgauge⟩
    · exact Or.inl hne

/-! ## The eight gate-mask implications -/

/-- 000: emptiness is automatically persistent along a strong-to-weak
functor. -/
theorem empty_persists
    (U : GroupoidRefinementPersistence Strong Weak) :
    (¬ Nonempty Weak) → ¬ Nonempty Strong := by
  intro hWeak hStrong
  exact hWeak ⟨U.obj hStrong.some⟩

/-- 100: E is exactly nonemptiness persistence. -/
theorem nonempty_persists
    (U : GroupoidRefinementPersistence Strong Weak)
    (hE : ExtensionGate U) :
    Nonempty Weak → Nonempty Strong :=
  hE

/-- 010: C preserves the at-most-one-component condition. -/
theorem atMostOneComponent_persists
    (U : GroupoidRefinementPersistence Strong Weak)
    (hC : ComponentGate U) :
    AtMostOneComponent Weak → AtMostOneComponent Strong := by
  intro hWeak
  constructor
  intro a b
  apply hC
  exact hWeak.elim _ _

/-- 001: G preserves trivial isotropy, without asserting nonemptiness. -/
theorem trivialIsotropy_persists
    (U : GroupoidRefinementPersistence Strong Weak)
    (hG : GaugeGate U) :
    TrivialIsotropy Weak → TrivialIsotropy Strong := by
  intro hWeak y g
  have himage :
      (U.mapAut y) (asIso g) =
        (U.mapAut y) (Iso.refl y) := by
    apply Aut.ext
    change U.map g = U.map (𝟙 y)
    rw [U.map_id]
    exact hWeak (U.obj y) (U.map g)
  have hsource := hG y himage
  simpa using congrArg Iso.hom hsource

/-- 110: E+C preserves nonempty one-component status. -/
theorem hasOneComponent_persists
    (U : GroupoidRefinementPersistence Strong Weak)
    (hE : ExtensionGate U)
    (hC : ComponentGate U) :
    HasOneComponent Weak → HasOneComponent Strong := by
  rw [hasOneComponent_iff_nonempty_atMostOneComponent,
    hasOneComponent_iff_nonempty_atMostOneComponent]
  rintro ⟨hne, hcomponents⟩
  exact
    ⟨hE hne, atMostOneComponent_persists U hC hcomponents⟩

/-- 101: E+G preserves nonempty gauge-rigid status. -/
theorem gaugeRigid_persists
    (U : GroupoidRefinementPersistence Strong Weak)
    (hE : ExtensionGate U)
    (hG : GaugeGate U) :
    GaugeRigid Weak → GaugeRigid Strong := by
  rintro ⟨hne, hgauge⟩
  exact ⟨hE hne, trivialIsotropy_persists U hG hgauge⟩

/-- 011: C+G preserves at-most-forcedness; E is intentionally absent. -/
theorem atMostForced_persists
    (U : GroupoidRefinementPersistence Strong Weak)
    (hC : ComponentGate U)
    (hG : GaugeGate U) :
    AtMostForced Weak → AtMostForced Strong := by
  rw [atMostForced_iff_atMostOneComponent_and_trivialIsotropy,
    atMostForced_iff_atMostOneComponent_and_trivialIsotropy]
  rintro ⟨hcomponents, hgauge⟩
  exact
    ⟨atMostOneComponent_persists U hC hcomponents,
      trivialIsotropy_persists U hG hgauge⟩

/-- 111: E+C+G preserves coherent forcedness. -/
theorem coherentlyContractible_persists
    (U : GroupoidRefinementPersistence Strong Weak)
    (hE : ExtensionGate U)
    (hC : ComponentGate U)
    (hG : GaugeGate U) :
    CoherentlyContractible Weak →
      CoherentlyContractible Strong := by
  rw [coherentlyContractible_iff_oneComponent_and_trivialIsotropy,
    coherentlyContractible_iff_oneComponent_and_trivialIsotropy]
  rintro ⟨hcomponent, hgauge⟩
  exact
    ⟨hasOneComponent_persists U hE hC hcomponent,
      trivialIsotropy_persists U hG hgauge⟩

/-! ## Exact endpoint recognition -/

/-- Over an at-most-one-component weak groupoid, C is exactly the assertion
that the strong groupoid also has at most one component. -/
theorem componentGate_iff_atMostOneComponent
    (U : GroupoidRefinementPersistence Strong Weak)
    (hWeak : AtMostOneComponent Weak) :
    ComponentGate U ↔ AtMostOneComponent Strong := by
  constructor
  · intro hC
    exact atMostOneComponent_persists U hC hWeak
  · intro hStrong a b _
    exact hStrong.elim a b

/-- Over a gauge-free weak groupoid, G is exactly gauge-freedom of the strong
groupoid. -/
theorem gaugeGate_iff_trivialIsotropy
    (U : GroupoidRefinementPersistence Strong Weak)
    (hWeak : TrivialIsotropy Weak) :
    GaugeGate U ↔ TrivialIsotropy Strong := by
  constructor
  · intro hG
    exact trivialIsotropy_persists U hG hWeak
  · intro hStrong y g h _
    apply Aut.ext
    exact (hStrong y g.hom).trans (hStrong y h.hom).symm

/-- At a coherently forced weak endpoint, C+G is equivalent to the strong
endpoint being empty or coherently forced. -/
theorem componentGaugeGates_iff_atMostForced
    (U : GroupoidRefinementPersistence Strong Weak)
    (hWeak : CoherentlyContractible Weak) :
    ComponentGate U ∧ GaugeGate U ↔ AtMostForced Strong := by
  have hWeakStatus :=
    (coherentlyContractible_iff_oneComponent_and_trivialIsotropy
      (C := Weak)).mp hWeak
  have hWeakComponents :=
    (hasOneComponent_iff_nonempty_atMostOneComponent.mp hWeakStatus.1).2
  constructor
  · rintro ⟨hC, hG⟩
    exact atMostForced_persists U hC hG (Or.inr hWeak)
  · intro hStrong
    have hStrongStatus :=
      atMostForced_iff_atMostOneComponent_and_trivialIsotropy.mp hStrong
    exact
      ⟨(componentGate_iff_atMostOneComponent U hWeakComponents).mpr
          hStrongStatus.1,
        (gaugeGate_iff_trivialIsotropy U hWeakStatus.2).mpr
          hStrongStatus.2⟩

/-- At a coherently forced weak endpoint, E+C+G is equivalent to coherent
forcedness of the strong endpoint. -/
theorem allGates_iff_coherentlyContractible
    (U : GroupoidRefinementPersistence Strong Weak)
    (hWeak : CoherentlyContractible Weak) :
    ExtensionGate U ∧ ComponentGate U ∧ GaugeGate U ↔
      CoherentlyContractible Strong := by
  constructor
  · rintro ⟨hE, hC, hG⟩
    exact coherentlyContractible_persists U hE hC hG hWeak
  · intro hStrong
    have hStrongStatus :=
      (coherentlyContractible_iff_oneComponent_and_trivialIsotropy
        (C := Strong)).mp hStrong
    have hCG :=
      (componentGaugeGates_iff_atMostForced U hWeak).mpr (Or.inr hStrong)
    exact
      ⟨fun _ => hStrongStatus.1.1, hCG.1, hCG.2⟩

/-! ## Global E versus all marked lift fibers -/

/-- If the weak groupoid has at most one component, the global extension gate
is equivalent to nonemptiness of every literal marked lift fiber.

This does not choose those lifts coherently and therefore does not construct a
weak-to-strong functor. -/
theorem extensionGate_iff_all_liftFibers_nonempty
    (U : GroupoidRefinementPersistence Strong Weak)
    (hWeak : AtMostOneComponent Weak) :
    ExtensionGate U ↔ ∀ x : Weak, LiftExistsAt U x := by
  constructor
  · intro hE x
    rcases hE ⟨x⟩ with ⟨y⟩
    have hcomponent :
        ConnectedComponents.mk (U.obj y) =
          ConnectedComponents.mk x :=
      hWeak.elim _ _
    rcases connectedComponents_mk_eq_iff_nonempty_hom.mp hcomponent with
      ⟨f⟩
    exact ⟨extensionObject U x y (asIso f)⟩
  · intro hLift hWeakNonempty
    rcases hWeakNonempty with ⟨x⟩
    rcases hLift x with ⟨e⟩
    exact ⟨e.left⟩

/-! ## Full and faithful sufficient conditions -/

/-- Fullness prevents two strong components from merging after forgetting. -/
theorem componentGate_of_full
    (U : GroupoidRefinementPersistence Strong Weak)
    [U.Full] :
    ComponentGate U := by
  intro a b hab
  rcases Quotient.exists_rep a with ⟨X, rfl⟩
  rcases Quotient.exists_rep b with ⟨Y, rfl⟩
  change
    ConnectedComponents.mk (U.obj X) =
      ConnectedComponents.mk (U.obj Y) at hab
  rcases connectedComponents_mk_eq_iff_nonempty_hom.mp hab with ⟨f⟩
  rcases U.map_surjective f with ⟨g, _⟩
  exact connectedComponents_mk_eq_iff_nonempty_hom.mpr ⟨g⟩

/-- Faithfulness prevents a retained strong automorphism from being killed. -/
theorem gaugeGate_of_faithful
    (U : GroupoidRefinementPersistence Strong Weak)
    [U.Faithful] :
    GaugeGate U := by
  intro y g h hmap
  apply Aut.ext
  apply U.map_injective
  have hmapHom := congrArg Iso.hom hmap
  change U.map g.hom = U.map h.hom at hmapHom
  exact hmapHom

end VerificationKernel.Mechanics.Groupoid
