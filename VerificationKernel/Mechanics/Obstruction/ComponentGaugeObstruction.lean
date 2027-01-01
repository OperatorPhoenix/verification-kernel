import VerificationKernel.Mechanics.Descent.CechDescentGroupoid
import VerificationKernel.Mechanics.Groupoid.FiniteGroupoidStatus

/-!
# Component compatibility and the gauge obstruction

This file isolates the categorical nucleus of F4 Unit 9.  A declared
contravariant groupoid transport first acts strictly on connected components.
A `CompatibleComponent` is a section of that strict `π₀` transport and makes
no choice of representatives.  A `ComponentPresentation` chooses
representatives and comparison isomorphisms only after the component has been
selected.

For composable arrows, the factor set is the literal discrepancy

```
(direct comparison)⁻¹
  ≪≫ compositor
  ≪≫ transported second comparison
  ≪≫ first comparison.
```

Its triviality is exactly the cartesian-section composition equation.
Identity normalization is kept separate: a neutral factor set alone does not
identify the chosen comparison on an identity arrow with the authored
pseudofunctor unitor.

The resulting obstruction is component-indexed.  One obstructed compatible
component does not rule out a coherent selector on another component; a
global selector fails exactly when every compatible component is obstructed.

This module assumes an already declared groupoid-valued pseudofunctor.  It
does not construct that transport, assign cohomology to a set-valued
component system, choose a fixed abelian band, prove a group-cohomology
classification, strictify weak transport, or identify cartesian sections
with the later homotopy-fixed-point doctrine.  No finiteness, arbitrary-site
descent, gerbe, `H³`, higher-descent, maximal-time, or `lim¹` claim is made.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Obstruction

universe u v uF vF

open VerificationKernel.Mechanics.Descent
open VerificationKernel.Mechanics.Groupoid

variable {B : Type u} [Category.{v} B]
variable (E : NormalizedGroupoidTransport.{u, v, uF, vF} B)

/-! ## The strict transport law on connected components -/

/-- Contravariant transport on exact connected components. -/
def componentMap
    {source target : B} (f : source ⟶ target) :
    ConnectedComponents (E.Fiber target) →
      ConnectedComponents (E.Fiber source) :=
  (E.transport f).mapConnectedComponents

@[simp]
theorem componentMap_mk
    {source target : B} (f : source ⟶ target)
    (x : E.Fiber target) :
    componentMap E f (ConnectedComponents.mk x) =
      ConnectedComponents.mk ((E.transport f).obj x) :=
  rfl

/-- The pseudofunctor unitor becomes a strict identity after passage to
connected components. -/
theorem componentMap_id
    (b : B) :
    componentMap E (𝟙 b) = id := by
  funext component
  induction component using Quotient.inductionOn' with
  | _ x =>
      apply connectedComponents_mk_eq_iff_nonempty_hom.mpr
      exact ⟨(E.unitor b).hom.app x⟩

/-- The pseudofunctor compositor becomes strict contravariant composition
after passage to connected components. -/
theorem componentMap_comp
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    componentMap E (f ≫ g) =
      componentMap E f ∘ componentMap E g := by
  funext component
  induction component using Quotient.inductionOn' with
  | _ x =>
      apply connectedComponents_mk_eq_iff_nonempty_hom.mpr
      exact ⟨(E.compositor f g).hom.app x⟩

/-! ## Component sections and representative-level presentations -/

/-- A section of the exact `π₀` transport.

This is deliberately representative-free.  It records only one component in
each fiber and strict compatibility with every declared base arrow.
-/
structure CompatibleComponent where
  component : ∀ b : B, ConnectedComponents (E.Fiber b)
  compatibility :
    ∀ {source target : B} (f : source ⟶ target),
      componentMap E f (component target) = component source

/-- A representative-level presentation of one compatible component.

The representative equation pins every chosen object to the already selected
component.  Comparison isomorphisms are presentation data, not part of the
component itself.
-/
structure ComponentPresentation
    (component : CompatibleComponent E) where
  representative : ∀ b : B, E.Fiber b
  represents :
    ∀ b : B,
      ConnectedComponents.mk (representative b) =
        component.component b
  comparison :
    ∀ {source target : B} (f : source ⟶ target),
      (E.transport f).obj (representative target) ≅
        representative source

namespace ComponentPresentation

variable {E}
variable {component : CompatibleComponent E}

/-- The comparison chosen directly for a composite base arrow. -/
def directComparison
    (presentation : ComponentPresentation E component)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (E.transport (f ≫ g)).obj (presentation.representative c) ≅
      presentation.representative a :=
  presentation.comparison (f ≫ g)

/-- The comparison obtained by the authored compositor and the two chosen
one-arrow comparisons. -/
def iteratedComparison
    (presentation : ComponentPresentation E component)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (E.transport (f ≫ g)).obj (presentation.representative c) ≅
      presentation.representative a :=
  (E.compositor f g).app (presentation.representative c) ≪≫
    (E.transport f).mapIso (presentation.comparison g) ≪≫
      presentation.comparison f

/-- The literal factor set of a representative-level component
presentation.

The orientation is

`(comparison (f ≫ g)).symm ≪≫ compositor ≪≫ mapIso (comparison g)
  ≪≫ comparison f`,

so it is an automorphism of the representative over the source.
-/
def factorSet
    (presentation : ComponentPresentation E component)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    Aut (presentation.representative a) :=
  (presentation.directComparison f g).symm ≪≫
    presentation.iteratedComparison f g

/-- The factor set is the identity exactly when the direct and iterated
comparison morphisms agree. -/
theorem factorSet_eq_one_iff
    (presentation : ComponentPresentation E component)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (presentation.factorSet f g).hom =
        𝟙 (presentation.representative a) ↔
      (presentation.directComparison f g).hom =
        (presentation.iteratedComparison f g).hom := by
  constructor
  · intro h
    apply (cancel_epi (presentation.directComparison f g).inv).1
    simpa [factorSet, directComparison, iteratedComparison,
      Category.assoc] using h.symm
  · intro h
    change
      (presentation.directComparison f g).inv ≫
          (presentation.iteratedComparison f g).hom =
        𝟙 (presentation.representative a)
    rw [← h]
    simp

/-- Identity-arrow comparisons agree with the authored pseudofunctor
unitor.  This condition is independent of factor-set neutrality. -/
def IdentityNormalized
    (presentation : ComponentPresentation E component) :
    Prop :=
  ∀ b : B,
    (presentation.comparison (𝟙 b)).hom =
      (E.unitor b).hom.app (presentation.representative b)

/-- Every factor-set entry is trivial. -/
def IsNeutral
    (presentation : ComponentPresentation E component) :
    Prop :=
  ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
    (presentation.factorSet f g).hom =
      𝟙 (presentation.representative a)

end ComponentPresentation

/-! ## Presentation existence and coherent selectors -/

/-- Every compatible component admits representative-level presentation
data.  This uses classical representative choice and direct-Hom
reachability in each groupoid fiber; it does not assert neutrality. -/
noncomputable def CompatibleComponent.somePresentation
    (component : CompatibleComponent E) :
    ComponentPresentation E component := by
  choose representative represents using
    fun b => Quotient.exists_rep (component.component b)
  refine
    { representative := representative
      represents := fun b => ?_
      comparison := fun {source target} f => ?_ }
  · exact represents b
  · have hcomponent :
        ConnectedComponents.mk
            ((E.transport f).obj (representative target)) =
          ConnectedComponents.mk (representative source) := by
      calc
        ConnectedComponents.mk
            ((E.transport f).obj (representative target)) =
            componentMap E f (component.component target) := by
              rw [← represents target]
              rfl
        _ = component.component source :=
          component.compatibility f
        _ = ConnectedComponents.mk (representative source) :=
          (represents source).symm
    exact asIso
      (connectedComponents_mk_eq_iff_nonempty_hom.mp hcomponent).some

/-- A cartesian section determines its representative-free compatible
component. -/
def compatibleComponentOfSection
    (selector : CartesianSectionGroupoid E) :
    CompatibleComponent E where
  component := fun b => ConnectedComponents.mk (selector.obj b)
  compatibility := by
    intro source target f
    apply connectedComponents_mk_eq_iff_nonempty_hom.mpr
    exact ⟨(selector.comparison f).hom⟩

/-- The component presentation carried by a cartesian section. -/
def componentPresentationOfSection
    (selector : CartesianSectionGroupoid E) :
    ComponentPresentation E (compatibleComponentOfSection E selector) where
  representative := selector.obj
  represents := fun _ => rfl
  comparison := selector.comparison

theorem componentPresentationOfSection_identityNormalized
    (selector : CartesianSectionGroupoid E) :
    (componentPresentationOfSection E selector).IdentityNormalized :=
  selector.identity

theorem componentPresentationOfSection_isNeutral
    (selector : CartesianSectionGroupoid E) :
    (componentPresentationOfSection E selector).IsNeutral := by
  intro a b c f g
  apply
    ((componentPresentationOfSection E selector).factorSet_eq_one_iff
      f g).2
  exact selector.composition f g

/-- Identity-normalized neutral presentation data assemble into a literal
cartesian section. -/
def cartesianSectionOfNeutralPresentation
    {component : CompatibleComponent E}
    (presentation : ComponentPresentation E component)
    (identityNormalized : presentation.IdentityNormalized)
    (neutral : presentation.IsNeutral) :
    CartesianSectionGroupoid E where
  obj := presentation.representative
  comparison := presentation.comparison
  identity := identityNormalized
  composition := by
    intro a b c f g
    exact (presentation.factorSet_eq_one_iff f g).1 (neutral f g)

/-- The component-indexed obstruction ledger: this component has no
identity-normalized neutral presentation. -/
def ComponentGaugeObstruction
    (component : CompatibleComponent E) :
    Prop :=
  ¬ ∃ presentation : ComponentPresentation E component,
      presentation.IdentityNormalized ∧ presentation.IsNeutral

/-- A global coherent selector exists exactly when some compatible component
admits an identity-normalized neutral presentation. -/
theorem coherentSelector_iff_exists_neutral :
    Nonempty (CartesianSectionGroupoid E) ↔
      ∃ component : CompatibleComponent E,
        ∃ presentation : ComponentPresentation E component,
          presentation.IdentityNormalized ∧ presentation.IsNeutral := by
  constructor
  · rintro ⟨selector⟩
    refine
      ⟨compatibleComponentOfSection E selector,
        componentPresentationOfSection E selector, ?_, ?_⟩
    · exact componentPresentationOfSection_identityNormalized E selector
    · exact componentPresentationOfSection_isNeutral E selector
  · rintro ⟨component, presentation, identityNormalized, neutral⟩
    exact
      ⟨cartesianSectionOfNeutralPresentation E presentation
        identityNormalized neutral⟩

/-- Global selector failure means exactly that every compatible component
entry in the obstruction ledger is obstructed. -/
theorem no_coherentSelector_iff_all_components_obstructed :
    ¬ Nonempty (CartesianSectionGroupoid E) ↔
      ∀ component : CompatibleComponent E,
        ComponentGaugeObstruction E component := by
  rw [coherentSelector_iff_exists_neutral E]
  simp only [ComponentGaugeObstruction, not_exists]

end VerificationKernel.Mechanics.Obstruction
