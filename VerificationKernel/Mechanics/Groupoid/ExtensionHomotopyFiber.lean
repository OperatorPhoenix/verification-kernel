import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.ConnectedComponents
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Extension homotopy fibers

F4 Unit 4, foundational groupoid layer.  For an already formed functor of
groupoids `r : Global ⥤ Local` and a marked local object `α`, the extension
homotopy fiber is the literal iso-comma category
`CostructuredArrow r α`.  Its objects retain both a global object and a
boundary trivialization; its arrows retain the exact compatibility triangle.

The file separates five logically different assertions:

* existence of an extension;
* connected components of inequivalent extensions;
* residual automorphism gauge at one marked extension;
* uniqueness only up to isomorphism; and
* coherent forcedness, defined independently as equivalence to the terminal
  groupoid and proved equivalent to a structural contractibility condition.

No pseudo-Kan construction, coarse moduli quotient, canonical selector, or
finiteness assertion is made here.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

universe vG vL uG uL uC vC

namespace VerificationKernel.Mechanics.Groupoid

variable {Global : Type uG} [CategoryTheory.Groupoid.{vG} Global]
variable {Local : Type uL} [CategoryTheory.Groupoid.{vL} Local]

/-! ## The literal iso-comma homotopy fiber -/

/-- The extension homotopy fiber of `r` over the marked local object `α`.

An object is a global object `λ` together with a morphism
`r.obj λ ⟶ α`.  Since `Local` is a groupoid, that morphism is precisely the
required boundary isomorphism. -/
abbrev extensionHomotopyFiber (r : Global ⥤ Local) (α : Local) :=
  CostructuredArrow r α

/-- The extension homotopy fiber is itself a groupoid: its projection reflects
isomorphisms and every projected arrow lies in the global groupoid. -/
instance extensionHomotopyFiberIsGroupoid (r : Global ⥤ Local) (α : Local) :
    IsGroupoid (extensionHomotopyFiber r α) :=
  isGroupoid_of_reflects_iso (CostructuredArrow.proj r α)

/-- Construct a marked extension from a global object and a boundary
isomorphism. -/
def extensionObject (r : Global ⥤ Local) (α : Local)
    (globalObj : Global) (θ : r.obj globalObj ≅ α) :
    extensionHomotopyFiber r α :=
  CostructuredArrow.mk θ.hom

@[simp]
theorem extensionObject_left (r : Global ⥤ Local) (α : Local)
    (globalObj : Global) (θ : r.obj globalObj ≅ α) :
    (extensionObject r α globalObj θ).left = globalObj :=
  rfl

@[simp]
theorem extensionObject_hom (r : Global ⥤ Local) (α : Local)
    (globalObj : Global) (θ : r.obj globalObj ≅ α) :
    (extensionObject r α globalObj θ).hom = θ.hom :=
  rfl

/-- The boundary marking carried by a fiber object, exposed as an isomorphism. -/
def extensionBoundaryIso {r : Global ⥤ Local} {α : Local}
    (e : extensionHomotopyFiber r α) :
    r.obj e.left ≅ α :=
  (CategoryTheory.Groupoid.isoEquivHom _ _).symm e.hom

@[simp]
theorem extensionBoundaryIso_hom {r : Global ⥤ Local} {α : Local}
    (e : extensionHomotopyFiber r α) :
    (extensionBoundaryIso e).hom = e.hom :=
  rfl

/-- Construct an arrow of marked extensions from a compatible global arrow. -/
def extensionArrow {r : Global ⥤ Local} {α : Local}
    {e e' : extensionHomotopyFiber r α}
    (u : e.left ⟶ e'.left)
    (compatibility : r.map u ≫ e'.hom = e.hom) :
    e ⟶ e' :=
  CostructuredArrow.homMk u compatibility

@[simp]
theorem extensionArrow_left {r : Global ⥤ Local} {α : Local}
    {e e' : extensionHomotopyFiber r α}
    (u : e.left ⟶ e'.left)
    (compatibility : r.map u ≫ e'.hom = e.hom) :
    (extensionArrow u compatibility).left = u :=
  rfl

/-- Every fiber arrow is exactly a global arrow compatible with the two
boundary markings. -/
theorem extensionHomotopyFiber_arrow_compatibility
    {r : Global ⥤ Local} {α : Local}
    {e e' : extensionHomotopyFiber r α}
    (u : e ⟶ e') :
    r.map u.left ≫ e'.hom = e.hom :=
  CostructuredArrow.w u

/-- Compatibility is also the only extra datum needed to construct a fiber
arrow. -/
theorem extensionArrow_compatibility
    {r : Global ⥤ Local} {α : Local}
    {e e' : extensionHomotopyFiber r α}
    (u : e.left ⟶ e'.left)
    (h : r.map u ≫ e'.hom = e.hom) :
    r.map (extensionArrow u h).left ≫ e'.hom = e.hom :=
  h

/-! ## Existence and connected components -/

/-- Object-level existence: a global object whose image is isomorphic to the
marked local object.  The theorem below identifies this invariantly with
nonemptiness of the iso-comma fiber. -/
def ExtensionExists (r : Global ⥤ Local) (α : Local) : Prop :=
  ∃ globalObj : Global, Nonempty (r.obj globalObj ≅ α)

/-- A global extension exists exactly when the homotopy fiber is nonempty. -/
theorem extensionExists_iff_nonempty (r : Global ⥤ Local) (α : Local) :
    ExtensionExists r α ↔ Nonempty (extensionHomotopyFiber r α) := by
  constructor
  · rintro ⟨globalObj, ⟨θ⟩⟩
    exact ⟨extensionObject r α globalObj θ⟩
  · rintro ⟨e⟩
    exact ⟨e.left, ⟨extensionBoundaryIso e⟩⟩

/-- The type of inequivalent extension components. -/
abbrev extensionComponents (r : Global ⥤ Local) (α : Local) :=
  ConnectedComponents (extensionHomotopyFiber r α)

/-- A direct fiber arrow places its endpoints in the same extension
component. -/
theorem same_extensionComponent_of_hom
    {r : Global ⥤ Local} {α : Local}
    {e e' : extensionHomotopyFiber r α}
    (u : e ⟶ e') :
    ConnectedComponents.mk e = ConnectedComponents.mk e' :=
  Quotient.sound (Zigzag.of_hom u)

/-- In a groupoid, a zigzag can be composed after reversing every backward
edge, so it yields a direct arrow. -/
private theorem nonempty_hom_of_groupoid_zigzag
    {C : Type uC} [Category.{vC} C] [IsGroupoid C]
    {x y : C} (h : Zigzag x y) :
    Nonempty (x ⟶ y) := by
  induction h with
  | refl =>
      exact ⟨𝟙 _⟩
  | tail hxy hyz ih =>
      rcases ih with ⟨f⟩
      cases hyz with
      | inl forward =>
          rcases forward with ⟨g⟩
          exact ⟨f ≫ g⟩
      | inr backward =>
          rcases backward with ⟨g⟩
          exact ⟨f ≫ inv g⟩

/-- For extension groupoids, equality of connected-component classes is
equivalent to the existence of one direct compatible arrow. -/
theorem same_extensionComponent_iff_nonempty_hom
    {r : Global ⥤ Local} {α : Local}
    (e e' : extensionHomotopyFiber r α) :
    ConnectedComponents.mk e = ConnectedComponents.mk e' ↔
      Nonempty (e ⟶ e') := by
  constructor
  · intro h
    exact nonempty_hom_of_groupoid_zigzag (Quotient.exact' h)
  · rintro ⟨u⟩
    exact same_extensionComponent_of_hom u

/-! ## Residual gauge as an exact kernel -/

/-- Residual gauge at a marked extension is its automorphism group inside the
homotopy fiber, not merely the automorphism group of its underlying global
object. -/
abbrev residualGauge {r : Global ⥤ Local} {α : Local}
    (e : extensionHomotopyFiber r α) :=
  Aut e

/-- Forgetting the boundary compatibility maps residual gauge into the
underlying global vertex automorphism group. -/
def residualGaugeToGlobal {r : Global ⥤ Local} {α : Local}
    (e : extensionHomotopyFiber r α) :
    residualGauge e →* Aut e.left :=
  (CostructuredArrow.proj r α).mapAut e

@[simp]
theorem residualGaugeToGlobal_hom
    {r : Global ⥤ Local} {α : Local}
    (e : extensionHomotopyFiber r α)
    (γ : residualGauge e) :
    ((residualGaugeToGlobal e) γ).hom = γ.hom.left :=
  rfl

/-- A residual-gauge element is exactly boundary compatible before passing to
the kernel description. -/
theorem residualGauge_compatibility
    {r : Global ⥤ Local} {α : Local}
    (e : extensionHomotopyFiber r α)
    (γ : residualGauge e) :
    r.map γ.hom.left ≫ e.hom = e.hom :=
  extensionHomotopyFiber_arrow_compatibility γ.hom

/-- Restrict a global automorphism to the boundary and conjugate through the
chosen marking.  Its kernel consists exactly of automorphisms invisible at
the marked boundary. -/
def boundaryGaugeMap {r : Global ⥤ Local} {α : Local}
    (e : extensionHomotopyFiber r α) :
    Aut e.left →* Aut α :=
  (Aut.autMulEquivOfIso (extensionBoundaryIso e)).toMonoidHom.comp
    (r.mapAut e.left)

theorem mem_boundaryGaugeMap_ker_iff
    {r : Global ⥤ Local} {α : Local}
    (e : extensionHomotopyFiber r α)
    (g : Aut e.left) :
    g ∈ (boundaryGaugeMap e).ker ↔
      r.map g.hom ≫ e.hom = e.hom := by
  constructor
  · intro hg
    change boundaryGaugeMap e g = 1 at hg
    have hg' := congrArg Iso.hom hg
    let θ := extensionBoundaryIso e
    change
      θ.inv ≫ r.map g.hom ≫ θ.hom =
        𝟙 α at hg'
    have hleft :=
      congrArg
        (fun k : α ⟶ α => θ.hom ≫ k)
        hg'
    have hcompat : r.map g.hom ≫ θ.hom = θ.hom := by
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
        using hleft
    simpa only [θ, extensionBoundaryIso_hom] using hcompat
  · intro hg
    change boundaryGaugeMap e g = 1
    apply Aut.ext
    let θ := extensionBoundaryIso e
    change
      θ.inv ≫ r.map g.hom ≫ θ.hom =
        𝟙 α
    have hcompat : r.map g.hom ≫ θ.hom = θ.hom := by
      simpa only [θ, extensionBoundaryIso_hom] using hg
    calc
      θ.inv ≫ r.map g.hom ≫ θ.hom =
          θ.inv ≫ θ.hom := congrArg (fun k => θ.inv ≫ k) hcompat
      _ = 𝟙 α := θ.inv_hom_id

/-- The exact residual-gauge theorem: fiber automorphisms are canonically the
kernel of the boundary action on the underlying global vertex group. -/
def residualGaugeEquivKernel
    {r : Global ⥤ Local} {α : Local}
    (e : extensionHomotopyFiber r α) :
    residualGauge e ≃* (boundaryGaugeMap e).ker where
  toFun γ :=
    ⟨residualGaugeToGlobal e γ,
      (mem_boundaryGaugeMap_ker_iff e _).2
        (residualGauge_compatibility e γ)⟩
  invFun g :=
    CostructuredArrow.isoMk g.1
      ((mem_boundaryGaugeMap_ker_iff e g.1).1 g.2)
  left_inv γ := by
    apply Aut.ext
    apply CostructuredArrow.hom_ext
    rfl
  right_inv g := by
    apply Subtype.ext
    apply Aut.ext
    rfl
  map_mul' γ δ := by
    apply Subtype.ext
    exact (residualGaugeToGlobal e).map_mul γ δ

/-! ## Uniqueness up to isomorphism versus coherent forcedness -/

/-- Uniqueness only up to isomorphism: the extension groupoid is nonempty and
all of its objects are isomorphic.  This deliberately says nothing about
automorphisms of one extension. -/
def UniqueUpToIso (r : Global ⥤ Local) (α : Local) : Prop :=
  Nonempty (extensionHomotopyFiber r α) ∧
    ∀ e e' : extensionHomotopyFiber r α, Nonempty (e ≅ e')

/-- Uniqueness up to isomorphism is exactly nonemptiness plus a single
connected component.  It is therefore a `π₀` statement and does not constrain
isotropy. -/
theorem uniqueUpToIso_iff_nonempty_oneComponent
    (r : Global ⥤ Local) (α : Local) :
    UniqueUpToIso r α ↔
      Nonempty (extensionHomotopyFiber r α) ∧
      Subsingleton (extensionComponents r α) := by
  constructor
  · rintro ⟨hne, hiso⟩
    refine ⟨hne, ⟨?_⟩⟩
    intro c d
    induction c using Quotient.inductionOn'
    induction d using Quotient.inductionOn'
    rcases hiso _ _ with ⟨i⟩
    exact same_extensionComponent_of_hom i.hom
  · rintro ⟨hne, hcomponents⟩
    refine ⟨hne, ?_⟩
    intro e e'
    have hcomponent :
        ConnectedComponents.mk e = ConnectedComponents.mk e' :=
      hcomponents.elim _ _
    rcases (same_extensionComponent_iff_nonempty_hom e e').1 hcomponent with ⟨u⟩
    exact ⟨asIso u⟩

/-- A structural, presentation-independent contractibility predicate for an
arbitrary category: it is nonempty and has exactly one morphism between every
ordered pair of objects. -/
def GroupoidContractible (C : Type uC) [Category.{vC} C] : Prop :=
  Nonempty C ∧ ∀ x y : C, Nonempty (Unique (x ⟶ y))

/-- Coherent forcedness is defined independently as equivalence of the
extension groupoid to the terminal discrete groupoid. -/
def CoherentlyForced (r : Global ⥤ Local) (α : Local) : Prop :=
  Nonempty
    (extensionHomotopyFiber r α ≌
      Discrete PUnit.{max uG vL + 1})

/-- The independent terminal-equivalence and structural definitions of
coherent forcedness agree. -/
theorem coherentlyForced_iff_contractible
    (r : Global ⥤ Local) (α : Local) :
    CoherentlyForced r α ↔
      GroupoidContractible (extensionHomotopyFiber r α) := by
  simpa only [CoherentlyForced, GroupoidContractible] using
    (equiv_punit_iff_unique (extensionHomotopyFiber r α))

/-- Fiber-specialized spelling of the contractibility criterion. -/
theorem extensionHomotopyFiber_contractible_iff
    (r : Global ⥤ Local) (α : Local) :
    GroupoidContractible (extensionHomotopyFiber r α) ↔
      Nonempty (extensionHomotopyFiber r α) ∧
        ∀ e e' : extensionHomotopyFiber r α,
          Nonempty (Unique (e ⟶ e')) :=
  Iff.rfl

/-- Coherent forcedness implies uniqueness up to isomorphism.  The converse
is intentionally absent: connectedness does not remove residual gauge. -/
theorem CoherentlyForced.uniqueUpToIso
    {r : Global ⥤ Local} {α : Local}
    (h : CoherentlyForced r α) :
    UniqueUpToIso r α := by
  rw [coherentlyForced_iff_contractible] at h
  refine ⟨h.1, ?_⟩
  intro e e'
  rcases h.2 e e' with ⟨inst⟩
  letI : Unique (e ⟶ e') := inst
  exact ⟨asIso (default : e ⟶ e')⟩

/-- Structural contractibility is exactly nonemptiness, one connected
component, and trivial residual gauge at every object. -/
theorem coherentlyForced_iff_nonempty_oneComponent_trivialGauge
    (r : Global ⥤ Local) (α : Local) :
    CoherentlyForced r α ↔
      Nonempty (extensionHomotopyFiber r α) ∧
      Subsingleton (extensionComponents r α) ∧
      ∀ e : extensionHomotopyFiber r α, Subsingleton (residualGauge e) := by
  rw [coherentlyForced_iff_contractible]
  constructor
  · rintro ⟨hne, hunique⟩
    refine ⟨hne, ?_, ?_⟩
    · constructor
      intro c d
      induction c using Quotient.inductionOn'
      induction d using Quotient.inductionOn'
      rcases hunique _ _ with ⟨inst⟩
      letI : Unique (_ ⟶ _) := inst
      exact same_extensionComponent_of_hom inst.default
    · intro e
      constructor
      intro γ δ
      apply Aut.ext
      rcases hunique e e with ⟨inst⟩
      letI : Unique (e ⟶ e) := inst
      exact Subsingleton.elim γ.hom δ.hom
  · rintro ⟨hne, hcomponents, hgauge⟩
    refine ⟨hne, ?_⟩
    intro e e'
    have hcomponent :
        ConnectedComponents.mk e = ConnectedComponents.mk e' :=
      hcomponents.elim _ _
    rcases (same_extensionComponent_iff_nonempty_hom e e').1 hcomponent with ⟨f⟩
    have homSubsingleton : Subsingleton (e ⟶ e') := by
      constructor
      intro g h
      have loopEq : g ≫ inv h = 𝟙 e := by
        have autSubsingleton := hgauge e
        let lhs : residualGauge e := asIso (g ≫ inv h)
        let rhs : residualGauge e := Iso.refl e
        exact congrArg Iso.hom (autSubsingleton.elim lhs rhs)
      calc
        g = (g ≫ inv h) ≫ h := by simp
        _ = h := by rw [loopEq, Category.id_comp]
    letI : Subsingleton (e ⟶ e') := homSubsingleton
    exact ⟨uniqueOfSubsingleton f⟩

end VerificationKernel.Mechanics.Groupoid
