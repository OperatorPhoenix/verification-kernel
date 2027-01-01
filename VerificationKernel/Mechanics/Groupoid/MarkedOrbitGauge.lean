import VerificationKernel.Mechanics.Groupoid.FiniteGroupoidStatus
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.CategoryTheory.Action

/-!
# Marked components as orbit groupoids

F4 Unit 6, the marked-orbit and residual-gauge core.

Let `M : E ⥤ Type` be marking data on a groupoid `E`, fix an object `e`,
and restrict the Grothendieck construction of `M` to the connected component
of `e`.  The resulting marked component is equivalent to the action groupoid
of `Aut e` on `M.obj e`.

The equivalence has three exact consequences.

* connected components of marked objects are marking orbits;
* automorphisms of a marked base object are its stabilizer;
* the marked component is coherently contractible exactly when the marking
  action is a nonempty free transitive action.

No finiteness hypothesis is used.  The forward functor is constructive.  Its
quasi-inverse is noncomputable because connectedness supplies only
`Nonempty (e ⟶ x)` rather than chosen connectors.

The final section isolates the joint-observation theorem.  Its realization
hypothesis is intentionally load-bearing: it says that the declared residual
gauge subgroup consists *exactly* of transformations invisible to every
signature.  Under that hypothesis, residual gauge is the intersection of the
signature kernels, and it is trivial exactly when the joint signature is
faithful.
-/

open CategoryTheory
open CategoryTheory.Category

universe v u w

namespace VerificationKernel.Mechanics.Groupoid

section MarkedOrbit

variable {E : Type u} [Groupoid.{v} E]

/-- The canonical action of base automorphisms on the marking fiber.

This is a named instance value rather than an unrestricted global instance:
different functors on the same groupoid can induce different actions on the
same underlying type. -/
@[reducible]
def markingMulAction (M : E ⥤ Type w) (e : E) :
    MulAction (Aut e) (M.obj e) where
  smul g m := M.map g.hom m
  one_smul m := by
    change M.map (𝟙 e) m = m
    simp only [Functor.map_id_apply]
  mul_smul g h m := by
    change M.map ((g * h).hom) m = M.map g.hom (M.map h.hom m)
    simp only [Aut.Aut_mul_def, Iso.trans_hom, Functor.map_comp_apply]

/-- The action groupoid with the marking action baked into its type. -/
abbrev MarkedActionGroupoid (M : E ⥤ Type w) (e : E) :=
  @ActionCategory (Aut e) _ (M.obj e) (markingMulAction M e)

/-- The orbit quotient with the marking action baked into its type. -/
abbrev MarkingOrbitQuotient (M : E ⥤ Type w) (e : E) :=
  @MulAction.orbitRel.Quotient
    (Aut e) (M.obj e) _ (markingMulAction M e)

/-- The stabilizer subgroup with the marking action baked into its type. -/
abbrev MarkingStabilizer
    (M : E ⥤ Type w) (e : E) (m : M.obj e) :=
  @MulAction.stabilizer
    (Aut e) (M.obj e) _ (markingMulAction M e) m

/-- The full connected component of `e`. -/
abbrev componentAt (e : E) :=
  (ConnectedComponents.mk e).Component

instance componentAtGroupoid (e : E) : Groupoid (componentAt e) :=
  Groupoid.ofFullyFaithfulToGroupoid
    (ConnectedComponents.ι (ConnectedComponents.mk e))
    (ObjectProperty.fullyFaithfulι _)

/-- The distinguished copy of `e` in its connected component. -/
def baseInComponent (e : E) : componentAt e :=
  ⟨e, rfl⟩

/-- Marking data restricted to the connected component of `e`. -/
def markingOnComponent (M : E ⥤ Type w) (e : E) :
    componentAt e ⥤ Type w :=
  ConnectedComponents.ι (ConnectedComponents.mk e) ⋙ M

/-- The component-restricted category of marked objects. -/
abbrev MarkedComponent (M : E ⥤ Type w) (e : E) :=
  (markingOnComponent M e).Elements

/-- The marked object over the chosen representative `e` with marking `m`. -/
def markedBaseObject (M : E ⥤ Type w) (e : E) (m : M.obj e) :
    MarkedComponent M e :=
  ⟨baseInComponent e, m⟩

section MarkedEquivalence

local instance markingMulActionInst (M : E ⥤ Type w) (e : E) :
    MulAction (Aut e) (M.obj e) :=
  markingMulAction M e

/-- Send a marking to the corresponding marked object over `e`, and send an
action label to the same underlying automorphism in the marked component. -/
def markedOrbitFunctor (M : E ⥤ Type w) (e : E) :
    MarkedActionGroupoid M e ⥤ MarkedComponent M e where
  obj x := ⟨baseInComponent e, x.back⟩
  map {x y} f :=
    CategoryOfElements.homMk _ _
      (ObjectProperty.homMk f.val.hom) f.property
  map_id x := by
    apply CategoryOfElements.ext
    apply ObjectProperty.hom_ext
    rfl
  map_comp f g := by
    apply CategoryOfElements.ext
    apply ObjectProperty.hom_ext
    rfl

instance markedOrbitFunctor_faithful (M : E ⥤ Type w) (e : E) :
    (markedOrbitFunctor M e).Faithful where
  map_injective h := by
    apply Subtype.ext
    apply Aut.ext
    exact congrArg (fun q => q.val.hom) h

instance markedOrbitFunctor_full (M : E ⥤ Type w) (e : E) :
    (markedOrbitFunctor M e).Full where
  map_surjective f := by
    let g : Aut e := asIso f.val.hom
    let lift :
        @Quiver.Hom (MarkedActionGroupoid M e) _ _ _ :=
      ⟨g, f.property⟩
    refine ⟨lift, ?_⟩
    apply CategoryOfElements.ext
    apply ObjectProperty.hom_ext
    rfl

noncomputable instance markedOrbitFunctor_essSurj
    (M : E ⥤ Type w) (e : E) :
    (markedOrbitFunctor M e).EssSurj where
  mem_essImage y := by
    let b := baseInComponent e
    obtain ⟨h : b ⟶ y.fst⟩ :=
      nonempty_hom_of_preconnected_groupoid b y.fst
    let x₀ : M.obj e := (markingOnComponent M e).map (inv h) y.snd
    let x : MarkedActionGroupoid M e :=
      (x₀ : MarkedActionGroupoid M e)
    refine ⟨x, ⟨CategoryOfElements.isoMk _ _ (asIso h) ?_⟩⟩
    dsimp [x, x₀, markedOrbitFunctor]
    exact Functor.map_inv_hom_apply (markingOnComponent M e) h y.snd

/-- The marked component at `e` is equivalent to the action groupoid of the
base automorphism group on the marking fiber.

The definition is noncomputable only because its inverse chooses connectors
inside the component. -/
noncomputable def markedOrbitStabilizerEquivalence
    (M : E ⥤ Type w) (e : E) :
    MarkedComponent M e ≌ MarkedActionGroupoid M e := by
  letI : (markedOrbitFunctor M e).IsEquivalence :=
    Functor.IsEquivalence.mk
  exact (markedOrbitFunctor M e).asEquivalence.symm

end MarkedEquivalence

/-! ## Components are orbits -/

/-- An equivalence of categories induces an equivalence of their exact
connected-component quotients. -/
noncomputable def connectedComponentsEquivOfEquivalence
    {C : Type u} {D : Type w}
    [Category.{v} C] [Category.{v} D]
    (F : C ≌ D) :
    ConnectedComponents C ≃ ConnectedComponents D where
  toFun := F.functor.mapConnectedComponents
  invFun := F.inverse.mapConnectedComponents
  left_inv x := by
    induction x using Quotient.inductionOn' with
    | _ c =>
        exact Quotient.sound
          (Zigzag.of_hom (F.unitIso.app c).inv)
  right_inv x := by
    induction x using Quotient.inductionOn' with
    | _ d =>
        exact Quotient.sound
          (Zigzag.of_hom (F.counitIso.app d).hom)

section GenericAction

variable {G₀ : Type u} [Group G₀]
variable {X : Type w} [MulAction G₀ X]

/-- Exact connected components of any group action groupoid are exactly the
action orbits. -/
noncomputable def actionComponentsEquivOrbits :
    ConnectedComponents (ActionCategory G₀ X) ≃
      MulAction.orbitRel.Quotient G₀ X :=
  Quotient.congr
    (ActionCategory.objEquiv G₀ X).symm
    (by
      intro x y
      constructor
      · intro hxy
        let step :
            ∀ {p q : ActionCategory G₀ X},
              Zag p q →
                MulAction.orbitRel G₀ X p.back q.back := by
          intro p q hpq
          rcases hpq with hpq | hpq
          · rcases hpq with ⟨f⟩
            rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
            refine ⟨f.val⁻¹, ?_⟩
            calc
              f.val⁻¹ • q.back =
                  f.val⁻¹ • (f.val • p.back) := by
                    exact congrArg (f.val⁻¹ • ·) f.property.symm
              _ = p.back := inv_smul_smul f.val p.back
          · rcases hpq with ⟨f⟩
            rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
            exact ⟨f.val, f.property⟩
        induction hxy with
        | refl =>
            exact (MulAction.orbitRel G₀ X).refl x.back
        | tail hxy hyz ih =>
            exact (MulAction.orbitRel G₀ X).trans ih (step hyz)
      · intro hxy
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy
        rcases hxy with ⟨g, hg⟩
        change g • y.back = x.back at hg
        apply Zigzag.of_hom
        refine ⟨g⁻¹, ?_⟩
        change g⁻¹ • x.back = y.back
        calc
          g⁻¹ • x.back = g⁻¹ • (g • y.back) := by
            exact congrArg (g⁻¹ • ·) hg.symm
          _ = y.back := inv_smul_smul g y.back)

end GenericAction

section MarkedComponents

local instance markedComponentsMulActionInst (M : E ⥤ Type w) (e : E) :
    MulAction (Aut e) (M.obj e) :=
  markingMulAction M e

/-- Formal marked-object components are marking orbits. -/
noncomputable def markedComponentsEquivOrbits
    (M : E ⥤ Type w) (e : E) :
    ConnectedComponents (MarkedComponent M e) ≃
      MarkingOrbitQuotient M e :=
  (connectedComponentsEquivOfEquivalence
      (markedOrbitStabilizerEquivalence M e)).trans
    (actionComponentsEquivOrbits
      (G₀ := Aut e) (X := M.obj e))

end MarkedComponents

/-! ## Marked automorphisms are stabilizers -/

section MarkedStabilizer

local instance markedStabilizerMulActionInst (M : E ⥤ Type w) (e : E) :
    MulAction (Aut e) (M.obj e) :=
  markingMulAction M e

/-- The automorphism group of a marked base object is its stabilizer under
the marking action. -/
noncomputable def markedAutomorphismEquivStabilizer
    (M : E ⥤ Type w) (e : E) (m : M.obj e) :
    Aut (markedBaseObject M e m) ≃*
      MarkingStabilizer M e m :=
    { toFun := fun a =>
        ⟨asIso a.hom.val.hom, a.hom.property⟩
      invFun := fun g =>
        CategoryOfElements.isoMk _ _
          (ObjectProperty.isoMk _ g.1) g.2
      left_inv := by
        intro a
        apply Aut.ext
        apply CategoryOfElements.ext
        apply ObjectProperty.hom_ext
        rfl
      right_inv := by
        intro g
        apply Subtype.ext
        apply Aut.ext
        rfl
      map_mul' := by
        intro a b
        apply Subtype.ext
        apply Aut.ext
        rfl }

end MarkedStabilizer

/-! ## Torsor criterion -/

/-- Plain, proposition-valued torsor data for a group action: the carrier is
nonempty, the action is transitive, and the action is free. -/
def ActionTorsor
    (G₀ : Type u) [Group G₀]
    (X : Type w) [MulAction G₀ X] : Prop :=
  Nonempty X ∧
    (∀ x y : X, ∃ g : G₀, g • x = y) ∧
    (∀ (x : X) (g h : G₀), g • x = h • x → g = h)

/-- The plain torsor predicate specialized to the marking action.  No
typeclass registration or finiteness is hidden in this predicate. -/
def MarkingTorsor (M : E ⥤ Type w) (e : E) : Prop :=
  @ActionTorsor (Aut e) _ (M.obj e) (markingMulAction M e)

/-- Structural contractibility (one object up to reachability and a unique
arrow between every pair) is invariant under categorical equivalence. -/
private theorem uniqueHomProperty_of_equivalence
    {C : Type u} {D : Type w}
    [Category.{v} C] [Category.{v} D]
    (F : C ≌ D)
    (hC : Nonempty C ∧
      ∀ x y : C, Nonempty (Unique (x ⟶ y))) :
    Nonempty D ∧ ∀ x y : D, Nonempty (Unique (x ⟶ y)) := by
  rcases hC with ⟨⟨c⟩, hC⟩
  refine ⟨⟨F.functor.obj c⟩, ?_⟩
  intro x y
  rcases hC (F.inverse.obj x) (F.inverse.obj y) with ⟨hxy⟩
  let f₀ : x ⟶ y :=
    (F.counitIso.app x).inv ≫
      F.functor.map hxy.default ≫
      (F.counitIso.app y).hom
  refine ⟨{ default := f₀, uniq := ?_ }⟩
  intro f
  apply F.inverse.map_injective
  exact (hxy.uniq (F.inverse.map f)).trans
    (hxy.uniq (F.inverse.map f₀)).symm

/-- Structural contractibility is invariant under equivalence, in both
directions. -/
private theorem uniqueHomProperty_iff_of_equivalence
    {C : Type u} {D : Type w}
    [Category.{v} C] [Category.{v} D]
    (F : C ≌ D) :
    (Nonempty C ∧ ∀ x y : C, Nonempty (Unique (x ⟶ y))) ↔
      (Nonempty D ∧ ∀ x y : D, Nonempty (Unique (x ⟶ y))) := by
  constructor
  · exact uniqueHomProperty_of_equivalence F
  · exact uniqueHomProperty_of_equivalence F.symm

/-- The action groupoid is structurally contractible exactly when its action
is a torsor. -/
theorem actionGroupoid_uniqueHom_iff_torsor
    {G₀ : Type u} [Group G₀]
    {X : Type w} [MulAction G₀ X] :
    (Nonempty (ActionCategory G₀ X) ∧
      ∀ x y : ActionCategory G₀ X,
        Nonempty (Unique (x ⟶ y))) ↔
      ActionTorsor G₀ X := by
  constructor
  · rintro ⟨hObj, hHom⟩
    refine ⟨Nonempty.map ActionCategory.back hObj, ?_, ?_⟩
    · intro x y
      rcases hHom
          (x : ActionCategory G₀ X)
          (y : ActionCategory G₀ X) with
        ⟨hxy⟩
      exact ⟨hxy.default.val, hxy.default.property⟩
    · intro x g h hgh
      let xObj : ActionCategory G₀ X :=
        ActionCategory.objEquiv G₀ X x
      let yObj : ActionCategory G₀ X :=
        ActionCategory.objEquiv G₀ X (g • x)
      let fg :
          xObj ⟶ yObj :=
        ⟨g, rfl⟩
      let fh :
          xObj ⟶ yObj :=
        ⟨h, hgh.symm⟩
      rcases hHom xObj yObj with ⟨hxy⟩
      have hfg : fg = hxy.default := hxy.uniq fg
      have hfh : fh = hxy.default := hxy.uniq fh
      exact congrArg Subtype.val (hfg.trans hfh.symm)
  · rintro ⟨hObj, hTrans, hFree⟩
    refine ⟨Nonempty.map
      (ActionCategory.objEquiv G₀ X) hObj, ?_⟩
    intro x y
    rcases hTrans x.back y.back with ⟨g, hg⟩
    let f : x ⟶ y := ⟨g, hg⟩
    refine ⟨{ default := f, uniq := ?_ }⟩
    intro a
    apply Subtype.ext
    exact hFree x.back a.val f.val
      (a.property.trans f.property.symm)

/-- The component-restricted marked category is coherently contractible
exactly when the base automorphism action on its marking fiber is a torsor.

This is componentwise.  It makes no claim about marked objects lying over
other connected components of the ambient groupoid. -/
theorem markedComponent_coherentlyContractible_iff_torsor
    (M : E ⥤ Type w) (e : E) :
    CoherentlyContractible (MarkedComponent M e) ↔
      MarkingTorsor M e := by
  letI : MulAction (Aut e) (M.obj e) :=
    markingMulAction M e
  rw [CoherentlyContractible, CategoryTheory.equiv_punit_iff_unique]
  exact
    (uniqueHomProperty_iff_of_equivalence
      (markedOrbitStabilizerEquivalence M e)).trans
      (actionGroupoid_uniqueHom_iff_torsor
        (G₀ := Aut e) (X := M.obj e))

end MarkedOrbit

/-! ## Joint signatures and residual gauge -/

section ResidualGauge

universe uK uI uG

variable {K : Type uK} [Group K]
variable {I : Type uI} {G : I → Type uG} [∀ i, Group (G i)]

/-- A family of signatures is jointly faithful when its product
homomorphism is injective. -/
def JointFaithful (χ : ∀ i, K →* G i) : Prop :=
  Function.Injective (MonoidHom.pi χ)

/-- Load-bearing realization hypothesis for a declared residual gauge
subgroup.  Membership in `H` is equivalent to invisibility to every selected
signature; neither implication is inferred merely from the existence of the
signature maps. -/
def RealizesResidualGauge
    (H : Subgroup K) (χ : ∀ i, K →* G i) : Prop :=
  ∀ g : K, g ∈ H ↔ ∀ i, χ i g = 1

/-- A realized residual gauge subgroup is the intersection of all signature
kernels. -/
theorem residualGauge_eq_iInf_ker
    (H : Subgroup K) (χ : ∀ i, K →* G i)
    (h : RealizesResidualGauge H χ) :
    H = ⨅ i, (χ i).ker := by
  ext g
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]
  exact h g

/-- Reserved exact theorem: realized residual gauge is trivial exactly when
the joint signature is faithful. -/
theorem residualGauge_trivial_iff_jointFaithful
    (H : Subgroup K) (χ : ∀ i, K →* G i)
    (h : RealizesResidualGauge H χ) :
    H = ⊥ ↔ JointFaithful χ := by
  have hker : (MonoidHom.pi χ).ker = ⨅ i, (χ i).ker := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_iInf]
    constructor
    · intro hg i
      exact congrFun hg i
    · intro hg
      funext i
      exact hg i
  rw [residualGauge_eq_iInf_ker H χ h, ← hker,
    MonoidHom.ker_eq_bot_iff]
  rfl

end ResidualGauge

end VerificationKernel.Mechanics.Groupoid
