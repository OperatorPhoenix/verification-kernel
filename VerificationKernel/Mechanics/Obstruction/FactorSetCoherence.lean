import VerificationKernel.Mechanics.Obstruction.ComponentGaugeObstruction
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# Noncommutative factor-set coherence

For a representative-level compatible component presentation, transport of
fiber automorphisms followed by conjugation through the selected comparison
isomorphism gives the induced automorphism-band map.  Because the authored
transport is a pseudofunctor, these maps form a weak action rather than a
strict one.  Its defect is exactly the literal `factorSet` already defined
for the presentation.

This file retains the authored compositor and proves the noncommutative
weak-action and quadruple factor-set identities.  It assumes no commutativity,
performs no strictification, and assigns no cohomology class.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Obstruction

universe u v uF vF

open VerificationKernel.Mechanics.Descent

variable {B : Type u} [Category.{v} B]
variable {E : NormalizedGroupoidTransport.{u, v, uF, vF} B}
variable {component : CompatibleComponent E}

namespace ComponentPresentation

/-- Mathlib's multiplication on a categorical automorphism group, exposed
with the object type fixed before elaboration unfolds `Aut X` to `X ≅ X`. -/
def automorphismProduct
    {C : Type*} [Category C] {X : C}
    (first second : Aut X) :
    Aut X :=
  @Mul.mul (Aut X) (Aut.instGroup X).toMul first second

theorem automorphismProduct_eq_trans
    {C : Type*} [Category C] {X : C}
    (first second : Aut X) :
    automorphismProduct first second = second ≪≫ first :=
  rfl

/-- Transport an automorphism along a base arrow, then identify the
transported representative with the selected representative at the source.

No commutativity is assumed: this is a homomorphism between the full
automorphism groups of the two representatives.
-/
def automorphismBandMap
    (presentation : ComponentPresentation E component)
    {source target : B} (f : source ⟶ target) :
    Aut (presentation.representative target) →*
      Aut (presentation.representative source) where
  toFun automorphism :=
    (presentation.comparison f).conjAut
      ((E.transport f).mapIso automorphism)
  map_one' := by
    exact
      map_one
        ((presentation.comparison f).conjAut.toMonoidHom.comp
          ((E.transport f).mapAut
            (presentation.representative target)))
  map_mul' first second := by
    exact
      map_mul
        ((presentation.comparison f).conjAut.toMonoidHom.comp
          ((E.transport f).mapAut
            (presentation.representative target)))
        first second

/-- The authored compositor identifies successive transport of an
automorphism with conjugated one-step composite transport. -/
theorem mapAut_mapAut
    (presentation : ComponentPresentation E component)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (automorphism : Aut (presentation.representative c)) :
    (E.transport f).mapIso
        ((E.transport g).mapIso automorphism) =
      ((E.compositor f g).app
          (presentation.representative c)).conjAut
        ((E.transport (f ≫ g)).mapIso automorphism) := by
  apply Aut.ext
  simp only [Iso.conjAut_hom, Iso.conj_apply, Functor.mapIso_hom]
  exact
    (NatIso.naturality_1 (E.compositor f g)
      automorphism.hom).symm

/-- The normalized compositor is the ordinary pseudofunctor compositor;
the flexible total-arrow presentation used in its definition contributes
only a reflexive equality proof. -/
private theorem compositor_eq_mapComp
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    E.compositor f g =
      Cat.Hom.toNatIso
        (E.pseudofunctor.mapComp
          (NormalizedGroupoidTransport.baseArrow g)
          (NormalizedGroupoidTransport.baseArrow f)) := by
  simp only [NormalizedGroupoidTransport.compositor]
  apply congrArg Cat.Hom.toNatIso
  convert
    E.pseudofunctor.mapComp'_eq_mapComp
      (NormalizedGroupoidTransport.baseArrow g)
      (NormalizedGroupoidTransport.baseArrow f) using 1 <;>
    rfl

/-- A dependent comparison family respects equality of base arrows through
the corresponding equality transport on its source object. -/
private theorem comparison_eq_eqToIso_trans
    (presentation : ComponentPresentation E component)
    {source target : B} {left right : source ⟶ target}
    (equality : left = right) :
    presentation.comparison left =
      eqToIso
          (congrArg
            (fun arrow =>
              (E.transport arrow).obj
                (presentation.representative target))
            equality) ≪≫
        presentation.comparison right := by
  subst right
  simp

/-- The exact weak-action law.  Successive transport along `g` and `f`
equals transport along `f ≫ g` conjugated by the compositor-sensitive factor
set. -/
theorem automorphismBandMap_comp
    (presentation : ComponentPresentation E component)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (automorphism : Aut (presentation.representative c)) :
    presentation.automorphismBandMap f
        (presentation.automorphismBandMap g automorphism) =
      (presentation.factorSet f g).conjAut
        (presentation.automorphismBandMap (f ≫ g) automorphism) := by
  have pathEquality :
      (E.compositor f g).app (presentation.representative c) ≪≫
            (E.transport f).mapIso (presentation.comparison g) ≪≫
          presentation.comparison f =
        presentation.comparison (f ≫ g) ≪≫
          presentation.factorSet f g := by
    simp [factorSet, directComparison, iteratedComparison]
  change
    (presentation.comparison f).conjAut
        ((E.transport f).mapIso
          ((presentation.comparison g).conjAut
            ((E.transport g).mapIso automorphism))) =
      (presentation.factorSet f g).conjAut
        ((presentation.comparison (f ≫ g)).conjAut
          ((E.transport (f ≫ g)).mapIso automorphism))
  calc
    _ =
        (presentation.comparison f).conjAut
          (((E.transport f).mapIso
              (presentation.comparison g)).conjAut
            ((E.transport f).mapIso
              ((E.transport g).mapIso automorphism))) := by
          rw [Functor.map_conjAut]
    _ =
        (presentation.comparison f).conjAut
          (((E.transport f).mapIso
              (presentation.comparison g)).conjAut
            (((E.compositor f g).app
                (presentation.representative c)).conjAut
              ((E.transport (f ≫ g)).mapIso automorphism))) := by
          rw [presentation.mapAut_mapAut f g automorphism]
    _ =
        ((E.compositor f g).app
              (presentation.representative c) ≪≫
            (E.transport f).mapIso (presentation.comparison g) ≪≫
          presentation.comparison f).conjAut
            ((E.transport (f ≫ g)).mapIso automorphism) := by
          exact
            (congrArg
                (fun bandAutomorphism =>
                  (presentation.comparison f).conjAut
                    bandAutomorphism)
                (Iso.trans_conjAut
                  ((E.compositor f g).app
                    (presentation.representative c))
                  ((E.transport f).mapIso
                    (presentation.comparison g))
                  ((E.transport (f ≫ g)).mapIso
                    automorphism)).symm).trans
              (Iso.trans_conjAut
                ((E.compositor f g).app
                    (presentation.representative c) ≪≫
                  (E.transport f).mapIso
                    (presentation.comparison g))
                (presentation.comparison f)
                ((E.transport (f ≫ g)).mapIso
                  automorphism)).symm |>.trans
              (congrArg
                (fun path =>
                  path.conjAut
                    ((E.transport (f ≫ g)).mapIso
                      automorphism))
                (Iso.trans_assoc
                  ((E.compositor f g).app
                    (presentation.representative c))
                  ((E.transport f).mapIso
                    (presentation.comparison g))
                  (presentation.comparison f)))
    _ =
        (presentation.comparison (f ≫ g) ≪≫
            presentation.factorSet f g).conjAut
          ((E.transport (f ≫ g)).mapIso automorphism) := by
          rw [pathEquality]
    _ =
        (presentation.factorSet f g).conjAut
          ((presentation.comparison (f ≫ g)).conjAut
            ((E.transport (f ≫ g)).mapIso automorphism)) := by
          exact
            Iso.trans_conjAut
              (presentation.comparison (f ≫ g))
              (presentation.factorSet f g)
              ((E.transport (f ≫ g)).mapIso automorphism)

/-- The exact noncommutative quadruple identity for the chosen comparison
system.

Mathlib multiplies automorphisms in function-composition order:
`(first * second).hom = second.hom ≫ first.hom`.  Thus the displayed order
is literally

`ω(f,g) * ω(f ≫ g,h) = α_f(ω(g,h)) * ω(f,g ≫ h)`.
-/
theorem factorSet_cocycle
    (presentation : ComponentPresentation E component)
    {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    automorphismProduct
        (presentation.factorSet f g)
        (presentation.factorSet (f ≫ g) h) =
      automorphismProduct
        (presentation.automorphismBandMap f
          (presentation.factorSet g h))
        (presentation.factorSet f (g ≫ h)) := by
  have compositorNaturality :
      (E.transport (f ≫ g)).map
            (presentation.comparison h).hom ≫
          ((E.compositor f g).app
            (presentation.representative c)).hom =
        ((E.compositor f g).app
              ((E.transport h).obj
                (presentation.representative d))).hom ≫
          (E.transport f).map
            ((E.transport g).map
              (presentation.comparison h).hom) := by
    exact
      (E.compositor f g).hom.naturality
        (presentation.comparison h).hom
  rw [show
    presentation.automorphismBandMap f
        (presentation.factorSet g h) =
      (presentation.comparison f).conjAut
        ((E.transport f).mapIso
          (presentation.factorSet g h)) from rfl]
  apply Aut.ext
  change
    (presentation.factorSet (f ≫ g) h).hom ≫
        (presentation.factorSet f g).hom =
      (presentation.factorSet f (g ≫ h)).hom ≫
        (presentation.comparison f).inv ≫
          (E.transport f).map
            (presentation.factorSet g h).hom ≫
        (presentation.comparison f).hom
  simp only [factorSet, Iso.trans_hom, Iso.symm_hom]
  simp only [directComparison, Functor.map_comp, Category.assoc]
  simp only [iteratedComparison, Iso.trans_hom, Functor.mapIso_hom]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  erw [((E.transport f).mapIso
    (presentation.comparison (g ≫ h))).hom_inv_id_assoc]
  slice_lhs 3 4 =>
    dsimp only [Functor.comp_obj]
    erw [compositorNaturality]
  simp only [← Category.assoc]
  conv_rhs =>
    erw [← Category.assoc _ _
      (presentation.comparison f).hom]
  apply (cancel_mono (presentation.comparison f).hom).2
  conv_rhs =>
    erw [← Category.assoc _ _
      ((E.transport f).map
        (presentation.comparison g).hom)]
  apply
    (cancel_mono
      ((E.transport f).map
        (presentation.comparison g).hom)).2
  conv_rhs =>
    erw [← Category.assoc _ _
      ((E.transport f).map
        ((E.transport g).map
          (presentation.comparison h).hom))]
  conv_lhs =>
    erw [← Category.assoc _ _
      ((E.transport f).map
        ((E.transport g).map
          (presentation.comparison h).hom))]
  apply
    (cancel_mono
      ((E.transport f).map
        ((E.transport g).map
          (presentation.comparison h).hom))).2
  simp only [compositor_eq_mapComp]
  rw [comparison_eq_eqToIso_trans presentation
    (Category.assoc f g h)]
  have pentagon :=
    E.pseudofunctor.mapComp_assoc_left_hom_app
      (NormalizedGroupoidTransport.baseArrow h)
      (NormalizedGroupoidTransport.baseArrow g)
      (NormalizedGroupoidTransport.baseArrow f)
      (presentation.representative d)
  have whiskeredPentagon :=
    congrArg
      (fun morphism =>
        (presentation.comparison (f ≫ (g ≫ h))).inv ≫
          morphism)
      pentagon.symm
  convert whiskeredPentagon using 1 <;>
    simp only [Iso.trans_inv,
      NormalizedGroupoidTransport.transport,
      NormalizedGroupoidTransport.baseArrow,
      Bicategory.Strict.associator_eqToIso,
      eqToIso.hom,
      PrelaxFunctor.map₂_eqToHom,
      Category.assoc]
  all_goals
    try rfl
  all_goals
    apply heq_of_eq
  all_goals
    simp only [eqToIso.inv, Cat.eqToHom_app, op_comp]
  all_goals
    set_option backward.defeqAttrib.useBackward true in
      set_option backward.isDefEq.respectTransparency false in
        simp
  all_goals
    set_option backward.isDefEq.respectTransparency false in
      rfl

end ComponentPresentation

end VerificationKernel.Mechanics.Obstruction
