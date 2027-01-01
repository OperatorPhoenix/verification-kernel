import VerificationKernel.Mechanics.Obstruction.FactorSetCoherence

/-!
# Identity degeneracies of the component factor set

For an identity-normalized component presentation, the chosen comparison on
every identity arrow is the authored pseudofunctor unitor.  The two
pseudofunctor triangle laws then force both degenerate entries of the literal
factor set to be the identity automorphism.

No transport is strictified: the proof retains the authored unitors and
compositors and uses their coherence laws.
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

/-- The normalized unitor is the ordinary pseudofunctor unitor; the
flexible identity-arrow argument in its definition is reflexive. -/
private theorem unitor_eq_mapId
    (b : B) :
    E.unitor b =
      Cat.Hom.toNatIso
        (E.pseudofunctor.mapId
          (CategoryTheory.LocallyDiscrete.mk (Opposite.op b))) := by
  simp only [NormalizedGroupoidTransport.unitor]
  apply congrArg Cat.Hom.toNatIso
  convert
    E.pseudofunctor.mapId'_eq_mapId
      (CategoryTheory.LocallyDiscrete.mk (Opposite.op b)) using 1 <;>
    rfl

/-- The normalized compositor is the ordinary pseudofunctor compositor. -/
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

/-- The normalized base arrow of an identity is the identity
one-morphism in the locally discrete source bicategory. -/
private theorem baseArrow_id
    (b : B) :
    NormalizedGroupoidTransport.baseArrow (𝟙 b) =
      𝟙 (CategoryTheory.LocallyDiscrete.mk (Opposite.op b)) :=
  rfl

/-- Equality of base arrows transports the dependent comparison family
through the corresponding equality isomorphism on its source object. -/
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

/-- Identity normalization forces the factor set to be trivial when its
first arrow is an identity. -/
theorem factorSet_id_left
    (presentation : ComponentPresentation E component)
    (identityNormalized : presentation.IdentityNormalized)
    {a b : B} (f : a ⟶ b) :
    presentation.factorSet (𝟙 a) f = 1 := by
  apply Aut.ext
  apply
    (presentation.factorSet_eq_one_iff (𝟙 a) f).2
  simp only [directComparison]
  rw [comparison_eq_eqToIso_trans presentation
    (Category.id_comp f)]
  simp only [iteratedComparison, Iso.trans_hom, Functor.mapIso_hom,
    compositor_eq_mapComp]
  rw [identityNormalized a, unitor_eq_mapId]
  set_option backward.defeqAttrib.useBackward true in
    set_option backward.isDefEq.respectTransparency false in
      simp only [baseArrow_id]
  set_option backward.defeqAttrib.useBackward true in
    set_option backward.isDefEq.respectTransparency false in
      simp [NormalizedGroupoidTransport.transport,
        NormalizedGroupoidTransport.baseArrow,
        E.pseudofunctor.mapComp_id_right_hom_app,
        Bicategory.Strict.rightUnitor_eqToIso,
        PrelaxFunctor.map₂_eqToHom,
        ← reassoc_of% Cat.Hom₂.comp_app]

/-- Identity normalization forces the factor set to be trivial when its
second arrow is an identity. -/
theorem factorSet_id_right
    (presentation : ComponentPresentation E component)
    (identityNormalized : presentation.IdentityNormalized)
    {a b : B} (f : a ⟶ b) :
    presentation.factorSet f (𝟙 b) = 1 := by
  apply Aut.ext
  apply
    (presentation.factorSet_eq_one_iff f (𝟙 b)).2
  simp only [directComparison]
  rw [comparison_eq_eqToIso_trans presentation
    (Category.comp_id f)]
  simp only [iteratedComparison, Iso.trans_hom, Functor.mapIso_hom,
    compositor_eq_mapComp]
  rw [identityNormalized b, unitor_eq_mapId]
  set_option backward.defeqAttrib.useBackward true in
    set_option backward.isDefEq.respectTransparency false in
      simp only [baseArrow_id]
  set_option backward.defeqAttrib.useBackward true in
    set_option backward.isDefEq.respectTransparency false in
      simp [NormalizedGroupoidTransport.transport,
        NormalizedGroupoidTransport.baseArrow,
        E.pseudofunctor.mapComp_id_left_hom_app,
        Bicategory.Strict.leftUnitor_eqToIso,
        PrelaxFunctor.map₂_eqToHom,
        ← Functor.map_comp_assoc,
        ← Cat.Hom₂.comp_app]

end ComponentPresentation

end VerificationKernel.Mechanics.Obstruction
