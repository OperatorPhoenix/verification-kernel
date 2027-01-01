import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Hom.BoundedLattice

/-!
# Finite Boolean-frame descent

F3 Unit 12, subproof 1 only.  Let `U i` be a finite family of chart
corners in a bounded distributive lattice.  A local family `V i ≤ U i`
matches when

```
V i ⊓ U j = V j ⊓ U i
```

for every pair of charts.  Restriction sends a global element `V` to
`V ⊓ U i`, while gluing takes the finite join of the local family.  If
the charts cover top, these maps are mutually inverse.  The equivalence
is an order isomorphism, hence a bounded-lattice equivalence; both
directions are also exposed as `BoundedLatticeHom`s.

The abstract theorem is stronger than the selected finite Boolean
application: it needs only a bounded distributive lattice and a finite
chart index.  The carrier lattice itself need not be finite, and no
Boolean complements, atoms, disjoint refinement, arbitrary joins,
locale structure, choice of representatives, packet assembly, or
operation-closure claim enters this file.
-/

noncomputable section

namespace VerificationKernel.Mechanics.Descent.FiniteBooleanFrameDescent

universe uL uI

variable {L : Type uL} {I : Type uI}

/-! ## Matching chart corners -/

/-- A chartwise family below `U` satisfying the exact pairwise matching
equations. -/
structure MatchingCorner
    [DistribLattice L] [BoundedOrder L]
    (U : I → L) where
  value : I → L
  le_chart : ∀ i, value i ≤ U i
  compatible :
    ∀ i j, value i ⊓ U j = value j ⊓ U i

namespace MatchingCorner

variable [DistribLattice L] [BoundedOrder L]
variable {U : I → L}

instance : CoeFun (MatchingCorner U) (fun _ => I → L) :=
  ⟨MatchingCorner.value⟩

@[ext]
theorem ext
    {V W : MatchingCorner U}
    (h : ∀ i, V i = W i) :
    V = W := by
  cases V with
  | mk v hv hc =>
      cases W with
      | mk w hw wc =>
          have hvw : v = w := funext h
          subst w
          rfl

/-- Pointwise join of matching corners.  Distributivity is used exactly
to push each overlap corner through the join. -/
protected def sup
    (V W : MatchingCorner U) :
    MatchingCorner U where
  value := fun i => V i ⊔ W i
  le_chart := fun i =>
    sup_le (V.le_chart i) (W.le_chart i)
  compatible := by
    intro i j
    calc
      (V i ⊔ W i) ⊓ U j =
          (V i ⊓ U j) ⊔ (W i ⊓ U j) := by
            rw [inf_sup_right]
      _ = (V j ⊓ U i) ⊔ (W j ⊓ U i) := by
            rw [V.compatible i j, W.compatible i j]
      _ = (V j ⊔ W j) ⊓ U i := by
            rw [inf_sup_right]

/-- Pointwise meet of matching corners. -/
protected def inf
    (V W : MatchingCorner U) :
    MatchingCorner U where
  value := fun i => V i ⊓ W i
  le_chart := fun i =>
    inf_le_left.trans (V.le_chart i)
  compatible := by
    intro i j
    calc
      (V i ⊓ W i) ⊓ U j =
          (V i ⊓ U j) ⊓ (W i ⊓ U j) := by
            rw [← inf_idem (U j)]
            ac_rfl
      _ = (V j ⊓ U i) ⊓ (W j ⊓ U i) := by
            rw [V.compatible i j, W.compatible i j]
      _ = (V j ⊓ W j) ⊓ U i := by
            rw [← inf_idem (U i)]
            ac_rfl

/-- Matching corners inherit the pointwise lattice order. -/
instance : Lattice (MatchingCorner U) where
  le := fun V W => ∀ i, V i ≤ W i
  le_refl := fun _ _ => le_rfl
  le_trans := fun _ _ _ hVW hWZ i =>
    (hVW i).trans (hWZ i)
  le_antisymm := by
    intro V W hVW hWV
    apply ext
    intro i
    exact le_antisymm (hVW i) (hWV i)
  sup := MatchingCorner.sup
  le_sup_left := fun _ _ _ => le_sup_left
  le_sup_right := fun _ _ _ => le_sup_right
  sup_le := fun _ _ _ hV hW i =>
    sup_le (hV i) (hW i)
  inf := MatchingCorner.inf
  inf_le_left := fun _ _ _ => inf_le_left
  inf_le_right := fun _ _ _ => inf_le_right
  le_inf := fun _ _ _ hV hW i =>
    le_inf (hV i) (hW i)

/-- The local top is the chart family itself. -/
protected def top : MatchingCorner U where
  value := U
  le_chart := fun _ => le_rfl
  compatible := fun i j =>
    inf_comm (U i) (U j)

/-- The local bottom is pointwise bottom. -/
protected def bot : MatchingCorner U where
  value := fun _ => ⊥
  le_chart := fun _ => bot_le
  compatible := by
    simp

instance : BoundedOrder (MatchingCorner U) where
  top := MatchingCorner.top
  le_top := fun V i => V.le_chart i
  bot := MatchingCorner.bot
  bot_le := fun _ _ => bot_le

/-- The pointwise lattice of matching corners remains distributive. -/
instance : DistribLattice (MatchingCorner U) where
  le_sup_inf := by
    intro V W Z i
    exact le_sup_inf

@[simp]
theorem top_apply (i : I) :
    (⊤ : MatchingCorner U) i = U i :=
  rfl

@[simp]
theorem bot_apply (i : I) :
    (⊥ : MatchingCorner U) i = ⊥ :=
  rfl

@[simp]
theorem sup_apply
    (V W : MatchingCorner U)
    (i : I) :
    (V ⊔ W) i = V i ⊔ W i :=
  rfl

@[simp]
theorem inf_apply
    (V W : MatchingCorner U)
    (i : I) :
    (V ⊓ W) i = V i ⊓ W i :=
  rfl

end MatchingCorner

/-! ## Restriction and finite-join gluing -/

variable [DistribLattice L] [BoundedOrder L]

/-- Restrict a global lattice element to every chart corner. -/
def restrict
    (U : I → L)
    (V : L) :
    MatchingCorner U where
  value := fun i => V ⊓ U i
  le_chart := fun _ => inf_le_right
  compatible := by
    intro i j
    ac_rfl

@[simp]
theorem restrict_apply
    (U : I → L)
    (V : L)
    (i : I) :
    restrict U V i = V ⊓ U i :=
  rfl

/-- Restriction is a bounded-lattice homomorphism before any coverage
hypothesis is imposed. -/
def restrictionHom
    (U : I → L) :
    BoundedLatticeHom L (MatchingCorner U) where
  toFun := restrict U
  map_sup' := by
    intro V W
    apply MatchingCorner.ext
    intro i
    exact inf_sup_right V W (U i)
  map_inf' := by
    intro V W
    apply MatchingCorner.ext
    intro i
    change (V ⊓ W) ⊓ U i =
      (V ⊓ U i) ⊓ (W ⊓ U i)
    rw [← inf_idem (U i)]
    ac_rfl
  map_top' := by
    apply MatchingCorner.ext
    intro i
    change (⊤ : L) ⊓ U i = U i
    exact top_inf_eq (U i)
  map_bot' := by
    apply MatchingCorner.ext
    intro i
    change (⊥ : L) ⊓ U i = ⊥
    exact bot_inf_eq (U i)

/-- Glue a finite matching family by taking its finite join. -/
def glue
    [Fintype I]
    {U : I → L}
    (V : MatchingCorner U) :
    L :=
  Finset.univ.sup (fun i => V i)

/-- Coverage reconstructs a global element from all of its restrictions. -/
@[simp]
theorem glue_restrict
    [Fintype I]
    (U : I → L)
    (hcover : Finset.univ.sup U = ⊤)
    (V : L) :
    glue (restrict U V) = V := by
  calc
    glue (restrict U V) =
        Finset.univ.sup (fun i => V ⊓ U i) :=
      rfl
    _ = V ⊓ Finset.univ.sup U := by
      rw [Finset.sup_inf_distrib_left]
    _ = V := by
      rw [hcover, inf_top_eq]

/-- Pairwise matching reconstructs every local component from the finite
join.  This direction does not need coverage. -/
@[simp]
theorem restrict_glue
    [Fintype I]
    (U : I → L)
    (V : MatchingCorner U) :
    restrict U (glue V) = V := by
  apply MatchingCorner.ext
  intro j
  change
    (Finset.univ.sup fun i => V i) ⊓ U j = V j
  rw [Finset.sup_inf_distrib_right]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    calc
      V i ⊓ U j = V j ⊓ U i :=
        V.compatible i j
      _ ≤ V j := inf_le_left
  · apply le_trans (le_inf le_rfl (V.le_chart j))
    exact
      Finset.le_sup
        (f := fun i => V i ⊓ U j)
        (Finset.mem_univ j)

/-- A matching family has exactly one global glue. -/
theorem glue_unique
    [Fintype I]
    (U : I → L)
    (hcover : Finset.univ.sup U = ⊤)
    (V : MatchingCorner U)
    {W : L}
    (hW : restrict U W = V) :
    W = glue V := by
  rw [← hW, glue_restrict U hcover]

/-! ## Canonical bounded-lattice equivalence -/

/-- Restriction and finite-join gluing as an explicit equivalence. -/
def restrictionEquiv
    [Fintype I]
    (U : I → L)
    (hcover : Finset.univ.sup U = ⊤) :
    L ≃ MatchingCorner U where
  toFun := restrict U
  invFun := glue
  left_inv := glue_restrict U hcover
  right_inv := restrict_glue U

/-- The canonical descent equivalence is order-exact, not merely a
bijection.  Since both sides are bounded lattices, Mathlib's
`OrderIsoClass` instances make this a bounded-lattice equivalence. -/
def restrictionOrderIso
    [Fintype I]
    (U : I → L)
    (hcover : Finset.univ.sup U = ⊤) :
    L ≃o MatchingCorner U where
  toEquiv := restrictionEquiv U hcover
  map_rel_iff' := by
    intro V W
    constructor
    · intro h
      calc
        V = glue (restrict U V) :=
          (glue_restrict U hcover V).symm
        _ ≤ glue (restrict U W) := by
          apply Finset.sup_le
          intro i _
          exact
            (h i).trans
              (Finset.le_sup
                (f := fun j => W ⊓ U j)
                (Finset.mem_univ i))
        _ = W :=
          glue_restrict U hcover W
    · intro h i
      exact inf_le_inf_right (U i) h

/-- Finite-join gluing as the inverse bounded-lattice homomorphism. -/
def glueHom
    [Fintype I]
    (U : I → L)
    (hcover : Finset.univ.sup U = ⊤) :
    BoundedLatticeHom (MatchingCorner U) L :=
  (restrictionOrderIso U hcover).symm

@[simp]
theorem restrictionHom_apply
    (U : I → L)
    (V : L) :
    restrictionHom U V = restrict U V :=
  rfl

@[simp]
theorem glueHom_apply
    [Fintype I]
    (U : I → L)
    (hcover : Finset.univ.sup U = ⊤)
    (V : MatchingCorner U) :
    glueHom U hcover V = glue V :=
  rfl

/-! ## Exact bounded-lattice laws -/

@[simp]
theorem restrict_bot
    (U : I → L) :
    restrict U ⊥ = ⊥ :=
  map_bot (restrictionHom U)

@[simp]
theorem restrict_top
    (U : I → L) :
    restrict U ⊤ = ⊤ :=
  map_top (restrictionHom U)

@[simp]
theorem restrict_inf
    (U : I → L)
    (V W : L) :
    restrict U (V ⊓ W) =
      restrict U V ⊓ restrict U W :=
  map_inf (restrictionHom U) V W

@[simp]
theorem restrict_sup
    (U : I → L)
    (V W : L) :
    restrict U (V ⊔ W) =
      restrict U V ⊔ restrict U W :=
  map_sup (restrictionHom U) V W

@[simp]
theorem glue_bot
    [Fintype I]
    (U : I → L)
    (hcover : Finset.univ.sup U = ⊤) :
    glue (⊥ : MatchingCorner U) = ⊥ :=
  map_bot (glueHom U hcover)

@[simp]
theorem glue_top
    [Fintype I]
    (U : I → L)
    (hcover : Finset.univ.sup U = ⊤) :
    glue (⊤ : MatchingCorner U) = ⊤ :=
  map_top (glueHom U hcover)

@[simp]
theorem glue_inf
    [Fintype I]
    (U : I → L)
    (hcover : Finset.univ.sup U = ⊤)
    (V W : MatchingCorner U) :
    glue (V ⊓ W) = glue V ⊓ glue W :=
  map_inf (glueHom U hcover) V W

@[simp]
theorem glue_sup
    [Fintype I]
    (U : I → L)
    (hcover : Finset.univ.sup U = ⊤)
    (V W : MatchingCorner U) :
    glue (V ⊔ W) = glue V ⊔ glue W :=
  map_sup (glueHom U hcover) V W

end VerificationKernel.Mechanics.Descent.FiniteBooleanFrameDescent
