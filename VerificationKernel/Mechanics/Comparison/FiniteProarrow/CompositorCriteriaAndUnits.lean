import VerificationKernel.Mechanics.Comparison.FiniteProarrow.HorizontalCoend

noncomputable section

open Function

universe u

namespace VerificationKernel.Mechanics.Comparison

/-! ## Exact compositor criteria -/

section CompositorCriteria

variable {Λ : Type u} [PartialOrder Λ] {A : RosterFamily Λ} {J H G : Λ}
  (v : Reduct J H) (u : Reduct H G) (L : Occurrence A J) (K : Occurrence A G)

/-- Connectedness means connectedness of the undirected comparability graph, expressed directly
by its generated equivalence relation. -/
def InterpolationConnected (A : RosterFamily Λ) (H : Λ) {J G : Λ}
    (L : Occurrence A J) (K : Occurrence A G) : Prop :=
  ∀ x y : Interpolation A H L K,
    Relation.EqvGen (InterpolationComparable (A := A) (H := H) (L := L) (K := K)) x y

theorem interpolation_nonempty_of_coend (q : CompositeCoend v u L K) :
    Nonempty (Interpolation A H L K) :=
  Quotient.inductionOn q fun x => ⟨rawToInterpolation v u L K x⟩

/-- Surjectivity is exactly interpolation existence whenever the direct comparison exists. -/
theorem compositor_surjective_iff :
    Function.Surjective (compositor v u L K) ↔
      (L.1 ≤ K.1 → Nonempty (Interpolation A H L K)) := by
  constructor
  · intro hsur hLK
    obtain ⟨q, _⟩ := hsur (show ComparisonEntry A ⟨le_trans u.down v.down⟩ L K from ⟨hLK⟩)
    exact interpolation_nonempty_of_coend v u L K q
  · intro hexact target
    obtain ⟨M⟩ := hexact target.down
    exact ⟨Quotient.mk (Relation.EqvGen.setoid (RawComparable v u L K))
      (interpolationToRaw v u L K M), Subsingleton.elim _ _⟩

/-- Injectivity is exactly connectedness of the interpolation comparability graph. -/
theorem compositor_injective_iff :
    Function.Injective (compositor v u L K) ↔ InterpolationConnected A H L K := by
  let E := coendEquivComponents v u L K
  constructor
  · intro hinj x y
    exact Quotient.exact (E.symm.injective (hinj (Subsingleton.elim _ _)))
  · intro hconnected q r _
    apply E.injective
    induction E q using Quotient.inductionOn with
    | _ x =>
        induction E r using Quotient.inductionOn with
        | _ y => exact Quotient.sound (hconnected x y)

/-- Exact bijectivity criterion, separating empty from disconnected interpolation. -/
theorem compositor_bijective_iff :
    Function.Bijective (compositor v u L K) ↔
      (L.1 ≤ K.1 → Nonempty (Interpolation A H L K)) ∧ InterpolationConnected A H L K :=
  ⟨fun h => ⟨(compositor_surjective_iff v u L K).mp h.2, (compositor_injective_iff v u L K).mp h.1⟩,
   fun h => ⟨(compositor_injective_iff v u L K).mpr h.2, (compositor_surjective_iff v u L K).mpr h.1⟩⟩

/-- If the direct endpoint comparison is absent, the interpolation is empty by transitivity. -/
theorem interpolation_isEmpty_of_not_le (hLK : ¬ L.1 ≤ K.1) :
    IsEmpty (Interpolation A H L K) :=
  ⟨fun M => hLK (le_trans M.2.1 M.2.2)⟩

/-- If the direct endpoint comparison is absent, the coend is empty as well. -/
theorem coend_isEmpty_of_not_le (hLK : ¬ L.1 ≤ K.1) : IsEmpty (CompositeCoend v u L K) :=
  ⟨fun q => (interpolation_isEmpty_of_not_le (A := A) L K hLK).false
    (interpolation_nonempty_of_coend v u L K q).some⟩

/-- The absent-direct-entry case is an exact empty-to-empty bijection. -/
theorem compositor_bijective_of_not_le (hLK : ¬ L.1 ≤ K.1) :
    Function.Bijective (compositor v u L K) :=
  ⟨fun q _ _ => False.elim ((coend_isEmpty_of_not_le v u L K hLK).false q),
   fun target => False.elim (hLK target.down)⟩

/-- Pointwise exact criterion for every compositor in a roster family. -/
def AllCompositorsBijective (A : RosterFamily Λ) : Prop :=
  ∀ {J H G : Λ} (v : Reduct J H) (u : Reduct H G) (L : Occurrence A J) (K : Occurrence A G),
    Function.Bijective (compositor v u L K)

/-- Roster-level interpolation criterion. -/
def AllInterpolationsExact (A : RosterFamily Λ) : Prop :=
  ∀ {J H G : Λ} (_v : Reduct J H) (_u : Reduct H G) (L : Occurrence A J) (K : Occurrence A G),
    (L.1 ≤ K.1 → Nonempty (Interpolation A H L K)) ∧ InterpolationConnected A H L K

theorem allCompositorsBijective_iff :
    AllCompositorsBijective A ↔ AllInterpolationsExact A :=
  ⟨fun h _ _ _ v u L K => (compositor_bijective_iff v u L K).mp (h v u L K),
   fun h _ _ _ v u L K => (compositor_bijective_iff v u L K).mpr (h v u L K)⟩

end CompositorCriteria

/-! ## Literal identity matrices and canonical unit equivalences -/

section Units

variable {Λ : Type u} [PartialOrder Λ] {A : RosterFamily Λ} {H G : Λ}
  (u : Reduct H G) (L : Occurrence A H) (K : Occurrence A G)

/-- Composition with the identity matrix at the source color is bijective via mediator `L`. -/
theorem rightUnitCompositor_bijective :
    Function.Bijective (compositor (show Reduct H H from ⟨le_rfl⟩) u L K) := by
  refine (compositor_bijective_iff (show Reduct H H from ⟨le_rfl⟩) u L K).mpr
    ⟨fun hLK => ⟨⟨L, le_rfl, hLK⟩⟩, fun x y => ?_⟩
  let center : Interpolation A H L K := ⟨L, le_rfl, le_trans x.2.1 x.2.2⟩
  exact Relation.EqvGen.trans x center y
    (Relation.EqvGen.rel _ _ (Or.inr x.2.1)) (Relation.EqvGen.rel _ _ (Or.inl y.2.1))

/-- Canonical right-unit equivalence whose forward map is the actual coend compositor. -/
def rightUnitEquiv :
    CompositeCoend (show Reduct H H from ⟨le_rfl⟩) u L K ≃ ComparisonEntry A u L K :=
  Equiv.ofBijective (compositor (show Reduct H H from ⟨le_rfl⟩) u L K)
    (rightUnitCompositor_bijective u L K)

@[simp] theorem rightUnitEquiv_apply
    (q : CompositeCoend (show Reduct H H from ⟨le_rfl⟩) u L K) :
    rightUnitEquiv u L K q = compositor (show Reduct H H from ⟨le_rfl⟩) u L K q := rfl

/-- Composition with the identity matrix at the target color is bijective via mediator `K`. -/
theorem leftUnitCompositor_bijective :
    Function.Bijective (compositor u (show Reduct G G from ⟨le_rfl⟩) L K) := by
  refine (compositor_bijective_iff u (show Reduct G G from ⟨le_rfl⟩) L K).mpr
    ⟨fun hLK => ⟨⟨K, hLK, le_rfl⟩⟩, fun x y => ?_⟩
  let center : Interpolation A G L K := ⟨K, le_trans x.2.1 x.2.2, le_rfl⟩
  exact Relation.EqvGen.trans x center y
    (Relation.EqvGen.rel _ _ (Or.inl x.2.2)) (Relation.EqvGen.rel _ _ (Or.inr y.2.2))

/-- Canonical left-unit equivalence whose forward map is the actual coend compositor. -/
def leftUnitEquiv :
    CompositeCoend u (show Reduct G G from ⟨le_rfl⟩) L K ≃ ComparisonEntry A u L K :=
  Equiv.ofBijective (compositor u (show Reduct G G from ⟨le_rfl⟩) L K)
    (leftUnitCompositor_bijective u L K)

@[simp] theorem leftUnitEquiv_apply
    (q : CompositeCoend u (show Reduct G G from ⟨le_rfl⟩) L K) :
    leftUnitEquiv u L K q = compositor u (show Reduct G G from ⟨le_rfl⟩) L K q := rfl

end Units

end VerificationKernel.Mechanics.Comparison

end
