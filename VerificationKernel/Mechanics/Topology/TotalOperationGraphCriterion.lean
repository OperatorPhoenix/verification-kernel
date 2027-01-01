import VerificationKernel.Mechanics.Topology.RosterEnvelopeRefinement

/-!
# Closed-relation criterion for total envelope operations

This is the raw-graph clause of the reviewed total-operation theorem.  The
graph is closed before any quotient or representative-independence claim is
made.  A continuous deterministic extension exists exactly when that raw
closed relation has one and only one target value over every completed source
state.
-/

noncomputable section

open Function Set Topology

universe uX uY uJ uK

namespace VerificationKernel.Mechanics.Topology
namespace RosterEnvelopeRefinement

variable
    {X : Type uX}
    {Y : Type uY}
    {Jc Jd : Type uJ}
    {Kc : Jc → Type uK}
    {Kd : Jd → Type uK}
    [∀ j, TopologicalSpace (Kc j)]
    [∀ j, CompactSpace (Kc j)]
    [∀ j, T2Space (Kc j)]
    [∀ j, TopologicalSpace (Kd j)]
    [∀ j, CompactSpace (Kd j)]
    [∀ j, T2Space (Kd j)]
    (coordC : (j : Jc) → X → Kc j)
    (coordD : (j : Jd) → Y → Kd j)
    (A : Set Jc)
    (B : Set Jd)
    (g : X → Y)

/-- Closure of the raw realized operation graph in the product of selected
compact envelopes. -/
def operationGraphClosure :
    Set (RosterEnvelope coordC A × RosterEnvelope coordD B) :=
  closure
    (Set.range
      (fun x : X =>
        (SelectedRosterEnvelope.denseMap
            (rosterCoordinate coordC A) x,
          SelectedRosterEnvelope.denseMap
            (rosterCoordinate coordD B) (g x))))

/-- Every completed source state has exactly one compatible target value in
the raw graph closure. -/
def ClosedRelationSingletonFibers : Prop :=
  ∀ k : RosterEnvelope coordC A,
    ∃! l : RosterEnvelope coordD B,
      (k, l) ∈ operationGraphClosure coordC coordD A B g

theorem envelopeOperation_exists_iff_closedRelation_singletonFibers :
    Nonempty (EnvelopeOperation coordC coordD A B g) ↔
      ClosedRelationSingletonFibers coordC coordD A B g := by
  constructor
  · rintro ⟨P⟩
    have hgraph_subset :
        operationGraphClosure coordC coordD A B g ⊆
          {z | P.toFun z.1 = z.2} := by
      apply closure_minimal
      · rintro _ ⟨x, rfl⟩
        exact P.denseMap_commutes x
      · exact
          isClosed_eq
            (P.continuous_toFun.comp continuous_fst)
            continuous_snd
    let graphMap :
        RosterEnvelope coordC A →
          RosterEnvelope coordC A × RosterEnvelope coordD B :=
      fun k => (k, P.toFun k)
    have hgraphMap : Continuous graphMap :=
      continuous_id.prodMk P.continuous_toFun
    have himage :
        graphMap ''
            Set.range
              (SelectedRosterEnvelope.denseMap
                (rosterCoordinate coordC A)) =
          Set.range
            (fun x : X =>
              (SelectedRosterEnvelope.denseMap
                  (rosterCoordinate coordC A) x,
                SelectedRosterEnvelope.denseMap
                  (rosterCoordinate coordD B) (g x))) := by
      ext z
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨x, ?_⟩
        exact Prod.ext rfl (P.denseMap_commutes x).symm
      · rintro ⟨x, rfl⟩
        refine
            ⟨SelectedRosterEnvelope.denseMap
              (rosterCoordinate coordC A) x,
            ⟨x, rfl⟩, ?_⟩
        exact Prod.ext rfl (P.denseMap_commutes x)
    have hgraph_mem :
        ∀ k : RosterEnvelope coordC A,
          (k, P.toFun k) ∈
            operationGraphClosure coordC coordD A B g := by
      intro k
      have hsubset :
          Set.range graphMap ⊆
            closure
              (graphMap ''
                Set.range
                  (SelectedRosterEnvelope.denseMap
                    (rosterCoordinate coordC A))) :=
        hgraphMap.range_subset_closure_image_dense
          (SelectedRosterEnvelope.denseRange_denseMap
            (rosterCoordinate coordC A))
      change
        (k, P.toFun k) ∈
          closure
            (Set.range
              (fun x : X =>
                (SelectedRosterEnvelope.denseMap
                    (rosterCoordinate coordC A) x,
                  SelectedRosterEnvelope.denseMap
                    (rosterCoordinate coordD B) (g x))))
      rw [← himage]
      exact hsubset ⟨k, rfl⟩
    intro k
    refine ⟨P.toFun k, hgraph_mem k, ?_⟩
    intro l hl
    exact (hgraph_subset hl).symm
  · intro hsingleton
    let Γ :=
      operationGraphClosure coordC coordD A B g
    letI : CompactSpace Γ :=
      isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    let first : Γ → RosterEnvelope coordC A :=
      fun z => z.1.1
    have hfirst_continuous : Continuous first :=
      continuous_fst.comp continuous_subtype_val
    have hfirst_surjective : Surjective first := by
      intro k
      rcases hsingleton k with ⟨l, hl, _⟩
      exact ⟨⟨(k, l), hl⟩, rfl⟩
    have hfirst_injective : Injective first := by
      intro z w hzw
      change z.1.1 = w.1.1 at hzw
      have hw :
          (z.1.1, w.1.2) ∈
            operationGraphClosure coordC coordD A B g := by
        rw [hzw]
        exact w.2
      have hsecond :
          z.1.2 = w.1.2 :=
        (hsingleton z.1.1).unique z.2 hw
      apply Subtype.ext
      exact Prod.ext hzw hsecond
    have hfirst_homeomorph : IsHomeomorph first :=
      (isHomeomorph_iff_continuous_bijective).2
        ⟨hfirst_continuous, hfirst_injective, hfirst_surjective⟩
    let e : Γ ≃ₜ RosterEnvelope coordC A :=
      hfirst_homeomorph.homeomorph first
    let op :
        RosterEnvelope coordC A →
          RosterEnvelope coordD B :=
      fun k => (e.symm k).1.2
    refine ⟨{
      toFun := op
      continuous_toFun :=
        (continuous_snd.comp continuous_subtype_val).comp
          e.continuous_invFun
      denseMap_commutes := ?_
    }⟩
    intro x
    let rawPoint : Γ :=
      ⟨(SelectedRosterEnvelope.denseMap
          (rosterCoordinate coordC A) x,
        SelectedRosterEnvelope.denseMap
          (rosterCoordinate coordD B) (g x)),
        subset_closure ⟨x, rfl⟩⟩
    have hinverse :
        e.symm
            (SelectedRosterEnvelope.denseMap
              (rosterCoordinate coordC A) x) =
          rawPoint := by
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    exact congrArg (fun z : Γ => z.1.2) hinverse

end RosterEnvelopeRefinement
end VerificationKernel.Mechanics.Topology
