import VerificationKernel.Mechanics.Topology.SelectedRosterEnvelope

/-!
# Roster-envelope refinement

F4 Unit 2, generic compact-target layer.  Two rosters are literal subsets of
one master heterogeneous coordinate family.  Unit 1 then supplies the
canonical fine-to-coarse continuous surjection; no quotient presentation and
no topology on the raw carrier are introduced.

This file also isolates the total-operation extension criterion used by the
bounded complete-future-law specialization.  Partial operations, cozero
domains, frames, packets, and parameterized data belong to later units.
-/

noncomputable section

open Function Set Topology

universe uX uY uJ uK uT

namespace VerificationKernel.Mechanics.Topology

/-- Restrict one master coordinate family to a literal set of labels. -/
def rosterCoordinate
    {X : Type uX}
    {J : Type uJ}
    {K : J → Type uK}
    (coord : (j : J) → X → K j)
    (A : Set J)
    (a : A) :
    X → K a.1 :=
  coord a.1

/-- The Unit 1 envelope of a literal subroster. -/
abbrev RosterEnvelope
    {X : Type uX}
    {J : Type uJ}
    {K : J → Type uK}
    [∀ j, TopologicalSpace (K j)]
    (coord : (j : J) → X → K j)
    (A : Set J) :=
  SelectedRosterEnvelope (rosterCoordinate coord A)

/-- The type of canonical comparison maps from a finer roster envelope to a
coarser roster envelope. -/
abbrev RosterEnvelopeRefinement
    {X : Type uX}
    {J : Type uJ}
    {K : J → Type uK}
    [∀ j, TopologicalSpace (K j)]
    (coord : (j : J) → X → K j)
    (A B : Set J) :=
  RosterEnvelope coord B → RosterEnvelope coord A

namespace RosterEnvelopeRefinement

variable
    {X : Type uX}
    {J : Type uJ}
    {K : J → Type uK}
    [∀ j, TopologicalSpace (K j)]
    [∀ j, CompactSpace (K j)]
    [∀ j, T2Space (K j)]
    (coord : (j : J) → X → K j)

/-- A finer roster envelope, with its dense raw map and the retained old
projections, is a compact representation of every literal subroster. -/
def restrictionRepresentation
    {A B : Set J}
    (hAB : A ⊆ B) :
    SelectedRosterEnvelope.CompactRepresentation
      (rosterCoordinate coord A)
      (RosterEnvelope coord B) where
  eta :=
    SelectedRosterEnvelope.denseMap (rosterCoordinate coord B)
  dense_eta :=
    SelectedRosterEnvelope.denseRange_denseMap
      (rosterCoordinate coord B)
  extension := fun a =>
    SelectedRosterEnvelope.projection
      (rosterCoordinate coord B)
      ⟨a.1, hAB a.2⟩
  continuous_extension := fun a =>
    SelectedRosterEnvelope.continuous_projection
      (rosterCoordinate coord B)
      ⟨a.1, hAB a.2⟩
  extension_eta := by
    intro a x
    rfl

/-- Canonical product restriction
`K_B → K_A`, obtained directly from Unit 1 terminality. -/
def restriction
    {A B : Set J}
    (hAB : A ⊆ B) :
    RosterEnvelopeRefinement coord A B :=
  SelectedRosterEnvelope.terminalMap
    (rosterCoordinate coord A)
    (restrictionRepresentation coord hAB)

@[simp]
theorem restriction_apply
    {A B : Set J}
    (hAB : A ⊆ B)
    (p : RosterEnvelope coord B)
    (a : A) :
    (restriction coord hAB p :
      (a : A) → K a.1) a =
        (p : (b : B) → K b.1) ⟨a.1, hAB a.2⟩ :=
  rfl

theorem continuous_restriction
    {A B : Set J}
    (hAB : A ⊆ B) :
    Continuous (restriction coord hAB) :=
  SelectedRosterEnvelope.continuous_terminalMap
    (rosterCoordinate coord A)
    (restrictionRepresentation coord hAB)

theorem restriction_surjective
    {A B : Set J}
    (hAB : A ⊆ B) :
    Surjective (restriction coord hAB) :=
  SelectedRosterEnvelope.terminalMap_surjective
    (rosterCoordinate coord A)
    (restrictionRepresentation coord hAB)

@[simp]
theorem restriction_denseMap
    {A B : Set J}
    (hAB : A ⊆ B)
    (x : X) :
    restriction coord hAB
        (SelectedRosterEnvelope.denseMap
          (rosterCoordinate coord B) x) =
      SelectedRosterEnvelope.denseMap
        (rosterCoordinate coord A) x :=
  SelectedRosterEnvelope.terminalMap_eta
    (rosterCoordinate coord A)
    (restrictionRepresentation coord hAB)
    x

/-- Identity roster restriction is the identity map. -/
theorem restriction_id
    (A : Set J) :
    restriction coord (fun _ h => h : A ⊆ A) = id := by
  funext p
  apply Subtype.ext
  funext a
  change
    (p : (a : A) → K a.1) ⟨a.1, a.2⟩ =
      (p : (a : A) → K a.1) a
  congr

/-- Literal roster restriction is contravariantly functorial. -/
theorem restriction_comp
    {A B C : Set J}
    (hAB : A ⊆ B)
    (hBC : B ⊆ C) :
    restriction coord (fun j hj => hBC (hAB hj) : A ⊆ C) =
      restriction coord hAB ∘ restriction coord hBC := by
  funext p
  apply Subtype.ext
  funext a
  rfl

/-- A raw function together with a continuous extension over one selected
roster envelope. -/
structure EnvelopeExtension
    (A : Set J)
    {T : Type uT}
    [TopologicalSpace T]
    (f : X → T) where
  toFun : RosterEnvelope coord A → T
  continuous_toFun : Continuous toFun
  denseMap_commutes :
    ∀ x,
      toFun
          (SelectedRosterEnvelope.denseMap
            (rosterCoordinate coord A) x) =
        f x

/-- Exactly the genuinely added coordinates admit continuous extensions over
the old envelope.  Retained coordinates already have their canonical
projections. -/
def AddedCoordinatesExtend
    {A B : Set J}
    (hAB : A ⊆ B) : Prop :=
  ∀ j, j ∈ B → j ∉ A →
    Nonempty (EnvelopeExtension coord A (coord j))

theorem extension_comp_restriction
    {A B : Set J}
    (hAB : A ⊆ B)
    {j : J}
    (hjB : j ∈ B)
    (E : EnvelopeExtension coord A (coord j)) :
    E.toFun ∘ restriction coord hAB =
      SelectedRosterEnvelope.projection
        (rosterCoordinate coord B) ⟨j, hjB⟩ := by
  apply
    (SelectedRosterEnvelope.denseRange_denseMap
      (rosterCoordinate coord B)).equalizer
  · exact E.continuous_toFun.comp (continuous_restriction coord hAB)
  · exact
      SelectedRosterEnvelope.continuous_projection
        (rosterCoordinate coord B) ⟨j, hjB⟩
  · funext x
    change
      E.toFun
          (restriction coord hAB
            (SelectedRosterEnvelope.denseMap
              (rosterCoordinate coord B) x)) =
        coord j x
    rw [restriction_denseMap]
    exact E.denseMap_commutes x

/-- Exact compactification-redundancy criterion.  Shared coordinates extend
canonically, so it is necessary and sufficient to extend every coordinate in
`B \\ A`. -/
theorem restriction_homeomorph_iff_added_coordinates_extend
    {A B : Set J}
    (hAB : A ⊆ B) :
    IsHomeomorph (restriction coord hAB) ↔
      AddedCoordinatesExtend coord hAB := by
  constructor
  · intro hhomeo j hjB _hjA
    let e :
        RosterEnvelope coord B ≃ₜ RosterEnvelope coord A :=
      hhomeo.homeomorph (restriction coord hAB)
    refine ⟨{
      toFun := fun q =>
        SelectedRosterEnvelope.projection
          (rosterCoordinate coord B) ⟨j, hjB⟩ (e.symm q)
      continuous_toFun :=
        (SelectedRosterEnvelope.continuous_projection
          (rosterCoordinate coord B) ⟨j, hjB⟩).comp
            e.continuous_invFun
      denseMap_commutes := ?_
    }⟩
    intro x
    rw [← restriction_denseMap coord hAB x]
    change
      SelectedRosterEnvelope.projection
          (rosterCoordinate coord B) ⟨j, hjB⟩
          (e.symm
            (e
              (SelectedRosterEnvelope.denseMap
                (rosterCoordinate coord B) x))) =
        coord j x
    rw [e.symm_apply_apply]
    rfl
  · intro hExt
    apply
      (SelectedRosterEnvelope.terminalMap_isHomeomorph_iff_separates
        (rosterCoordinate coord A)
        (restrictionRepresentation coord hAB)).2
    intro p q hOld
    have hrestriction :
        restriction coord hAB p = restriction coord hAB q := by
      apply Subtype.ext
      funext a
      exact hOld a
    apply Subtype.ext
    funext b
    by_cases hbA : b.1 ∈ A
    · have hb : (⟨b.1, hAB hbA⟩ : B) = b := by
        apply Subtype.ext
        rfl
      have h :=
        congrArg
          (fun r : RosterEnvelope coord A =>
            (r : (a : A) → K a.1) ⟨b.1, hbA⟩)
          hrestriction
      change
        (p : (b : B) → K b.1) ⟨b.1, hAB hbA⟩ =
          (q : (b : B) → K b.1) ⟨b.1, hAB hbA⟩ at h
      simpa only [hb] using h
    · let E : EnvelopeExtension coord A (coord b.1) :=
        Classical.choice (hExt b.1 b.2 hbA)
      have hE :=
        extension_comp_restriction coord hAB b.2 E
      calc
        (p : (b : B) → K b.1) b =
            E.toFun (restriction coord hAB p) := by
              symm
              exact congrFun hE p
        _ = E.toFun (restriction coord hAB q) :=
          congrArg E.toFun hrestriction
        _ = (q : (b : B) → K b.1) b := congrFun hE q

/-- Equality of all coordinates in a selected raw roster. -/
def SameRosterProfile
    (A : Set J)
    (x y : X) : Prop :=
  ∀ a : A, coord a.1 x = coord a.1 y

theorem sameRosterProfile_mono
    {A B : Set J}
    (hAB : A ⊆ B)
    {x y : X} :
    SameRosterProfile coord B x y →
      SameRosterProfile coord A x y := by
  intro h a
  exact h ⟨a.1, hAB a.2⟩

/-- A homeomorphic compact-envelope refinement cannot split any actual raw
fiber.  The converse is intentionally not asserted. -/
theorem sameRosterProfile_iff_of_restriction_isHomeomorph
    {A B : Set J}
    (hAB : A ⊆ B)
    (hhomeo : IsHomeomorph (restriction coord hAB))
    (x y : X) :
    SameRosterProfile coord B x y ↔
      SameRosterProfile coord A x y := by
  constructor
  · exact sameRosterProfile_mono coord hAB
  · intro hA
    have hcoarse :
        SelectedRosterEnvelope.denseMap
            (rosterCoordinate coord A) x =
          SelectedRosterEnvelope.denseMap
            (rosterCoordinate coord A) y := by
      apply Subtype.ext
      funext a
      exact hA a
    have hfine :
        SelectedRosterEnvelope.denseMap
            (rosterCoordinate coord B) x =
          SelectedRosterEnvelope.denseMap
            (rosterCoordinate coord B) y := by
      apply hhomeo.injective
      simpa only [restriction_denseMap] using hcoarse
    exact
      (SelectedRosterEnvelope.denseMap_eq_iff
        (rosterCoordinate coord B) x y).1 hfine

/-! ## Realized-image restriction and the boundary-only distinction -/

/-- The realized image inside one selected compact envelope, retaining its
subspace topology rather than only its raw fiber set. -/
abbrev RealizedRosterImage
    (A : Set J) :=
  Set.range
    (SelectedRosterEnvelope.denseMap
      (rosterCoordinate coord A))

/-- Restriction on realized images. -/
def realizedRestriction
    {A B : Set J}
    (hAB : A ⊆ B) :
    RealizedRosterImage coord B →
      RealizedRosterImage coord A := by
  intro p
  refine ⟨restriction coord hAB p.1, ?_⟩
  rcases p.2 with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  calc
    SelectedRosterEnvelope.denseMap
        (rosterCoordinate coord A) x =
        restriction coord hAB
          (SelectedRosterEnvelope.denseMap
            (rosterCoordinate coord B) x) :=
      (restriction_denseMap coord hAB x).symm
    _ = restriction coord hAB p.1 :=
      congrArg (restriction coord hAB) hx

theorem continuous_realizedRestriction
    {A B : Set J}
    (hAB : A ⊆ B) :
    Continuous (realizedRestriction coord hAB) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.2
  change
    Continuous
      (restriction coord hAB ∘
        (fun p : RealizedRosterImage coord B => p.1))
  exact
    (continuous_restriction coord hAB).comp
      continuous_subtype_val

theorem realizedRestriction_surjective
    {A B : Set J}
    (hAB : A ⊆ B) :
    Surjective (realizedRestriction coord hAB) := by
  rintro ⟨q, x, rfl⟩
  refine
    ⟨⟨SelectedRosterEnvelope.denseMap
          (rosterCoordinate coord B) x,
        ⟨x, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  change
    restriction coord hAB
        (SelectedRosterEnvelope.denseMap
          (rosterCoordinate coord B) x) =
      SelectedRosterEnvelope.denseMap
        (rosterCoordinate coord A) x
  exact restriction_denseMap coord hAB x

/-- On realized images, injectivity is exactly equality of the old and new
raw-profile relations.  It is only a point-set statement; it does not assert
that the realized subspace topologies agree. -/
theorem realizedRestriction_injective_iff_same_raw_fibers
    {A B : Set J}
    (hAB : A ⊆ B) :
    Injective (realizedRestriction coord hAB) ↔
      ∀ x y,
        SameRosterProfile coord A x y ↔
          SameRosterProfile coord B x y := by
  constructor
  · intro hinjective x y
    constructor
    · intro hA
      have hcoarse :
          SelectedRosterEnvelope.denseMap
              (rosterCoordinate coord A) x =
            SelectedRosterEnvelope.denseMap
              (rosterCoordinate coord A) y := by
        exact
          (SelectedRosterEnvelope.denseMap_eq_iff
            (rosterCoordinate coord A) x y).2 hA
      have himage :
          realizedRestriction coord hAB
              ⟨SelectedRosterEnvelope.denseMap
                  (rosterCoordinate coord B) x,
                ⟨x, rfl⟩⟩ =
            realizedRestriction coord hAB
              ⟨SelectedRosterEnvelope.denseMap
                  (rosterCoordinate coord B) y,
                ⟨y, rfl⟩⟩ := by
        apply Subtype.ext
        simpa only [realizedRestriction, restriction_denseMap] using hcoarse
      have hfine := congrArg Subtype.val (hinjective himage)
      exact
        (SelectedRosterEnvelope.denseMap_eq_iff
          (rosterCoordinate coord B) x y).1 hfine
    · exact sameRosterProfile_mono coord hAB
  · intro hprofiles p q hpq
    rcases p with ⟨p, x, rfl⟩
    rcases q with ⟨q, y, rfl⟩
    have hcoarse :
        SelectedRosterEnvelope.denseMap
            (rosterCoordinate coord A) x =
          SelectedRosterEnvelope.denseMap
            (rosterCoordinate coord A) y := by
      have hval := congrArg Subtype.val hpq
      change
        restriction coord hAB
            (SelectedRosterEnvelope.denseMap
              (rosterCoordinate coord B) x) =
          restriction coord hAB
            (SelectedRosterEnvelope.denseMap
              (rosterCoordinate coord B) y) at hval
      simpa only [restriction_denseMap] using hval
    have hA :
        SameRosterProfile coord A x y :=
      (SelectedRosterEnvelope.denseMap_eq_iff
        (rosterCoordinate coord A) x y).1 hcoarse
    have hB :
        SameRosterProfile coord B x y :=
      (hprofiles x y).1 hA
    apply Subtype.ext
    exact
      (SelectedRosterEnvelope.denseMap_eq_iff
        (rosterCoordinate coord B) x y).2 hB

/-- A pure boundary refinement preserves the realized subspace exactly while
the full compact-envelope restriction remains nonhomeomorphic. -/
def PureBoundaryRefinement
    {A B : Set J}
    (hAB : A ⊆ B) : Prop :=
  IsHomeomorph (realizedRestriction coord hAB) ∧
    ¬ IsHomeomorph (restriction coord hAB)

/-! ## Total deterministic operation extension -/

/-- A continuous extension of one total raw operation between two selected
roster envelopes. -/
structure EnvelopeOperation
    {Jc : Type uJ}
    {Jd : Type uJ}
    {Kc : Jc → Type uK}
    {Kd : Jd → Type uK}
    [∀ j, TopologicalSpace (Kc j)]
    [∀ j, TopologicalSpace (Kd j)]
    (coordC : (j : Jc) → X → Kc j)
    (coordD : (j : Jd) → Y → Kd j)
    (A : Set Jc)
    (B : Set Jd)
    (g : X → Y) where
  toFun : RosterEnvelope coordC A → RosterEnvelope coordD B
  continuous_toFun : Continuous toFun
  denseMap_commutes :
    ∀ x,
      toFun
          (SelectedRosterEnvelope.denseMap
            (rosterCoordinate coordC A) x) =
        SelectedRosterEnvelope.denseMap
          (rosterCoordinate coordD B) (g x)

variable
    {Jc Jd Je : Type uJ}
    {Kc : Jc → Type uK}
    {Kd : Jd → Type uK}
    {Ke : Je → Type uK}
    [∀ j, TopologicalSpace (Kc j)]
    [∀ j, CompactSpace (Kc j)]
    [∀ j, T2Space (Kc j)]
    [∀ j, TopologicalSpace (Kd j)]
    [∀ j, CompactSpace (Kd j)]
    [∀ j, T2Space (Kd j)]
    [∀ j, TopologicalSpace (Ke j)]
    [∀ j, CompactSpace (Ke j)]
    [∀ j, T2Space (Ke j)]
    {coordC : (j : Jc) → X → Kc j}
    {coordD : (j : Jd) → Y → Kd j}

/-- Every selected target-coordinate pullback extends continuously over the
source envelope. -/
def TargetPullbacksExtend
    (A : Set Jc)
    (B : Set Jd)
    (g : X → Y) : Prop :=
  ∀ b : B,
    Nonempty
      (EnvelopeExtension coordC A
        (fun x => coordD b.1 (g x)))

theorem envelopeOperation_unique
    {A : Set Jc}
    {B : Set Jd}
    {g : X → Y}
    (P Q : EnvelopeOperation coordC coordD A B g) :
    P.toFun = Q.toFun := by
  apply
    (SelectedRosterEnvelope.denseRange_denseMap
      (rosterCoordinate coordC A)).equalizer
  · exact P.continuous_toFun
  · exact Q.continuous_toFun
  · funext x
    change
      P.toFun
          (SelectedRosterEnvelope.denseMap
            (rosterCoordinate coordC A) x) =
        Q.toFun
          (SelectedRosterEnvelope.denseMap
            (rosterCoordinate coordC A) x)
    rw [P.denseMap_commutes, Q.denseMap_commutes]

/-- Total-operation extension exists exactly when every selected target
coordinate pullback extends. -/
theorem envelopeOperation_exists_iff_coordinatePullbacksExtend
    {A : Set Jc}
    {B : Set Jd}
    {g : X → Y} :
    Nonempty (EnvelopeOperation coordC coordD A B g) ↔
      TargetPullbacksExtend
        (coordC := coordC) (coordD := coordD) A B g := by
  constructor
  · rintro ⟨P⟩ b
    refine ⟨{
      toFun := fun p =>
        SelectedRosterEnvelope.projection
          (rosterCoordinate coordD B) b (P.toFun p)
      continuous_toFun :=
        (SelectedRosterEnvelope.continuous_projection
          (rosterCoordinate coordD B) b).comp
            P.continuous_toFun
      denseMap_commutes := ?_
    }⟩
    intro x
    rw [P.denseMap_commutes]
    rfl
  · intro hExt
    let E :
        (b : B) →
          EnvelopeExtension coordC A
            (fun x => coordD b.1 (g x)) :=
      fun b => Classical.choice (hExt b)
    let joint :
        RosterEnvelope coordC A →
          (b : B) → Kd b.1 :=
      fun p b => (E b).toFun p
    have hjoint : Continuous joint := by
      exact continuous_pi (fun b => (E b).continuous_toFun)
    have hjoint_mem :
        ∀ p,
          joint p ∈
            closure
              (Set.range
                (selectedRosterEvaluation
                  (rosterCoordinate coordD B))) := by
      intro p
      have hsubset :
          Set.range joint ⊆
            closure
              (joint ''
                Set.range
                  (SelectedRosterEnvelope.denseMap
                    (rosterCoordinate coordC A))) :=
        hjoint.range_subset_closure_image_dense
          (SelectedRosterEnvelope.denseRange_denseMap
            (rosterCoordinate coordC A))
      have himage :
          joint ''
              Set.range
                (SelectedRosterEnvelope.denseMap
                  (rosterCoordinate coordC A)) =
            Set.range
              (fun x : X =>
                selectedRosterEvaluation
                  (rosterCoordinate coordD B) (g x)) := by
        ext z
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          refine ⟨x, ?_⟩
          funext b
          exact (E b).denseMap_commutes x |>.symm
        · rintro ⟨x, rfl⟩
          refine
            ⟨SelectedRosterEnvelope.denseMap
                (rosterCoordinate coordC A) x,
              ⟨x, rfl⟩, ?_⟩
          funext b
          exact (E b).denseMap_commutes x
      have hraw :
          Set.range
              (fun x : X =>
                selectedRosterEvaluation
                  (rosterCoordinate coordD B) (g x)) ⊆
            Set.range
              (selectedRosterEvaluation
                (rosterCoordinate coordD B)) := by
        rintro _ ⟨x, rfl⟩
        exact ⟨g x, rfl⟩
      apply closure_mono hraw
      rw [← himage]
      exact hsubset ⟨p, rfl⟩
    let op :
        RosterEnvelope coordC A →
          RosterEnvelope coordD B :=
      fun p => ⟨joint p, hjoint_mem p⟩
    refine ⟨{
      toFun := op
      continuous_toFun := hjoint.subtype_mk hjoint_mem
      denseMap_commutes := ?_
    }⟩
    intro x
    apply Subtype.ext
    funext b
    exact (E b).denseMap_commutes x

/-- Identity raw operations extend by the identity map. -/
def EnvelopeOperation.id
    {A : Set Jc} :
    EnvelopeOperation coordC coordC A A id where
  toFun := fun p => p
  continuous_toFun := continuous_id
  denseMap_commutes := fun _ => rfl

/-- Continuous envelope operations compose with their raw operations. -/
def EnvelopeOperation.comp
    {Z : Type uY}
    {coordE : (j : Je) → Z → Ke j}
    {A : Set Jc}
    {B : Set Jd}
    {C : Set Je}
    {g : X → Y}
    {h : Y → Z}
    (Q : EnvelopeOperation coordD coordE B C h)
    (P : EnvelopeOperation coordC coordD A B g) :
    EnvelopeOperation coordC coordE A C (h ∘ g) where
  toFun := Q.toFun ∘ P.toFun
  continuous_toFun :=
    Q.continuous_toFun.comp P.continuous_toFun
  denseMap_commutes := by
    intro x
    rw [Function.comp_apply, P.denseMap_commutes,
      Q.denseMap_commutes]
    rfl

end RosterEnvelopeRefinement

end VerificationKernel.Mechanics.Topology
