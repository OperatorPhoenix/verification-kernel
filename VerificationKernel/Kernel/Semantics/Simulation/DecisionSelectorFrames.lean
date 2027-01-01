import VerificationKernel.Kernel.Semantics.DeterministicFutures
import VerificationKernel.Kernel.Semantics.Factorization
import VerificationKernel.Kernel.Semantics.Simulation.QuotientFirstMaxCycle
import VerificationKernel.Kernel.Semantics.Simulation.ModeSystem
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Decision selectors and frame vs. future-congruence separation

Characterizations of `firstMax` as a mode selector (`firstMax_eq_some_iff_beats`), the predicate
bridge `NormalizedSetDecision.FirstMax`, and explicit witnesses showing that mode frames and
future-equivalence classes cross in both directions.
-/

namespace VerificationKernel.Mechanics.Recovered

section DecisionSelector

variable {ι K : Type*} [LinearOrder ι] [LinearOrder K]

/-- Characterization of `firstMax` by membership, maximal score, and lowest-index tie rule. -/
theorem firstMax_eq_some_iff {σ : ι → K} {L : Finset ι} {a : ι} :
    firstMax σ L = some a ↔ a ∈ L ∧ (∀ b ∈ L, σ b ≤ σ a) ∧ ∀ b ∈ L, σ b = σ a → a ≤ b := by
  refine ⟨firstMax_spec, fun ⟨ha, hmax, htie⟩ => ?_⟩
  have hne : L.Nonempty := ⟨a, ha⟩
  have hsup : L.sup' hne σ = σ a := le_antisymm (Finset.sup'_le hne σ hmax) (L.le_sup' σ ha)
  unfold firstMax
  rw [dif_pos hne, Option.some.injEq]
  refine le_antisymm (Finset.min'_le _ a (Finset.mem_filter.2 ⟨ha, hsup.symm⟩)) ?_
  obtain ⟨hmL, hmσ⟩ := Finset.mem_filter.1 (Finset.min'_mem _ (maxTies_nonempty σ hne))
  exact htie _ hmL (hmσ.trans hsup)

/-- **The decision regions are frames of the observation**: `firstMax σ L = some a` iff `a ∈ L`,
no rival exceeds `σ a`, and every earlier rival scores strictly below `σ a`. -/
theorem firstMax_eq_some_iff_beats {σ : ι → K} {L : Finset ι} {a : ι} :
    firstMax σ L = some a ↔ a ∈ L ∧ (∀ b ∈ L, σ b ≤ σ a) ∧ ∀ b ∈ L, b < a → σ b < σ a := by
  rw [firstMax_eq_some_iff]
  refine ⟨fun ⟨ha, hmax, htie⟩ => ⟨ha, hmax, fun b hb hlt =>
      lt_of_le_of_ne (hmax b hb) fun heq => absurd (htie b hb heq) (not_le.2 hlt)⟩,
    fun ⟨ha, hmax, hstrict⟩ => ⟨ha, hmax, fun b hb heq =>
      by_contra fun hle => ne_of_lt (hstrict b hb (not_le.1 hle)) heq⟩⟩

namespace NormalizedSetDecision

variable {J : Type*}

def Maximizes (f : J → ℝ) (j : J) : Prop := ∀ k, f k ≤ f j

def FirstMax [LinearOrder J] (f : J → ℝ) (j : J) : Prop :=
  Maximizes f j ∧ ∀ k, k < j → f k < f j

/-- Lower bounds on pairwise gaps—strictly positive for earlier rivals and nonnegative for later
rivals—certify `FirstMax`. -/
theorem first_max_of_gap_bounds [LinearOrder J] (f lower : J → ℝ) (j : J)
    (bounds : ∀ k, lower k ≤ f j-f k)
    (earlier : ∀ k < j, 0 < lower k) (later : ∀ k, j < k → 0 ≤ lower k) :
    FirstMax f j := by
  refine ⟨fun k => ?_, fun k hk => by have := (earlier k hk).trans_le (bounds k); linarith⟩
  rcases lt_trichotomy k j with h | rfl | h
  · have := (earlier k h).trans_le (bounds k); linarith
  · exact le_rfl
  · have := (later k h).trans (bounds k); linarith

/-- Equivalence between the functional `firstMax` on `L` and the predicate `FirstMax` on the
subtype `L`. -/
theorem firstMax_eq_some_iff_roster [LinearOrder J] (σ : J → ℝ) (L : Finset J) {a : J}
    (ha : a ∈ L) : firstMax σ L = some a ↔ FirstMax (fun k : L => σ k) ⟨a, ha⟩ := by
  rw [firstMax_eq_some_iff_beats]
  exact ⟨fun ⟨_, hmax, hearly⟩ => ⟨fun k => hmax k k.2, fun k hk => hearly k k.2 hk⟩,
    fun ⟨hmax, hearly⟩ => ⟨ha, fun b hb => hmax ⟨b, hb⟩, fun b hb hlt => hearly ⟨b, hb⟩ hlt⟩⟩

end NormalizedSetDecision

/-- **The output decision is a selector**: a mode system with `firstMax` as selector applies the
selected decision's map throughout its decision region. -/
theorem decision_region_next {P E : Type*} (score : P → ι → K) (L : Finset ι)
    (step : Option ι → P → E → P) {a : ι} {o : P} (ha : a ∈ L)
    (hmax : ∀ b ∈ L, score o b ≤ score o a) (hearly : ∀ b ∈ L, b < a → score o b < score o a)
    (e : E) :
    (ModeSystem.mk (fun p => firstMax (score p) L) step).next o e = step (some a) o e := by
  show step (firstMax (score o) L) o e = step (some a) o e
  rw [firstMax_eq_some_iff_beats.2 ⟨ha, hmax, hearly⟩]

end DecisionSelector

section FramesRefine

open VerificationKernel.Mechanics.Core

/-- Two-state witness doctrine: one color, one generator, trivial live step, no exclusion. -/
abbrev modeWitnessDoctrine : OutcomeDoctrine.{0} where
  Color := Unit
  Generator := fun _ => Unit
  LiveTag := fun _ => Unit
  target := fun _ _ => ()
  LiveLabel := fun _ _ => Unit
  NonliveTag := fun _ => Empty
  NonlivePayload := fun _ _ => Empty
  hasExclusion := fun _ => false

/-- Every generator of the witness is admitted. -/
abbrev modeWitnessRoster : GeneratorRoster modeWitnessDoctrine where
  Admitted := fun _ => True

/-- One observation name with one value. -/
abbrev modeWitnessObservation : ObservationDoctrine.{0, 0} modeWitnessDoctrine where
  Name := fun _ => Unit
  Value := fun _ => Unit

/-- Two-state witness system: constant observation and identity step. -/
abbrev modeWitnessSystem :
    DeterministicSystem.{0, 0, 0} modeWitnessDoctrine modeWitnessRoster modeWitnessObservation where
  State := fun _ => Bool
  observe := fun _ _ => ()
  evaluate := fun _ x => .live () () x

/-- **Frames refine future equivalence strictly**: future-equivalent states may occupy distinct
modes. -/
theorem futureEquivalent_not_mode_eq :
    ∃ (X : DeterministicSystem.{0, 0, 0} modeWitnessDoctrine modeWitnessRoster modeWitnessObservation)
      (selector : X.State () → Bool) (x y : X.State ()),
      X.FutureEquivalent () x y ∧ selector x ≠ selector y := by
  refine ⟨modeWitnessSystem, id, true, false, ?_, by decide⟩
  apply DeterministicSystem.soundCongruence_le_futureEquivalent (R := fun _ _ _ => True)
  · exact
      { refl := fun _ _ => trivial, symm := fun _ _ _ _ => trivial,
        trans := fun _ _ _ _ _ _ => trivial,
        stable := by intro _ _ _ _ _; exact OutcomeDoctrine.Outcome.Rel.live _ _ trivial,
        observes := fun _ _ => rfl }
  · trivial

/-- **A frame does not factor through the future class** when future-equivalent states have
distinct modes. -/
theorem selector_no_factor_of_futureEquivalent {D : OutcomeDoctrine} {G : GeneratorRoster D}
    {O : ObservationDoctrine D} (X : DeterministicSystem D G O) {c : D.Color} {M : Type*}
    (selector : X.State c → M) {x y : X.State c} (hxy : X.FutureEquivalent c x y)
    (hne : selector x ≠ selector y) :
    ¬ ∃ F : Quot (X.FutureEquivalent c) → M, ∀ z, selector z = F (Quot.mk _ z) :=
  no_factor_of_witness (Quot.mk _) selector (Quot.sound hxy) hne

/-- **The future class does not factor through a frame** when two states in one mode differ on
present observations. -/
theorem futureClass_no_factor_of_frame {D : OutcomeDoctrine} {G : GeneratorRoster D}
    {O : ObservationDoctrine D} (X : DeterministicSystem D G O) {c : D.Color} {M : Type*}
    (selector : X.State c → M) {x y : X.State c} (hmode : selector x = selector y)
    (hobs : ¬ X.PresentEquivalent c x y) :
    ¬ ∃ F : M → Quot (X.FutureEquivalent c), ∀ z, Quot.mk _ z = F (selector z) := by
  refine no_factor_of_witness selector (Quot.mk _) hmode fun hq => hobs ?_
  have heqv : Equivalence (X.FutureEquivalent c) :=
    ⟨DeterministicSystem.futureEquivalent_refl c, DeterministicSystem.futureEquivalent_symm,
      DeterministicSystem.futureEquivalent_trans⟩
  exact ((heqv.eqvGen_iff).1 (Quot.eqvGen_exact hq)) 0

/-- Boolean observation doctrine for the two-way crossing witness. -/
abbrev crossWitnessObservation : ObservationDoctrine.{0, 0} modeWitnessDoctrine where
  Name := fun _ => Unit
  Value := fun _ => Bool

/-- Crossing witness: `Bool × Bool` observed via the second coordinate, with identity step. -/
abbrev crossWitnessSystem :
    DeterministicSystem.{0, 0, 0} modeWitnessDoctrine modeWitnessRoster crossWitnessObservation where
  State := fun _ => Bool × Bool
  observe := fun _ x => x.2
  evaluate := fun _ x => .live () () x

/-- **Frames and future classes cross in both directions**: neither factors through the other on
`crossWitnessSystem`. -/
theorem frames_classes_cross :
    (¬ ∃ F : Quot (crossWitnessSystem.FutureEquivalent ()) → Bool,
        ∀ z : Bool × Bool, z.1 = F (Quot.mk _ z)) ∧
      ¬ ∃ F : Bool → Quot (crossWitnessSystem.FutureEquivalent ()),
        ∀ z : Bool × Bool, Quot.mk _ z = F z.1 := by
  have hfe : crossWitnessSystem.FutureEquivalent () (true, false) (false, false) := by
    apply DeterministicSystem.soundCongruence_le_futureEquivalent
      (R := fun _ (x y : Bool × Bool) => x.2 = y.2)
    · exact
        { refl := fun _ _ => rfl, symm := fun _ _ _ h => h.symm,
          trans := fun _ _ _ _ h₁ h₂ => h₁.trans h₂,
          stable := by intro _ _ _ _ h; exact OutcomeDoctrine.Outcome.Rel.live _ _ h,
          observes := fun h _ => h }
    · rfl
  exact ⟨selector_no_factor_of_futureEquivalent crossWitnessSystem (fun z : Bool × Bool => z.1)
      hfe (by decide),
    futureClass_no_factor_of_frame crossWitnessSystem (fun z : Bool × Bool => z.1)
      (x := (true, true)) (y := (true, false)) rfl fun h => Bool.noConfusion (h ())⟩

end FramesRefine

end VerificationKernel.Mechanics.Recovered
