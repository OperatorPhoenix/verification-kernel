import VerificationKernel.Kernel.Algebra.Extrema
import VerificationKernel.Kernel.Decisions.Grain
import VerificationKernel.Kernel.Semantics.DeterministicFutures
import VerificationKernel.Kernel.Semantics.Simulation
import Mathlib.Topology.MetricSpace.Basic

/-!
# Required State

Distinguishing futures and boundary pairs determine which original distinctions a summary must retain.
-/

namespace VerificationKernel.Mechanics.Recovered.ApproximateInformation

/-- If an interface discards one switch on the whole declared face, every
scalar decoder through that interface pays the interaction left after the
retained read's contacts. This joins the information and interaction contracts;
it makes no claim about a different observer or about original reachability. -/
theorem ignored_switch_bridge_error {ι Q : Type*} [DecidableEq ι]
    (q : Finset ι → Q) (g retained width : Finset ι → ℝ) (bridge : Q → ℝ)
    (T : Finset ι) (i : ι) (hi : i ∈ T)
    (ignore : ∀ U ⊆ T.erase i, q (insert i U) = q U)
    (contact : ∀ U ⊆ T, |retained U-g U| ≤ width U) :
    ∃ U ⊆ T, max 0 (|Deciding.interaction retained T|-∑ V ∈ T.powerset, width V) /
      (2 : ℝ)^T.card ≤ |g U-bridge (q U)| := by
  have bound := DecidingComposition.lower_order_corner_error_of_contacts
    ({()} : Finset Unit) g retained width (fun _ U => bridge (q U)) T contact
    (by intro b hb; exact ⟨i, hi, fun U hU => congrArg bridge (ignore U hU)⟩)
  simpa using bound

/-- Equal summaries force one proposed bridge value. In any pseudometric
codomain one of the two errors is at least half the required separation.
Attaining this lower bound is not asserted for a general metric fiber. -/
theorem bridge_error_floor {X Q V : Type*} [PseudoMetricSpace V]
    (q : X → Q) (r : X → V) (bridge : Q → V) {x y : X} (same : q x = q y) :
    dist (r x) (r y)/2 ≤ max (dist (r x) (bridge (q x))) (dist (r y) (bridge (q y))) := by
  have triangle := dist_triangle (r x) (bridge (q x)) (r y)
  rw [dist_comm (bridge (q x)) (r y), same] at triangle
  have left := le_max_left (dist (r x) (bridge (q y))) (dist (r y) (bridge (q y)))
  have right := le_max_right (dist (r x) (bridge (q y))) (dist (r y) (bridge (q y)))
  rw [same]
  linarith

/-- For a finite scalar boundary, a total approximate bridge exists exactly
when each fiber's pairwise spread fits twice the allowance. On every attained
fiber the midpoint of its extrema is a witness. Empty boundaries are admitted.
This does not establish decision preservation or future closure. -/
theorem finite_scalar_bridge_iff {X Q : Type*} (q : X → Q) (r : X → ℝ)
    (boundary : Finset X) (ε : ℝ) :
    (∃ bridge : Q → ℝ, ∀ x ∈ boundary, |r x-bridge (q x)| ≤ ε) ↔
      ∀ x ∈ boundary, ∀ y ∈ boundary, q x = q y → |r x-r y| ≤ 2*ε := by
  classical
  constructor
  · rintro ⟨bridge, bound⟩ x hx y hy same
    have floor := bridge_error_floor q r bridge same
    simp only [Real.dist_eq] at floor
    have both := max_le (bound x hx) (bound y hy)
    linarith
  · intro spread
    have centers : ∀ k : Q, ∃ center : ℝ,
        ∀ x ∈ boundary, q x = k → |r x-center| ≤ ε := by
      intro k
      let fiber := boundary.filter (fun x => q x = k)
      by_cases nonempty : fiber.Nonempty
      · obtain ⟨lo, hlo, least⟩ := fiber.exists_min_image r nonempty
        obtain ⟨hi, hhi, greatest⟩ := fiber.exists_max_image r nonempty
        have lo_mem : lo ∈ boundary ∧ q lo = k := Finset.mem_filter.mp hlo
        have hi_mem : hi ∈ boundary ∧ q hi = k := Finset.mem_filter.mp hhi
        have diameter := spread hi hi_mem.1 lo lo_mem.1 (hi_mem.2.trans lo_mem.2.symm)
        have signed := le_abs_self (r hi-r lo)
        obtain ⟨center, bound⟩ := (GeneralLawExtrema.scalar_uniform_center_iff
          (fun x : {x // x ∈ fiber} => r x) ⟨lo,hlo⟩ ⟨hi,hhi⟩
          (fun x => least x x.property) (fun x => greatest x x.property) ε).2 (by
            dsimp; linarith)
        exact ⟨center, fun x hx same => bound ⟨x, Finset.mem_filter.mpr ⟨hx,same⟩⟩⟩
      · exact ⟨0, fun x hx same => (nonempty
          ⟨x, Finset.mem_filter.mpr ⟨hx,same⟩⟩).elim⟩
    choose bridge correct using centers
    exact ⟨bridge, fun x hx => correct (q x) x hx rfl⟩

end VerificationKernel.Mechanics.Recovered.ApproximateInformation

section

/-! Source deciding cells compose with the owned observation and future quotient laws. -/

namespace VerificationKernel.Mechanics.Recovered.DecidingComposition

open Finset Deciding
noncomputable section

section Cells
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : ι → Type*}

def differenceSet (x y : ∀ i, A i) : Finset ι := by
  classical
  exact univ.filter fun i => y i ≠ x i

omit [DecidableEq ι] [Fintype ι] in
/-- Every violating completion must differ on at least one retained factor. -/
theorem sufficient_iff_separates (f : (∀ i, A i) → ℝ) (x : ∀ i, A i)
    (S : Finset ι) (r : ℝ) :
    Sufficient f x S r ↔ ∀ y, f y ≤ r → ∃ i ∈ S, y i ≠ x i := by
  classical
  constructor
  · intro h y hy
    by_contra hn
    have he : Agrees S x y := by
      intro i hi
      by_contra hne
      exact hn ⟨i, hi, hne⟩
    exact (not_lt_of_ge hy) (h y he)
  · intro h y hy
    by_contra hn
    obtain ⟨i, hi, hne⟩ := h y (le_of_not_gt hn)
    exact hne (hy i hi)

theorem sufficient_iff_hits_differences (f : (∀ i, A i) → ℝ) (x : ∀ i, A i)
    (S : Finset ι) (r : ℝ) :
    Sufficient f x S r ↔ ∀ y, f y ≤ r → (S ∩ differenceSet x y).Nonempty := by
  classical
  rw [sufficient_iff_separates]
  simp only [Finset.Nonempty, mem_inter, differenceSet, mem_filter, mem_univ, true_and]

omit [DecidableEq ι] [Fintype ι] in
/-- The source observation contract is separate from a positive numerical margin. -/
theorem deciding_cell_observation {O : Type*} (obs : (∀ i, A i) → O)
    (f : (∀ i, A i) → ℝ) (x y : ∀ i, A i) (S : Finset ι) (r : ℝ)
    (hs : Sufficient f x S r) (hread : ∀ z, r < f z → obs z = obs x)
    (hy : Agrees S x y) : obs y = obs x := hread y (hs y hy)

omit [DecidableEq ι] [Fintype ι] in
/-- A cover whose retained factors are determined by q is observation-sound on every q-fiber. -/
theorem deciding_cover_fiber_sound {O Q : Type*} (obs : (∀ i, A i) → O)
    (q : (∀ i, A i) → Q) (keep : (∀ i, A i) → Finset ι)
    (margin : (∀ i, A i) → (∀ i, A i) → ℝ) (threshold : (∀ i, A i) → ℝ)
    (hs : ∀ x, Sufficient (margin x) x (keep x) (threshold x))
    (hread : ∀ x y, threshold x < margin x y → obs y = obs x)
    (hkeep : ∀ x y, q x = q y → Agrees (keep x) x y) :
    ∀ x y, q x = q y → obs x = obs y := by
  intro x y hq
  exact (deciding_cell_observation obs (margin x) x y (keep x) (threshold x)
    (hs x) (hread x) (hkeep x y hq)).symm

end Cells

section Programs
variable {X Q E O P : Type*}

/-- Reuse the owned lockstep theorem, retaining the present and all emitted observations. -/
theorem projection_fullTrace (C : Transducer X E O P) (R : Transducer Q E O P)
    (q : X → Q)
    (hstep : ∀ x e, q (C.step x e) = R.step (q x) e)
    (hout : ∀ x e, C.out x e = R.out (q x) e)
    (hobs : ∀ x, C.obs x = R.obs (q x)) (x : X) (w : List E) :
    C.fullTrace x w = R.fullTrace (q x) w := by
  have ht := lockstep_trace C R (fun _ => True) q id id id
    (fun _ _ _ => True.intro) (fun x e _ => hstep x e)
    (fun x e _ => hout x e) (fun x _ => hobs x) x w True.intro
  have ht' : C.trace x w = R.trace (q x) w := by simpa using ht
  exact Prod.ext (hobs x) ht'

/-- A stable sufficient description admits an actual transducer on its image coordinates.
Behavior outside the realized image is unspecified; every conclusion starts from q x. -/
theorem summary_transducer_exists [Nonempty Q] [Nonempty O] [Nonempty P]
    (C : Transducer X E O P) (q : X → Q)
    (hobs : ∀ x y, q x = q y → C.obs x = C.obs y)
    (hout : ∀ x y, q x = q y → ∀ e, C.out x e = C.out y e)
    (hstep : ∀ x y, q x = q y → ∀ e, q (C.step x e) = q (C.step y e)) :
    ∃ R : Transducer Q E O P,
      (∀ x e, q (C.step x e) = R.step (q x) e) ∧
      (∀ x e, C.out x e = R.out (q x) e) ∧
      (∀ x, C.obs x = R.obs (q x)) ∧
      ∀ x w, C.fullTrace x w = R.fullTrace (q x) w := by
  obtain ⟨obs, ho⟩ := (factors_iff_fiber_constant q C.obs).mpr hobs
  obtain ⟨out, hu⟩ := (responses_factor_iff q C.out).mpr hout
  obtain ⟨step, hs⟩ := (responses_factor_iff q (fun x e => q (C.step x e))).mpr hstep
  let R : Transducer Q E O P := ⟨step, out, obs⟩
  exact ⟨R, hs, hu, ho, projection_fullTrace C R q hs hu ho⟩

end Programs

section DecidingPrograms
variable {ι : Type*} {A : ι → Type*} {Q E O P : Type*}
  [Nonempty Q] [Nonempty O] [Nonempty P]

/-- Source-bound deciding coverage plus successor closure yields a complete observation program.
The margin contract protects both the current observation and the emitted-output function. -/
theorem deciding_cover_program (C : Transducer (∀ i, A i) E O P) (q : (∀ i, A i) → Q)
    (keep : (∀ i, A i) → Finset ι) (margin : (∀ i, A i) → (∀ i, A i) → ℝ)
    (threshold : (∀ i, A i) → ℝ)
    (hs : ∀ x, Sufficient (margin x) x (keep x) (threshold x))
    (hread : ∀ x y, threshold x < margin x y → (C.obs y, C.out y) = (C.obs x, C.out x))
    (hkeep : ∀ x y, q x = q y → Agrees (keep x) x y)
    (hstep : ∀ x y, q x = q y → ∀ e, q (C.step x e) = q (C.step y e)) :
    ∃ R : Transducer Q E O P,
      (∀ x e, q (C.step x e) = R.step (q x) e) ∧
      (∀ x e, C.out x e = R.out (q x) e) ∧
      (∀ x, C.obs x = R.obs (q x)) ∧
      ∀ x w, C.fullTrace x w = R.fullTrace (q x) w := by
  have hh := deciding_cover_fiber_sound (fun x => (C.obs x, C.out x)) q
    keep margin threshold hs hread hkeep
  exact summary_transducer_exists C q
    (fun x y h => congrArg Prod.fst (hh x y h))
    (fun x y h e => congrFun (congrArg Prod.snd (hh x y h)) e) hstep

end DecidingPrograms

section TypedFutures
open VerificationKernel.Mechanics.Core Core.DeterministicSystem
universe u v
variable {D : OutcomeDoctrine.{u}} {G : GeneratorRoster D}
  {O : ObservationDoctrine.{u, u} D} (X : DeterministicSystem D G O)
  {Q : D.Color → Type v}

/-- The existing typed future theorem consumes the observation proof and one-step closure.
Outcome.Rel retains terminal/refusal tags, payloads and successor relationships. -/
theorem summary_typed_future (q : (c : D.Color) → X.State c → Q c)
    (hobs : ∀ c x y, q c x = q c y → PresentEquivalent X c x y)
    (hstep : ∀ {c} (a : G.Generator c) {x y : X.State c}, q c x = q c y →
      OutcomeDoctrine.Outcome.Rel (fun c x y => q c x = q c y) (X.evaluate a x) (X.evaluate a y)) :
    ∀ c x y, q c x = q c y → FutureEquivalent X c x y := by
  apply soundCongruence_le_futureEquivalent
  exact {
    refl := fun _ _ => rfl
    symm := fun _ _ _ h => h.symm
    trans := fun _ _ _ _ h k => h.trans k
    observes := fun {c x y} h => hobs c x y h
    stable := hstep }

end TypedFutures
end
end VerificationKernel.Mechanics.Recovered.DecidingComposition

end

section

/-! Necessary retained distinctions, and finite future witnesses against insufficient summaries. -/

namespace VerificationKernel.Mechanics.Recovered.DecidingComposition
open Finset Deciding
noncomputable section

section Factors
variable {ι : Type*} [DecidableEq ι] {A : ι → Type*}

/-- Inclusion minimality, not a minimum-cardinality or runtime claim. -/
def MinimalSufficient (f : (∀ i, A i) → ℝ) (x : ∀ i, A i) (S : Finset ι) (r : ℝ) : Prop :=
  Sufficient f x S r ∧ ∀ T, T ⊂ S → ¬Sufficient f x T r

omit [DecidableEq ι] in
theorem not_sufficient_iff (f : (∀ i, A i) → ℝ) (x : ∀ i, A i) (S : Finset ι) (r : ℝ) :
    ¬Sufficient f x S r ↔ ∃ y, Agrees S x y ∧ f y ≤ r := by
  classical
  simp only [Sufficient, not_forall, not_lt, exists_prop]

theorem minimal_iff_erase (f : (∀ i, A i) → ℝ) (x : ∀ i, A i) (S : Finset ι) (r : ℝ) :
    MinimalSufficient f x S r ↔
      Sufficient f x S r ∧ ∀ i ∈ S, ¬Sufficient f x (S.erase i) r := by
  classical
  constructor
  · rintro ⟨hs, hm⟩
    exact ⟨hs, fun i hi => hm _ (erase_ssubset hi)⟩
  · rintro ⟨hs, he⟩
    refine ⟨hs, ?_⟩
    intro T hT ht
    obtain ⟨hTS, hne⟩ := Finset.ssubset_iff_subset_ne.mp hT
    have hex : ∃ i ∈ S, i ∉ T := by
      by_contra hn
      have hST : S ⊆ T := by
        intro i hi
        by_contra hni
        exact hn ⟨i, hi, hni⟩
      exact hne (Subset.antisymm hTS hST)
    obtain ⟨i, hi, hni⟩ := hex
    apply he i hi
    apply sufficient_mono f x (S := T) (T := S.erase i) _ ht
    intro j hj
    refine mem_erase.mpr ⟨?_, hTS hj⟩
    intro hji
    exact hni (hji ▸ hj)

/-- Each necessary factor has a violating completion agreeing on every other retained factor. -/
theorem minimal_iff_witnesses (f : (∀ i, A i) → ℝ) (x : ∀ i, A i) (S : Finset ι) (r : ℝ) :
    MinimalSufficient f x S r ↔
      Sufficient f x S r ∧ ∀ i ∈ S,
        ∃ y, Agrees (S.erase i) x y ∧ y i ≠ x i ∧ f y ≤ r := by
  classical
  rw [minimal_iff_erase]
  constructor
  · rintro ⟨hs, he⟩
    refine ⟨hs, ?_⟩
    intro i hi
    obtain ⟨y, hy, hb⟩ := (not_sufficient_iff f x (S.erase i) r).mp (he i hi)
    refine ⟨y, hy, ?_, hb⟩
    intro hsame
    have hall : Agrees S x y := by
      intro j hj
      by_cases hji : j = i
      · subst j
        exact hsame
      · exact hy j (mem_erase.mpr ⟨hji, hj⟩)
    exact (not_lt_of_ge hb) (hs y hall)
  · rintro ⟨hs, hw⟩
    refine ⟨hs, ?_⟩
    intro i hi
    obtain ⟨y, hy, _, hb⟩ := hw i hi
    exact (not_sufficient_iff f x (S.erase i) r).mpr ⟨y, hy, hb⟩

/-- The same paid witness constrains every alternative sufficient coordinate set. -/
theorem necessity_witness_hits_alternatives (f : (∀ i, A i) → ℝ) (x : ∀ i, A i)
    (S : Finset ι) (r : ℝ) (hm : MinimalSufficient f x S r) (i : ι) (hi : i ∈ S) :
    ∃ y, Agrees (S.erase i) x y ∧ y i ≠ x i ∧ f y ≤ r ∧
      ∀ T, Sufficient f x T r → ∃ j ∈ T, y j ≠ x j := by
  obtain ⟨y, hy, hne, hb⟩ := (minimal_iff_witnesses f x S r).mp hm |>.2 i hi
  refine ⟨y, hy, hne, hb, ?_⟩
  intro T hT
  exact (sufficient_iff_separates f x T r).mp hT y hb

/-- Observation necessity needs its own interpretation contract, in the reverse direction.
The proposed summary is determined solely by the remaining retained factors on this cell. -/
theorem necessity_witness_no_summary {Q O : Type*} (f : (∀ i, A i) → ℝ)
    (obs : (∀ i, A i) → O) (q : (∀ i, A i) → Q) (x : ∀ i, A i)
    (S : Finset ι) (r : ℝ) (hm : MinimalSufficient f x S r) (i : ι) (hi : i ∈ S)
    (hread : ∀ y, obs y = obs x → r < f y)
    (hkeep : ∀ y, Agrees (S.erase i) x y → q y = q x) :
    ¬∃ read : Q → O, ∀ y, obs y = read (q y) := by
  obtain ⟨y, hy, _, hb⟩ := (minimal_iff_witnesses f x S r).mp hm |>.2 i hi
  apply no_factor_of_witness q obs (hkeep y hy).symm
  intro ho
  exact (not_lt_of_ge hb) (hread y ho.symm)

end Factors

section Traces
variable {X Q K E O P : Type*}

theorem future_witness_no_program (C : Transducer X E O P) (q : X → Q)
    {x y : X} (w : List E) (hq : q x = q y)
    (hw : C.fullTrace x w ≠ C.fullTrace y w) :
    ¬∃ R : Transducer Q E O P, ∀ s u, C.fullTrace s u = R.fullTrace (q s) u := by
  have hn := no_factor_of_witness q (fun s => C.fullTrace s w) hq hw
  rintro ⟨R, hR⟩
  exact hn ⟨fun z => R.fullTrace z w, fun s => hR s w⟩

theorem future_witness_no_coarser_program (C : Transducer X E O P) (q : X → Q) (h : Q → K)
    {x y : X} (w : List E) (hq : q x = q y)
    (hw : C.fullTrace x w ≠ C.fullTrace y w) :
    ¬∃ R : Transducer K E O P, ∀ s u, C.fullTrace s u = R.fullTrace (h (q s)) u :=
  future_witness_no_program C (h ∘ q) w (congrArg h hq) hw

end Traces

section TypedFutures
open VerificationKernel.Mechanics.Core Core.DeterministicSystem
universe u v
variable {D : OutcomeDoctrine.{u}} {G : GeneratorRoster D}
  {O : ObservationDoctrine.{u, u} D} (X : DeterministicSystem D G O)

/-- Failure of the owned all-finite-horizon contract has a finite signature witness. -/
theorem not_future_iff_depth_witness (c : D.Color) (x y : X.State c) :
    ¬FutureEquivalent X c x y ↔
      ∃ n, depthSignature X n c x ≠ depthSignature X n c y := by
  classical
  simp only [FutureEquivalent, not_forall, finiteDepthKernel]

theorem typed_future_witness_no_summary {Q : Type v} (c : D.Color) (q : X.State c → Q)
    {x y : X.State c} (hq : q x = q y) (hf : ¬FutureEquivalent X c x y) :
    ∃ n, ¬∃ read : Q → Horizon D G O n c,
      ∀ s, depthSignature X n c s = read (q s) := by
  obtain ⟨n, hn⟩ := (not_future_iff_depth_witness X c x y).mp hf
  exact ⟨n, no_factor_of_witness q (depthSignature X n c) hq hn⟩

end TypedFutures
end
end VerificationKernel.Mechanics.Recovered.DecidingComposition

end

section

/-! Original-factor boundary pairs obtained by restoring the paid removal witnesses.
The constrained-domain version explicitly requires admission of the restored hybrid. -/

namespace VerificationKernel.Mechanics.Recovered.DecidingComposition
open Finset Deciding

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*}

/-- A complete predicate boundary, changing exactly one original coordinate. -/
structure OneFactorBoundary (f : (∀ i, A i) → ℝ) (i : ι) (r : ℝ)
    (z y : ∀ i, A i) : Prop where
  other : ∀ j, j ≠ i → z j = y j
  changed : z i ≠ y i
  positive : r < f z
  violating : f y ≤ r

theorem restored_agrees_elsewhere (S : Finset ι) (c y : ∀ i, A i) (i : ι)
    (hy : Agrees (S.erase i) c y) :
    ∀ j, j ≠ i → hybrid S c y j = y j := by
  intro j hji
  by_cases hj : j ∈ S
  · simpa [hybrid, hj] using (hy j (mem_erase.mpr ⟨hji, hj⟩)).symm
  · simp [hybrid, hj]

theorem boundary_of_restored_witness (f : (∀ i, A i) → ℝ) (c y : ∀ i, A i)
    (S : Finset ι) (i : ι) (r : ℝ) (hi : i ∈ S)
    (hy : Agrees (S.erase i) c y) (hne : y i ≠ c i)
    (hz : r < f (hybrid S c y)) (hb : f y ≤ r) :
    OneFactorBoundary f i r (hybrid S c y) y := by
  refine ⟨restored_agrees_elsewhere S c y i hy, ?_, hz, hb⟩
  simpa [hybrid, hi] using hne.symm

/-- No claim that the original c itself has a one-factor violating neighbor. -/
theorem minimal_has_restored_boundary (f : (∀ i, A i) → ℝ) (c : ∀ i, A i)
    (S : Finset ι) (r : ℝ) (hm : MinimalSufficient f c S r) (i : ι) (hi : i ∈ S) :
    ∃ y, Agrees (S.erase i) c y ∧
      Agrees S c (hybrid S c y) ∧ OneFactorBoundary f i r (hybrid S c y) y := by
  obtain ⟨y, hy, hne, hb⟩ := (minimal_iff_witnesses f c S r).mp hm |>.2 i hi
  exact ⟨y, hy, hybrid_agrees S c y,
    boundary_of_restored_witness f c y S i r hi hy hne
      (hm.1 _ (hybrid_agrees S c y)) hb⟩

theorem minimal_iff_one_factor_boundaries (f : (∀ i, A i) → ℝ) (c : ∀ i, A i)
    (S : Finset ι) (r : ℝ) :
    MinimalSufficient f c S r ↔ Sufficient f c S r ∧
      ∀ i ∈ S, ∃ z y, Agrees S c z ∧ OneFactorBoundary f i r z y := by
  constructor
  · intro hm
    refine ⟨hm.1, ?_⟩
    intro i hi
    obtain ⟨y, _, hz, hb⟩ := minimal_has_restored_boundary f c S r hm i hi
    exact ⟨_, y, hz, hb⟩
  · rintro ⟨hs, he⟩
    apply (minimal_iff_witnesses f c S r).mpr
    refine ⟨hs, ?_⟩
    intro i hi
    obtain ⟨z, y, hz, hb⟩ := he i hi
    refine ⟨y, ?_, ?_, hb.violating⟩
    · intro j hj
      exact (hb.other j (mem_erase.mp hj).1).symm.trans (hz j (mem_erase.mp hj).2)
    · rw [← hz i hi]
      exact hb.changed.symm

/-- The complete difference set is a singleton, not merely its intersection with S. -/
theorem boundary_differenceSet [Fintype ι] (f : (∀ i, A i) → ℝ) (i : ι) (r : ℝ)
    (z y : ∀ i, A i) (h : OneFactorBoundary f i r z y) :
    differenceSet z y = {i} := by
  classical
  ext j
  by_cases hj : j = i
  · subst j
    simp [differenceSet, h.changed.symm]
  · simp [differenceSet, hj, (h.other j hj).symm]

/-- A constrained family must separately admit BOTH endpoints. -/
theorem boundary_on_admitted_domain (D : (∀ i, A i) → Prop)
    (f : (∀ i, A i) → ℝ) (c y : ∀ i, A i) (S : Finset ι) (i : ι) (r : ℝ)
    (hi : i ∈ S) (hy : Agrees (S.erase i) c y) (hne : y i ≠ c i)
    (hs : ∀ z, D z → Agrees S c z → r < f z)
    (hyD : D y) (hzD : D (hybrid S c y)) (hb : f y ≤ r) :
    D (hybrid S c y) ∧ D y ∧ OneFactorBoundary f i r (hybrid S c y) y :=
  ⟨hzD, hyD, boundary_of_restored_witness f c y S i r hi hy hne
    (hs _ hzD (hybrid_agrees S c y)) hb⟩

omit [DecidableEq ι] in
/-- Predicate preservation forces distinction; a source output needs its own interpretation. -/
theorem boundary_forces_summary_distinction {Q : Type*} (f : (∀ i, A i) → ℝ)
    (i : ι) (r : ℝ) (z y : ∀ i, A i) (h : OneFactorBoundary f i r z y)
    (q : (∀ i, A i) → Q) (read : Q → Prop)
    (hread : ∀ x, r < f x ↔ read (q x)) : q z ≠ q y := by
  intro hq
  have hp : read (q y) := hq ▸ (hread z).mp h.positive
  exact (not_lt_of_ge h.violating) ((hread y).mpr hp)

end VerificationKernel.Mechanics.Recovered.DecidingComposition

end
