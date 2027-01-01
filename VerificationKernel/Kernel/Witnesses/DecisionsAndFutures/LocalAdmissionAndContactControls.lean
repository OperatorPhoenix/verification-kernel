import VerificationKernel.Kernel.Witnesses.DecisionsAndFutures.CouplingAndContinuationControls
import VerificationKernel.Kernel.Source.FiniteAdmission

/-!
# Decisions And Futures — LocalAdmissionAndContactControls

Exact controls for local-boundary admission transport and uniform contact-flow continuation.
-/

section

/-! New local-boundary controls, with paid native contracts reused unchanged. -/
namespace VerificationKernel.Mechanics.Calibration.LocalAdmissionControls
open VerificationKernel.Mechanics.Recovered DecisionPullback CertifiedContinuation LocalAdmissionTransport
open CertifiedContinuationControls
  (selectiveSource actualChoose actualScore native_maximal native_certificate
    selected_contact selected_output_contact actualStep)
open SelectedTopologyControls (countdownProgram countdownPolicy)

def sourceStep : ℕ → ℕ := Nat.succ
def reducedStep (n : ℕ) : ℕ := if n < 2 then n + 1 else 0
def guard : Set ℕ := {n | n < 2}

theorem step_only_inside_guard (n : ℕ) (hn : n ∈ guard) :
    id (sourceStep n) = reducedStep (id n) := by
  change n < 2 at hn; simp [sourceStep, reducedStep, hn]

theorem source_exit_at_two : FirstHit sourceStep guardᶜ 0 2 :=
  ⟨by norm_num [guard, sourceStep, Function.iterate_succ_apply],
   fun k hk => by interval_cases k <;> norm_num [guard, sourceStep, Function.iterate_succ_apply]⟩

theorem exact_exit_transport : FirstHit reducedStep guardᶜ 0 2 :=
  (first_exit_iff sourceStep reducedStep id guard guard (fun _ => Iff.rfl)
    step_only_inside_guard 0 2).mp source_exit_at_two

theorem exact_state_at_exit : id (sourceStep^[2] 0) = reducedStep^[2] (id 0) :=
  local_iterate_image sourceStep reducedStep id guard step_only_inside_guard 0 2 fun k hk => by
    interval_cases k <;> norm_num [guard, sourceStep, Function.iterate_succ_apply]

theorem post_exit_disagrees : sourceStep^[3] 0 = 3 ∧ reducedStep^[3] 0 = 0 := by decide

theorem global_correspondence_refused : ¬∀ n, id (sourceStep n) = reducedStep (id n) := fun h => by
  have hn := h 2; norm_num [sourceStep, reducedStep] at hn

theorem guard_is_not_invariant : ∃ n ∈ guard, sourceStep n ∉ guard :=
  ⟨1, by norm_num [guard], by norm_num [guard, sourceStep]⟩

/-- Step correspondence alone does not preserve the original refusal boundary. -/
theorem lost_guard_source_exits :
    (∀ b : Bool, b ∈ ({false} : Set Bool) → (() : Unit) ∈ (Set.univ : Set Unit)) ∧
    (∀ b : Bool, (fun _ : Bool => ()) (!b) = id ((fun _ : Bool => ()) b)) ∧
    FirstHit Bool.not ({false} : Set Bool)ᶜ false 1 ∧
    (∀ n, (id : Unit → Unit)^[n] () ∈ (Set.univ : Set Unit)) :=
  ⟨fun _ _ => Set.mem_univ _, fun _ => rfl,
   ⟨by decide, fun k hk => by interval_cases k; decide⟩, fun _ => Set.mem_univ _⟩

theorem lost_guard_reflection_refused :
    ¬∀ b : Bool, b ∈ ({false} : Set Bool) ↔ (() : Unit) ∈ (Set.univ : Set Unit) := fun h =>
  Bool.noConfusion ((h true).mpr (Set.mem_univ _))

/-- This instantiates the owned all-vertices requirement; a path can change regions. -/
theorem alternating_regions_cover_every_time (n : ℕ) :
    Bool.not^[n] false ∈ ({false} : Set Bool) ∪ {true} := by
  cases h : Bool.not^[n] false <;> simp

theorem neither_single_region_contains_its_path :
    false ∉ pathRegion Bool.not (fun _ => ({false} : Set Bool)) 1 ∧
    true ∉ pathRegion Bool.not (fun _ => ({true} : Set Bool)) 1 :=
  ⟨fun h => Bool.noConfusion (h 1 (Nat.le_refl _)), fun h => Bool.noConfusion (h 1 (Nat.le_refl _))⟩

def liveCount : Set (ℕ × ℕ) := {s | 0 < s.1}

theorem paid_native_prefix_receipt :
    (selectState selectiveSource actualChoose).fullTrace (3, 7) [(), ()] =
      (3, [((true, 3), 2), ((true, 2), 1)]) := by
  have hp : (3, 7) ∈ pathRegion (fun y => selectiveSource.step y (actualChoose y))
      (fun _ => liveCount) ([(), ()] : List Unit).length := fun k hk => by
    change k ≤ 2 at hk
    interval_cases k <;> norm_num [liveCount, Function.iterate_succ_apply,
      selectiveSource, actualChoose, SelectedTopologyControls.countdownSource, countdownPolicy]
  exact (native_prefix_fullTrace selectiveSource countdownProgram liveCount Prod.fst
    actualChoose countdownPolicy actualScore
    (fun x _ => native_maximal x) (fun x _ => native_certificate x)
    (fun x _ => selected_contact x) (fun x _ => selected_output_contact x)
    (fun _ _ => rfl) (3, 7) [(), ()] hp).trans rfl

theorem next_boundary_not_admitted :
    (3, 7) ∉ pathRegion actualStep (fun _ => liveCount) 3 := fun hp =>
  (show actualStep^[3] (3, 7) ∉ liveCount by
    norm_num [liveCount, actualStep, Function.iterate_succ_apply, selectiveSource,
      actualChoose, SelectedTopologyControls.countdownSource, countdownPolicy]) (hp 3 (Nat.le_refl _))

end VerificationKernel.Mechanics.Calibration.LocalAdmissionControls

end

section

/-! Uniform mathematical controls, not learned-source executions or measured
floating-point evidence. The same arbitrary contact is used throughout. -/
namespace VerificationKernel.Mechanics.Calibration.ContactContinuationControls
open VerificationKernel.Mechanics.Recovered ContactFlow ContactContinuation CertifiedContinuation DecisionPullback
noncomputable section

def scale (a : ℝ) : ℝ →ₗ[ℝ] ℝ := a • LinearMap.id
def A (_ : ℕ) : Module.End ℝ ℝ := LinearMap.id
def alternating (n : ℕ) : ℝ := if n % 2 = 0 then 1 else -1
def B (n : ℕ) : ℝ →ₗ[ℝ] ℝ := scale (alternating n)
def phase (n : ℕ) (e : ℝ) : ℝ := if n % 2 = 0 then 0 else e

theorem alternating_evolution (n : ℕ) (e : ℝ) : evolution A B 0 n e = phase n e := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [evolution_succ, ih]
    by_cases hn : n % 2 = 0
    · simp [A, B, scale, alternating, phase, hn, show (n + 1) % 2 ≠ 0 by omega]
    · simp [A, B, scale, alternating, phase, hn, show (n + 1) % 2 = 0 by omega]

theorem phase_bounds (n : ℕ) (e : ℝ) (he : e ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    phase n e ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := by
  by_cases hn : n % 2 = 0
  · norm_num [phase, hn]
  · simpa only [phase, if_neg hn] using he

def source (e : ℝ) : Transducer (ℕ × ℝ) Bool Bool Bool where
  step s _ := (s.1 + 1, s.2 + alternating s.1 * e)
  out _ a := a
  obs s := decide (4 ≤ s.1)

def recovered : Transducer ℕ Bool Bool Bool where
  step n _ := n + 1
  out _ a := a
  obs n := decide (4 ≤ n)

def score (s : ℕ × ℝ) (a : Bool) : ℝ := if a then 0 else 7 / 2 - (s.1 : ℝ) + s.2
def sourceChoose (s : ℕ × ℝ) : Bool := if 0 ≤ score s false then false else true
def choose (n : ℕ) : Bool := decide (4 ≤ n)
def nominalMargin (n : ℕ) : ℝ := if 4 ≤ n then -(7 / 2 - (n : ℝ)) else 7 / 2 - (n : ℝ)
def weight (n : ℕ) : ℝ := if 4 ≤ n then -1 else 1
def vS (s : ℕ × ℝ) : ℝ := s.2
def vR (_ : ℕ) : ℝ := 0
def G (n : ℕ) (s : ℕ × ℝ) (t : ℕ) : Prop := s.1 = n ∧ t = n

theorem source_maximal (s : ℕ × ℝ) (r : Bool) : score s r ≤ score s (sourceChoose s) := by
  by_cases h : 0 ≤ score s false
  · rw [sourceChoose, if_pos h]; cases r; exact le_rfl; simpa only [score, if_true] using h
  · rw [sourceChoose, if_neg h]; cases r; exact le_of_lt (lt_of_not_ge h); exact le_rfl

theorem margin_floor (n : ℕ) : (1 / 2 : ℝ) ≤ nominalMargin n := by
  by_cases hn : 4 ≤ n
  · have hh : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [nominalMargin, if_pos hn]; linarith
  · have hh : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
    rw [nominalMargin, if_neg hn]; linarith

theorem complete_contact (n : ℕ) (d : ℝ) (r : Bool) (hr : r ≠ choose n) :
    score (n, d) (choose n) - score (n, d) r = nominalMargin n + weight n * d := by
  by_cases hn : 4 ≤ n
  · cases r <;> simp [choose, hn] at hr ⊢; simp [score, nominalMargin, weight, hn]; ring
  · cases r <;> simp [choose, hn] at hr ⊢; simp [score, nominalMargin, weight, hn]

theorem choices_match (e : ℝ) (he : e ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4))
    (n : ℕ) (s : ℕ × ℝ) (t : ℕ) (hg : G n s t)
    (hd : vS s - vR t = evolution A B 0 n e) : sourceChoose s = choose t := by
  rcases s with ⟨k, d⟩
  rcases hg with ⟨hk, ht⟩
  dsimp only at hk; subst k; subst t
  apply choice_of_joined_contact (evolution A B 0 n) e d (by simpa [vS, vR] using hd)
    (score (n, d)) (fun _ => True) (sourceChoose (n, d)) (choose n)
    True.intro True.intro (fun r _ => source_maximal _ r)
    (fun _ => nominalMargin n) (fun _ => -(1 / 4 : ℝ))
    (fun _ => scale (weight n)) (fun _ => 0)
  · intro r _ hr; simpa [scale] using complete_contact n d r hr
  · intro _ _ _
    rw [joinedRead_apply, alternating_evolution]
    have hb := phase_bounds n e he
    by_cases hk : 4 ≤ n
    · simp only [scale, weight, if_pos hk, LinearMap.smul_apply, LinearMap.id_coe,
        id_eq, smul_eq_mul, LinearMap.zero_apply, add_zero, neg_one_mul]
      linarith [hb.2]
    · simpa [scale, weight, hk] using hb.1
  · intro _ _ _; linarith [margin_floor n]

theorem guard_step (e : ℝ) (n : ℕ) (s : ℕ × ℝ) (t : ℕ) (hg : G n s t)
    (_hd : vS s - vR t = evolution A B 0 n e) (_hc : sourceChoose s = choose t) :
    G (n + 1) ((source e).step s (sourceChoose s)) (recovered.step t (choose t)) :=
  ⟨congrArg (· + 1) hg.1, congrArg (· + 1) hg.2⟩

theorem update_contact (e : ℝ) (n : ℕ) (s : ℕ × ℝ) (t : ℕ) (hg : G n s t)
    (_hd : vS s - vR t = evolution A B 0 n e) (_hc : sourceChoose s = choose t) :
    vS ((source e).step s (sourceChoose s)) - vR (recovered.step t (choose t)) =
      A n (vS s - vR t) + B n e := by
  simp [vS, vR, source, A, B, scale, hg.1]

theorem initial_contact (e : ℝ) : relation G vS vR (evolution A B 0) e (0, (0, 0)) (0, 0) := by
  simp [relation, G, vS, vR]

theorem complete_selected_trace (e : ℝ) (he : e ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) (w : List Unit) :
    (selectState (source e) sourceChoose).fullTrace (0, 0) w =
      (selectState recovered choose).fullTrace 0 w := by
  have h := selected_fullTrace_related (source e) recovered sourceChoose choose vS vR A B 0 e G
    (choices_match e he) (guard_step e) (update_contact e) Eq Eq
    (fun n s t hg hd => choices_match e he n s t hg hd)
    (fun _ s t hg _ => by change decide (4 ≤ s.1) = decide (4 ≤ t); rw [hg.1, hg.2])
    (0, 0) 0 w (initial_contact e)
  refine Prod.ext h.1 ?_
  have hh : List.Forall₂ Eq ((selectState (source e) sourceChoose).trace (0, 0) w)
      ((selectState recovered choose).trace 0 w) :=
    h.2.imp (fun _ _ h => Prod.ext (Prod.ext h.1.1 h.1.2) h.2)
  simpa only [List.forall₂_eq_eq_eq, Transducer.fullTrace] using hh

theorem complete_final_contact (e : ℝ) (he : e ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) (w : List Unit) :
    ((selectState (source e) sourceChoose).run (0, 0) w).2 = phase w.length e := by
  have h := selected_run_relation (source e) recovered sourceChoose choose vS vR A B 0 e G
    (choices_match e he) (guard_step e) (update_contact e) (0, 0) 0 w (initial_contact e)
  simpa [vS, vR, alternating_evolution] using h.2.2

theorem first_stop (e : ℝ) (he : e ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    FirstHit (fun s => (source e).step s (sourceChoose s)) {s | 4 ≤ s.1} (0, 0) 4 := by
  apply (selected_firstHit_iff (source e) recovered sourceChoose choose vS vR A B 0 e G
    (choices_match e he) (guard_step e) (update_contact e) {s | 4 ≤ s.1} {n | 4 ≤ n}
    (fun _ s t hg _ => by change 4 ≤ s.1 ↔ 4 ≤ t; rw [hg.1, hg.2])
    (0, 0) 0 (initial_contact e) 4).mpr
  have hi (n : ℕ) : (fun x : ℕ => recovered.step x (choose x))^[n] 0 = n := by
    rw [show (fun x : ℕ => recovered.step x (choose x)) = Nat.succ from rfl, Nat.succ_iterate, Nat.zero_add]
  exact ⟨by simpa only [hi, Set.mem_setOf_eq] using (le_refl 4),
    fun k hk => by simpa only [hi, Set.mem_setOf_eq] using (Nat.not_le_of_gt hk)⟩

theorem changing_action : sourceChoose (0, 0) = false ∧ sourceChoose (4, 0) = true := by
  norm_num [sourceChoose, score]

theorem shared_contact_cancels (e : ℝ) : evolution A B 0 1 e = e ∧ evolution A B 0 2 e = 0 := by
  simp only [alternating_evolution]; norm_num [phase]

theorem states_can_differ :
    vS ((selectState (source (1 / 4)) sourceChoose).run (0, 0) [()]) ≠
      vR ((selectState recovered choose).run 0 [()]) := by
  norm_num [vS, vR, Transducer.run_cons, selectState, source, alternating]

/-- Cancellation requires the actual shared identity, not equal observed values. -/
theorem independent_same_signed_refusal :
    (1 / 4 : ℝ) + 1 / 4 ≠ evolution A B 0 2 (1 / 4) := by
  rw [alternating_evolution]; norm_num [phase]

theorem initial_margin_is_not_future_certificate :
    0 < (1 / 2 : ℝ) - evolution A (fun _ => LinearMap.id) 0 0 (1 / 4) ∧
      (1 / 2 : ℝ) - evolution A (fun _ => LinearMap.id) 0 3 (1 / 4) < 0 := by
  norm_num [evolution, A]

def swap : Module.End ℝ (ℝ × ℝ) where
  toFun x := (x.2, x.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def shear : Module.End ℝ (ℝ × ℝ) where
  toFun x := (x.1 + x.2, x.2)
  map_add' _ _ := by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' _ _ := by ext <;> simp; ring

def inject : ℝ →ₗ[ℝ] (ℝ × ℝ) where
  toFun e := (e, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def orderedA (reverse : Bool) (n : ℕ) : Module.End ℝ (ℝ × ℝ) :=
  if reverse then (if n = 0 then shear else swap) else (if n = 0 then swap else shear)

theorem transport_order_matters (e : ℝ) :
    evolution (orderedA false) (fun _ => 0) inject 2 e = (e, e) ∧
      evolution (orderedA true) (fun _ => 0) inject 2 e = (0, e) := by
  simp [evolution, orderedA, swap, shear, inject]

theorem joined_box_contact (e : Unit → ℝ) :
    (0 : ℝ) ≤ joinedRead (LinearMap.proj ()) (LinearMap.id) (-LinearMap.proj ()) e := by
  have h := joined_box_lower (LinearMap.proj ()) (LinearMap.id) (-LinearMap.proj ()) e
    (fun _ => -(1 : ℝ)) (fun _ => 1)
    (fun _ hj => by simp [coordinateRow, joinedRead] at hj)
    (fun _ hj => by simp [coordinateRow, joinedRead] at hj)
  convert h using 1; simp [coordinateRow, joinedRead, boxSupport]

end
end VerificationKernel.Mechanics.Calibration.ContactContinuationControls

end
