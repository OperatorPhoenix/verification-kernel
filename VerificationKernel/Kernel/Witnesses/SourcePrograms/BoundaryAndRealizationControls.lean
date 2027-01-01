import VerificationKernel.Kernel.Decisions.CoupledSupport
import VerificationKernel.Kernel.Source.BoundaryEquivalence

/-!
# Boundary And Realization Controls

Source-bound examples and counterexamples for boundary elimination and component realization.
-/

section

namespace VerificationKernel.Mechanics.Calibration.BoundaryEliminationControls
open Finset VerificationKernel.Mechanics.Recovered BoundarySupport
open DecidingComposition.SourceCeiling ConsumerSupport
noncomputable section

theorem best_pair (u v : ℝ) : OneUseSupport.best [u, v] = ↑(max u v) := by
  change max (u : WithBot ℝ) (max ↑v ⊥) = _
  rw [max_eq_left bot_le, ← WithBot.coe_max]

theorem shared_resource_exact :
    max (evaluate (([2, 3] : List ℝ).map OneUseSupport.stage) false false)
      (evaluate (([2, 3] : List ℝ).map OneUseSupport.stage) false true) = 3 := by
  rw [OneUseSupport.optional_exact, best_pair]
  change max (↑(0 : ℝ) : WithBot ℝ) ↑(max (2 : ℝ) 3) = ↑(3 : ℝ)
  rw [← WithBot.coe_max]; norm_num

theorem independent_support_refused :
    (max (0 : ℝ) 2 + max 0 3) - 3 = 2 := by norm_num

theorem path_read_le_three (b : Bool) (v : ℝ)
    (hv : Realizes (([2, 3] : List ℝ).map OneUseSupport.stage) false b v) : v ≤ 3 :=
  (OneUseSupport.bound_iff [2, 3] 3).mp (by
    rw [best_pair]
    change max (↑(0 : ℝ) : WithBot ℝ) ↑(max (2 : ℝ) 3) ≤ ↑(3 : ℝ)
    rw [← WithBot.coe_max, WithBot.coe_le_coe]; norm_num) b v hv

theorem attained_three :
    ∃ v, Realizes (([2, 3] : List ℝ).map OneUseSupport.stage) false true v ∧ v = 3 := by
  have he : evaluate (([2, 3] : List ℝ).map OneUseSupport.stage) false true = 3 := by
    rw [OneUseSupport.selected_exact, best_pair]; norm_num
  obtain ⟨v, hv, hx⟩ := evaluate_attained (([2, 3] : List ℝ).map OneUseSupport.stage)
    false true (by rw [he]; norm_num)
  exact ⟨v, hv, by rw [he] at hx; exact (WithBot.coe_eq_coe.mp hx).symm⟩

theorem forced_negative_selection :
    evaluate (([-2, -3] : List ℝ).map OneUseSupport.stage) false true = ↑(-2 : ℝ) := by
  rw [OneUseSupport.selected_exact, best_pair]; norm_num

theorem empty_selection_impossible :
    ¬ ∃ v, Realizes (([] : List ℝ).map OneUseSupport.stage) false true v :=
  (evaluate_eq_bot_iff _ _ _).mp (by simp [evaluate])

def emptyStage : Stage Unit Bool where
  rows := ∅
  left := fun _ => ()
  right := fun _ => ()
  read := fun _ => 7

theorem empty_roster_is_bottom : evaluate [emptyStage] () () = ⊥ := by
  simp [evaluate, join, profile, emptyStage]

theorem empty_roster_has_no_path : ¬ ∃ v, Realizes [emptyStage] () () v :=
  (evaluate_eq_bot_iff _ _ _).mp empty_roster_is_bottom

def roster (both : Bool) : Stage Unit Bool where
  rows := if both then univ else {true}
  left := fun _ => ()
  right := fun _ => ()
  read := fun r => if r then 1 else 0

theorem roster_support (both : Bool) : evaluate [roster both] () () = 1 := by
  cases both <;> simp [evaluate, join, profile, roster, Fintype.univ_bool]

theorem equal_profiles : evaluate [roster true] = evaluate [roster false] :=
  funext fun () => funext fun () => by rw [roster_support, roster_support]

theorem broad_zero : Realizes [roster true] () () 0 := by
  have h : Realizes [roster true] () () ((roster true).read false + 0) :=
    .cons (by simp [roster]) rfl (.nil ())
  simpa [roster] using h

theorem narrow_no_zero : ¬ Realizes [roster false] () () 0 := fun h => by
  have only_one : ∀ v, Realizes [roster false] () () v → v = 1 := by
    intro v hv
    cases hv with
    | @cons _ _ _ _ r _ hr _ tail =>
      have hr' : r = true := by simpa [roster] using hr
      subst r; cases tail; norm_num [roster]
  have he := only_one 0 h; norm_num at he

theorem support_does_not_preserve_range :
    evaluate [roster true] = evaluate [roster false] ∧
      Realizes [roster true] () () 0 ∧ ¬ Realizes [roster false] () () 0 :=
  ⟨equal_profiles, broad_zero, narrow_no_zero⟩

theorem enclosing_support_reuses (P S : List (Stage Unit Bool)) :
    evaluate (P ++ [roster true] ++ S) = evaluate (P ++ [roster false] ++ S) :=
  contextual_support_substitution P S [roster true] [roster false] equal_profiles

theorem forward_only_has_source_gap :
    (∀ _x : Unit, Realizes [roster true] () () 0) ∧ evaluate [roster true] () () ≠ 0 :=
  ⟨fun _ => broad_zero, by rw [roster_support]; norm_num⟩

def literalBinding : SourceBinding (Set.univ : Set Bool) (fun r => if r then 1 else 0)
    [roster true] () () where
  encode := fun r => [r]
  decode := fun rs => rs.headD false
  admitted := fun _ _ => ⟨by simp [roster], rfl, 0, ⟨rfl, rfl⟩, by simp [roster]⟩
  original_roundtrip := fun _ _ => rfl
  realized := fun rs _ h => by
    cases rs with
    | nil => exact h.elim
    | cons r rs =>
      cases rs with
      | nil =>
        obtain ⟨_, _, _, ⟨_, rfl⟩, hv⟩ := h
        exact ⟨Set.mem_univ _, rfl, by simpa [roster] using hv.symm⟩
      | cons =>
        obtain ⟨_, _, _, ht, _⟩ := h
        exact ht.elim

theorem literal_original_retained :
    ∃ rs, literalBinding.decode rs ∈ (Set.univ : Set Bool) ∧
      literalBinding.encode (literalBinding.decode rs) = rs ∧
      RecordTrace [roster true] rs () () (if literalBinding.decode rs then 1 else 0) ∧
      evaluate [roster true] () () = ↑(if literalBinding.decode rs then (1 : ℝ) else 0) :=
  bound_attained_same_records literalBinding (by rw [roster_support]; norm_num)

def domain : Set (Bool × ℝ) :=
  {x | Realizes (([2, 3] : List ℝ).map OneUseSupport.stage) false x.1 x.2}

def nativeScore (x : Bool × ℝ) (e : ℝ) (r : Bool) : ℝ :=
  if r then 0 else x.2 - 4 + e

theorem complete_native_decision (x : Bool × ℝ) (hx : x ∈ domain)
    (e : ℝ) (he : e ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    ∀ r, r ≠ true → nativeScore x e r < nativeScore x e true :=
  ConsumerSupport.native_all_rivals ()
    (fun (_ : Bool) (_ : Unit) (_ : Unit) y => y.2 - 4)
    (fun _ _ => -1) domain x hx true (nativeScore x e)
    (univ : Finset Unit) (fun _ _ => 1) (fun _ => e)
    (fun _ => -(1 / 4 : ℝ)) (fun _ => (1 / 4 : ℝ))
    (fun r hr => by cases r; simp [nativeScore, envelope, finiteMaximum_const]; exact (hr rfl).elim)
    (fun y hy _ _ _ => by have := path_read_le_three y.1 y.2 hy; simp only [Fintype.sum_unique]; linarith)
    (fun _ _ _ _ hneg => by norm_num at hneg)
    (fun _ _ _ _ _ => he.2)
    (fun _ _ => by norm_num [finiteMaximum_const, boxSupport])

end
end VerificationKernel.Mechanics.Calibration.BoundaryEliminationControls

end

section

namespace VerificationKernel.Mechanics.Calibration.ComponentRealizationControls
open VerificationKernel.Mechanics.Recovered.BoundarySupport
open BoundaryEliminationControls
noncomputable section

/-- Reuse the owned counterexample; it is not a newly discovered support defect. -/
theorem support_is_not_realization :
    evaluate [roster true] = evaluate [roster false] ∧
      ¬ RealizationEquiv [roster true] [roster false] :=
  ⟨equal_profiles, fun h => narrow_no_zero ((h () () 0).mp broad_zero)⟩

def hop (a b : Bool) : Stage Bool Unit where
  rows := {()}
  left := fun _ => a
  right := fun _ => b
  read := fun _ => 0

theorem hop_iff (a b i j : Bool) (v : ℝ) :
    Realizes [hop a b] i j v ↔ i = a ∧ j = b ∧ v = 0 := by
  rw [singleton_realization_iff]; simp [hop, eq_comm]

theorem separate_feasibility :
    Realizes [hop false true] false true 0 ∧
      Realizes [hop false false] false false 0 := by
  constructor <;> simp [hop_iff]

theorem shared_join_refuses :
    ¬ ∃ v, Realizes ([hop false true] ++ [hop false false]) false false v := by
  rintro ⟨_, h⟩
  obtain ⟨_, _, _, hleft, hright, _⟩ := realizes_split _ _ h
  exact Bool.noConfusion (((hop_iff _ _ _ _ _).mp hleft).2.1.symm.trans ((hop_iff _ _ _ _ _).mp hright).1)

def admitted (broad : Bool) : Stage Bool Bool where
  rows := if broad then Finset.univ else {false}
  left := id
  right := id
  read := fun _ => 0

theorem admitted_iff (broad a b : Bool) (v : ℝ) :
    Realizes [admitted broad] a b v ↔ (broad = true ∨ a = false) ∧ b = a ∧ v = 0 := by
  rw [singleton_realization_iff]
  cases broad <;> cases a <;> cases b <;> simp [admitted, eq_comm]

theorem overlap_agrees (a b : Bool) (v : ℝ) (h : a = false) :
    Realizes [admitted false] a b v ↔ Realizes [admitted true] a b v := by
  simp [admitted_iff, h]

theorem extra_inlet_manufactures_availability :
    Realizes [admitted true] true true 0 ∧ ¬ Realizes [admitted false] true true 0 := by
  simp [admitted_iff]

theorem preserved_originals_need_domain :
    originalRegion (Set.univ : Set Bool) id [admitted false] (fun _ _ _ => True) ≠
      originalRegion Set.univ id [admitted true] (fun _ _ _ => True) := fun h => by
  have ht : true ∈ originalRegion (Set.univ : Set Bool) id [admitted true] (fun _ _ _ => True) :=
    ⟨Set.mem_univ _, true, 0, extra_inlet_manufactures_availability.1, trivial⟩
  rw [← h] at ht
  obtain ⟨_, b, v, hv, _⟩ := ht
  have bad := (admitted_iff false true b v).mp hv
  simp at bad

theorem exact_reuse_all_contexts (P S : List (Stage Bool Unit)) :
    RealizationEquiv (P ++ [hop false true] ++ S) (P ++ [hop false true] ++ S) :=
  contextual_realization_equiv P S _ _ (fun _ _ _ => Iff.rfl)

def hidden (flag : Bool) : Stage Unit Bool where
  rows := {flag}
  left := fun _ => ()
  right := fun _ => ()
  read := fun _ => 0

theorem hidden_iff (flag : Bool) (a b : Unit) (v : ℝ) :
    Realizes [hidden flag] a b v ↔ v = 0 := by
  cases a; cases b; rw [singleton_realization_iff]; simp [hidden, eq_comm]

theorem external_equivalence_hides_chart : RealizationEquiv [hidden false] [hidden true] :=
  fun a b v => by rw [hidden_iff, hidden_iff]

def exposed (flag : Bool) : Stage Bool Bool where
  rows := {flag}
  left := fun _ => false
  right := id
  read := fun _ => 0

theorem exposed_iff (flag a b : Bool) (v : ℝ) :
    Realizes [exposed flag] a b v ↔ a = false ∧ b = flag ∧ v = 0 := by
  rw [singleton_realization_iff]; simp [exposed, eq_comm]

theorem exposed_chart_distinguishes : ¬ RealizationEquiv [exposed false] [exposed true] := fun h => by
  have right := (h false false 0).mp (by simp [exposed_iff])
  simp [exposed_iff] at right

end
end VerificationKernel.Mechanics.Calibration.ComponentRealizationControls

end
