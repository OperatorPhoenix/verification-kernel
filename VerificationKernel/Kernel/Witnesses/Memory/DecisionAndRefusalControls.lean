import VerificationKernel.Kernel.Discovery.SourceMemory
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# Decision And Refusal Controls

Source-bound examples and refusals for decision memory over normalized records.
-/

section

namespace VerificationKernel.Mechanics.Calibration.DecisionMemoryControls
open VerificationKernel.Mechanics.Recovered SharedRecordProbes NormalizedRecordAdmission
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 4)

def coord (i : Fin 4) : Space →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def keys : Space →ₗ[ℝ] (ℝ × ℝ) := (coord 1).prod (coord 2)

def consumer : Space →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi ![0, coord 1, coord 3]

def addressing (q : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  q • LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

def z : Space → Space := prepared 0 LinearMap.id

def k : ℝ → Space → ℝ := weight z keys addressing 0 (fun q => q ^ 2)

def v (r : Space) : Fin 3 → ℝ := consumer (z r)

def qr (r : Space) : ℝ := coord 0 (z r)

def source : Transducer (List Space) Space (Option (Fin 3)) Unit :=
  DecisionMemory.source k v qr

def state : List Space → Space → Fin 3 → ℝ := DecisionMemory.state 0 k v qr

def direction (q : ℝ) (t : Fin 3 → ℝ) : Space :=
  WithLp.toLp 2 ![0, t 1, -q * t 1, t 2]

theorem fiber_onto (q : ℝ) :
    NormalizedDecisionAdmission.FiberOnto LinearMap.id (coord 0) keys consumer
      addressing 0 (0 : Fin 3) q := fun t ht =>
  ⟨direction q t, by simp [coord, direction],
    by simp [address, keys, addressing, coord, direction],
    fun i => by fin_cases i <;> simp [consumer, coord, direction, ht]⟩

theorem neutral (a : Space) :
    ∃ b : Space, qr b = qr a ∧ ∀ i, v b i = v b 0 := by
  let p : Space := PiLp.single 2 (0 : Fin 4) (qr a)
  have hp : ‖p‖ < 1 := by
    rw [show ‖p‖ = ‖qr a‖ by simp [p, PiLp.norm_single]]
    have hc := PiLp.norm_apply_le (p := 2) (NormalizedRecordAdmission.normalize a) (0 : Fin 4)
    simpa [qr, coord, z, prepared] using hc.trans_lt (normalize_lt a)
  obtain ⟨b, hb⟩ := (Homeomorph.unitBall (E := Space)).surjective ⟨p, mem_ball_zero_iff.mpr hp⟩
  have hzb : z b = p := by
    simpa [z, prepared, NormalizedRecordAdmission.normalize] using congrArg Subtype.val hb
  exact ⟨b, by simp [qr, hzb, p, coord], fun i => by fin_cases i <;> simp [v, hzb, consumer, coord, p]⟩

theorem ready : NormalizedDecisionAdmission.Ready (0 : Space) LinearMap.id
    (coord 0) keys consumer addressing 0 (0 : Fin 3) := fun a => by
  obtain ⟨b, hq, hn⟩ := neutral a
  exact ⟨b, hq, hn, fiber_onto (qr a)⟩

theorem positive : ∀ q r, 0 < k q r := weight_positive _ _ _ _ _

theorem translations : DecisionMemory.RepeatedTranslations (0 : Fin 3) k v qr :=
  NormalizedDecisionAdmission.repeated_translations 0 LinearMap.id (coord 0)
    keys consumer addressing 0 (fun q => q ^ 2) 0 ready

theorem all_futures_iff (xs ys : List Space) :
    (∀ w, source.fullTrace xs w = source.fullTrace ys w) ↔ state xs = state ys :=
  NormalizedDecisionAdmission.future_iff_state 0 LinearMap.id (coord 0)
    keys consumer addressing 0 (fun q => q ^ 2) 0 ready xs ys

theorem replacement_program (xs : List Space) (w : List Space) :
    source.fullTrace xs w = (DecisionMemory.program 0 k v qr).fullTrace (state xs) w :=
  DecisionMemory.source_trace 0 k v qr positive xs w

theorem z_zero : z (0 : Space) = 0 := by
  simp [z, prepared, NormalizedRecordAdmission.normalize, Homeomorph.unitBall_apply_coe,
    OpenPartialHomeomorph.univUnitBall_apply]

theorem v_zero : v (0 : Space) = 0 := by simp [v, z_zero]

theorem zero_weight : k 0 (0 : Space) = 1 := by simp [k, weight, z_zero]

theorem neutral_mass_differs :
    (QueryMemory.build k v [0]).1 0 ≠ (QueryMemory.build k v [0,0]).1 0 := by
  norm_num [QueryMemory.build, QueryMemory.add, QueryMemory.zero, zero_weight]

theorem neutral_decision_state_same : state [0] = state [0,0] := by
  funext a i
  simp [state, DecisionMemory.state, DecisionMemory.contrast, QueryMemory.build,
    QueryMemory.add, QueryMemory.zero, v_zero]

theorem neutral_all_choice_futures (w : List Space) :
    source.fullTrace [0] w = source.fullTrace [0,0] w :=
  (all_futures_iff [0] [0,0]).mpr neutral_decision_state_same w

/-- A control constructor uses the exact owned inverse, not a numerical fit. -/
def atValue (t : ℝ) (ht : ‖t‖ < 1) : Space :=
  (Homeomorph.unitBall (E := Space)).symm
    ⟨PiLp.single 2 (1 : Fin 4) t, mem_ball_zero_iff.mpr (by simpa using ht)⟩

theorem z_atValue (t : ℝ) (ht : ‖t‖ < 1) :
    z (atValue t ht) = PiLp.single 2 (1 : Fin 4) t := by
  simp [z, prepared, NormalizedRecordAdmission.normalize, atValue]

theorem atValue_roles (t : ℝ) (ht : ‖t‖ < 1) :
    qr (atValue t ht) = 0 ∧ k 0 (atValue t ht) = 1 ∧ v (atValue t ht) = ![0,t,0] :=
  ⟨by simp [qr, z_atValue, coord],
   by simp [k, weight, z_atValue, address, keys, addressing, coord],
   funext fun i => by fin_cases i <;> simp [v, z_atValue, consumer, coord]⟩

def quarter : Space := atValue (1 / 4) (by norm_num)

def half : Space := atValue (1 / 2) (by norm_num)

theorem numerical_scores_not_preserved :
    QueryMemory.response (QueryMemory.build k v [0,half]) 0 1 = 1/4 ∧
      QueryMemory.response (QueryMemory.build k v [0,0,half]) 0 1 = 1/6 := by
  obtain ⟨_, hk, hv⟩ := atValue_roles (1 / 2) (by norm_num)
  change k 0 half = 1 at hk
  change v half = ![0, 1 / 2, 0] at hv
  norm_num [QueryMemory.response, QueryMemory.build, QueryMemory.add, QueryMemory.zero,
    zero_weight, v_zero, hk, hv]

theorem present_choice (t : ℝ) (ht : ‖t‖ < 1) (hpos : 0 < t) :
    source.out [atValue t ht] 0 = some 1 := by
  change (DecisionMemory.source k v qr).out [atValue t ht] 0 = _
  rw [DecisionMemory.source_out 0 k v qr positive]
  obtain ⟨_, hk, hv⟩ := atValue_roles t ht
  apply NativeSelection.firstMax_eq_of_strict _ _ (1 : Fin 3) (Finset.mem_univ 1)
  intro i _ hi
  fin_cases i <;>
    simp_all [DecisionMemory.contrast, QueryMemory.build, QueryMemory.add, QueryMemory.zero,
      qr, coord, z_zero, v_zero]

theorem same_present_choice : source.out [quarter] 0 = some 1 ∧
    source.out [half] 0 = some 1 :=
  ⟨present_choice (1 / 4) (by norm_num) (by norm_num),
    present_choice (1 / 2) (by norm_num) (by norm_num)⟩

theorem different_decision_memory : state [quarter] ≠ state [half] := by
  intro h
  have he := congrFun (congrFun h 0) 1
  obtain ⟨_, hqk, hqv⟩ := atValue_roles (1 / 4) (by norm_num)
  obtain ⟨_, hhk, hhv⟩ := atValue_roles (1 / 2) (by norm_num)
  change k 0 quarter = 1 at hqk
  change v quarter = ![0, 1 / 4, 0] at hqv
  change k 0 half = 1 at hhk
  change v half = ![0, 1 / 2, 0] at hhv
  norm_num [state, DecisionMemory.state, DecisionMemory.contrast, QueryMemory.build,
    QueryMemory.add, QueryMemory.zero, qr, coord, z_zero, hqk, hqv, hhk, hhv] at he

theorem source_distinguishing_future :
    ∃ w : List Space, source.fullTrace [quarter] w ≠ source.fullTrace [half] w := by
  by_contra h
  push Not at h
  exact different_decision_memory ((all_futures_iff [quarter] [half]).mp h)

theorem lowest_tie : firstMax (![0,0,-1] : Fin 3 → ℝ) Finset.univ = some 0 := by
  cases h : firstMax (![0, 0, -1] : Fin 3 → ℝ) Finset.univ with
  | none =>
      have hm : (0 : Fin 3) ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ 0
      rw [firstMax_eq_none_iff.mp h] at hm
      simp at hm
  | some i =>
      obtain ⟨_, hm, ht⟩ := firstMax_spec h
      fin_cases i
      · rfl
      · have he := ht 0 (Finset.mem_univ 0) (by norm_num); norm_num at he
      · have he := hm 0 (Finset.mem_univ 0); norm_num at he

end
end VerificationKernel.Mechanics.Calibration.DecisionMemoryControls

end

section

namespace VerificationKernel.Mechanics.Calibration.DecisionMemoryRefusals
open VerificationKernel.Mechanics.Recovered DecisionMemoryControls
noncomputable section

/-- Restrict the very same normalized source to the single actual raw half
record. Its containing ambient source still has the earlier null directions. -/
def rk (q : ℝ) (_ : Unit) : ℝ := k q half

def rv (_ : Unit) : Fin 3 → ℝ := v half

def rq (_ : Unit) : ℝ := qr half

def source : Transducer (List Unit) Unit (Option (Fin 3)) Unit :=
  DecisionMemory.source rk rv rq

def state : List Unit → Unit → Fin 3 → ℝ := DecisionMemory.state 0 rk rv rq

theorem same_source_roles : qr half = 0 ∧ k 0 half = 1 ∧ v half = ![0,1/2,0] :=
  atValue_roles (1 / 2) (by norm_num)

theorem constant_out (xs : List Unit) (r : Unit) : source.out xs r = some 1 := by
  have hp := QueryMemory.mass_pos rk rv (fun q _ => positive q half)
    (xs ++ [r]) (by simp) (rq r)
  have hv : QueryMemory.response (QueryMemory.build rk rv (xs ++ [r])) (rq r) = v half := by
    funext i
    unfold QueryMemory.response
    rw [QueryMemory.constant_moment rk rv (v half) (fun _ => rfl)]
    field_simp
  change firstMax (QueryMemory.response (QueryMemory.build rk rv (xs ++ [r])) (rq r))
    (Finset.univ : Finset (Fin 3)) = some (1 : Fin 3)
  rw [hv, same_source_roles.2.2]
  apply NativeSelection.firstMax_eq_of_strict _ _ (1 : Fin 3) (Finset.mem_univ 1)
  intro i _ hi
  fin_cases i <;> norm_num at *

theorem all_choice_futures (xs ys : List Unit) (w : List Unit) :
    source.fullTrace xs w = source.fullTrace ys w := by
  have ht : ∀ xs ys, source.trace xs w = source.trace ys w := by
    induction w with
    | nil => intro _ _; rfl
    | cons r w ih =>
        intro xs ys
        change (source.out xs r, ()) :: source.trace (xs ++ [r]) w =
          (source.out ys r, ()) :: source.trace (ys ++ [r]) w
        rw [constant_out, constant_out, ih]
  exact congrArg (fun t => ((), t)) (ht xs ys)

theorem distinct_fields : state [()] ≠ state [(),()] := by
  intro h
  have he := congrFun (congrFun h ()) 1
  obtain ⟨hq, hk, hv⟩ := same_source_roles
  norm_num [state, DecisionMemory.state, DecisionMemory.contrast,
    QueryMemory.build, QueryMemory.add, QueryMemory.zero, rk, rv, rq, hq, hk, hv] at he

/-- A failed admission premise, not a failed sufficient-state theorem. -/
theorem translations_refused : ¬ DecisionMemory.RepeatedTranslations (0 : Fin 3) rk rv rq := by
  intro h
  obtain ⟨r, n, _, _, hn⟩ := h () ![0, -1, 0] (by norm_num)
  have he := hn 1
  obtain ⟨hq, hk, hv⟩ := same_source_roles
  norm_num [DecisionMemory.increment, rk, rv, rq, hq, hk, hv] at he
  have hnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end
end VerificationKernel.Mechanics.Calibration.DecisionMemoryRefusals

end
