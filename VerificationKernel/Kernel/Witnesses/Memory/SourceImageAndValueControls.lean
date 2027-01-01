import VerificationKernel.Kernel.Witnesses.Memory.DecisionAndRefusalControls
import Mathlib.Tactic.Positivity

/-!
# Source Image And Value Controls

Source-bound examples and counterexamples for source-image and joint decision-value memory.
-/

section

namespace VerificationKernel.Mechanics.Calibration.SourceImageMemoryControls
open VerificationKernel.Mechanics.Recovered SharedRecordProbes NormalizedRecordAdmission DecisionMemoryControls
noncomputable section

def consumer : Space →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi ![0, coord 1, coord 3, 2 • coord 1 + coord 3]

def v (r : Space) : Fin 4 → ℝ := consumer (z r)

def source : Transducer (List Space) Space (Option (Fin 4)) Unit :=
  DecisionMemory.source k v qr

def state : List Space → Space → Fin 4 → ℝ := DecisionMemory.state 0 k v qr

theorem compensates (q : ℝ) : SourceImageMemory.Compensates LinearMap.id
    (coord 0) keys consumer addressing 0 (0 : Fin 4) q :=
  (SourceImageMemory.kernel_cover_iff _ _).mpr fun u =>
    ⟨direction q ![0, u 1, u 3],
      by simp [SourceImageMemory.roleMap, direction, coord, address, keys, addressing],
      funext fun i => by
        fin_cases i <;> simp [SourceImageMemory.readMap, SourceImageMemory.centered,
          consumer, direction, coord]⟩

theorem neutral (a : Space) : ∃ b : Space, qr b = qr a ∧ ∀ i, v b i = v b 0 := by
  obtain ⟨b, hq, hn⟩ := DecisionMemoryControls.neutral a
  have h1 : (z b) 1 = 0 := by
    simpa [DecisionMemoryControls.v, DecisionMemoryControls.consumer, coord] using hn 1
  have h3 : (z b) 3 = 0 := by
    simpa [DecisionMemoryControls.v, DecisionMemoryControls.consumer, coord] using hn 2
  exact ⟨b, hq, fun i => by fin_cases i <;> simp [v, consumer, coord, h1, h3]⟩

theorem ready : SourceImageMemory.Ready (0 : Space) LinearMap.id (coord 0)
    keys consumer addressing 0 (0 : Fin 4) := fun a => by
  obtain ⟨b, hq, hn⟩ := neutral a
  exact ⟨b, hq, hn, compensates (qr a)⟩

/-- The prior independent-output premise genuinely fails for this source. -/
theorem full_output_ready_refused : ¬ NormalizedDecisionAdmission.Ready
    (0 : Space) LinearMap.id (coord 0) keys consumer addressing 0 (0 : Fin 4) := by
  intro h
  obtain ⟨_, _, _, onto⟩ := h 0
  obtain ⟨u, _, _, hc⟩ := onto ![0, 0, 0, 1] (by norm_num)
  have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  norm_num [consumer, coord] at h1 h2 h3
  change u 3 = 0 at h2
  change (2 : ℕ) • u 1 + u 3 = 1 at h3
  norm_num [nsmul_eq_mul] at h3
  linarith

theorem all_futures_iff (xs ys : List Space) :
    (∀ w, source.fullTrace xs w = source.fullTrace ys w) ↔ state xs = state ys :=
  SourceImageMemory.future_iff_state 0 LinearMap.id (coord 0) keys consumer
    addressing 0 (fun q => q ^ 2) 0 ready xs ys

theorem state_relation (xs : List Space) (a : Space) :
    state xs a 3 = 2 * state xs a 1 + state xs a 2 := by
  obtain ⟨b, _, hn⟩ := neutral a
  have hh := SourceImageMemory.history_image 0 LinearMap.id consumer (0 : Fin 4)
    k (qr a) b hn xs
  change SourceImageMemory.readMap LinearMap.id consumer (0 : Fin 4)
    (SourceImageMemory.displacement k (qr a) b xs) = state xs a at hh
  rw [← hh]
  simp [SourceImageMemory.readMap, SourceImageMemory.centered, consumer, coord]

def image (xs : List Space) : Space → ℝ × ℝ := fun a => (state xs a 1, state xs a 2)

def expand (p : ℝ × ℝ) : Fin 4 → ℝ := ![0, p.1, p.2, 2 * p.1 + p.2]

theorem expansion (xs : List Space) (a : Space) : expand (image xs a) = state xs a := by
  funext i
  fin_cases i
  · simp [expand, image, state, DecisionMemory.state, DecisionMemory.contrast]
  · rfl
  · rfl
  · exact (state_relation xs a).symm

/-- The complete four-choice procedure derived from the source score relation. -/
def choose (p : ℝ × ℝ) : Fin 4 :=
  if p.1 ≤ 0 then (if p.2 ≤ 0 then 0 else 2)
  else if p.1 + p.2 ≤ 0 then 1 else 3

/-- Checked application of the owned all-rival/lowest-index specification. -/
theorem choice_of_bounds (s : Fin 4 → ℝ) (a : Fin 4)
    (hmax : ∀ i, s i ≤ s a) (hprior : ∀ i, i < a → s i < s a) :
    firstMax s Finset.univ = some a := by
  cases hs : firstMax s Finset.univ with
  | none =>
      have hm : a ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ a
      rw [firstMax_eq_none_iff.mp hs] at hm
      simp at hm
  | some b =>
      obtain ⟨_, hm, ht⟩ := firstMax_spec hs
      have hab : s a = s b := le_antisymm (hm a (Finset.mem_univ a)) (hmax b)
      have hba : b ≤ a := ht a (Finset.mem_univ a) hab
      have hn : ¬ b < a := fun h => not_lt_of_ge (hm a (Finset.mem_univ a)) (hprior b h)
      exact congrArg some (le_antisymm hba (le_of_not_gt hn))

theorem choice_expansion (p : ℝ × ℝ) :
    firstMax (expand p) Finset.univ = some (choose p) := by
  unfold choose
  split_ifs with ha hb hab
  all_goals
    apply choice_of_bounds
    · intro i; fin_cases i <;> simp_all [expand] <;> linarith
    · intro i hi; fin_cases i <;> simp_all [expand] <;> linarith

def add (d : Space → ℝ × ℝ) (r : Space) : Space → ℝ × ℝ :=
  fun a => ((d a).1 + k (qr a) r * v r 1, (d a).2 + k (qr a) r * v r 2)

theorem reference_zero (r : Space) : v r 0 = 0 := by simp [v, consumer]

theorem image_snoc (xs : List Space) (r : Space) : image (xs ++ [r]) = add (image xs) r := by
  funext a
  apply Prod.ext <;>
    (change (DecisionMemory.state 0 k v qr (xs ++ [r])) a _ = _
     rw [DecisionMemory.state_snoc]
     simp [add, image, state, DecisionMemory.add, DecisionMemory.increment, reference_zero])

def program : Transducer (Space → ℝ × ℝ) Space (Option (Fin 4)) Unit where
  step d r := add d r
  out d r := some (choose (add d r r))
  obs _ := ()

theorem source_choice (xs : List Space) (r : Space) :
    source.out xs r = some (choose (image (xs ++ [r]) r)) := by
  change (DecisionMemory.source k v qr).out xs r = _
  rw [DecisionMemory.source_out 0 k v qr positive]
  change firstMax (state (xs ++ [r]) r) Finset.univ = _
  rw [← expansion]
  exact choice_expansion _

theorem independent_program (xs : List Space) (w : List Space) :
    source.fullTrace xs w = program.fullTrace (image xs) w :=
  DecidingComposition.projection_fullTrace source program image
    (fun ys r => image_snoc ys r) (fun ys r => by rw [source_choice, image_snoc]; rfl) (fun _ => rfl) xs w

theorem all_futures_iff_two_channels (xs ys : List Space) :
    (∀ w, source.fullTrace xs w = source.fullTrace ys w) ↔ image xs = image ys := by
  rw [all_futures_iff]
  exact ⟨fun h => by unfold image; rw [h], fun h => funext fun a => by
    rw [← expansion xs a, ← expansion ys a, h]⟩

theorem choose_scale (c : ℝ) (p : ℝ × ℝ) (hc : 0 < c) :
    choose (c*p.1,c*p.2) = choose p := by
  have hprod (x : ℝ) : c * x ≤ 0 ↔ x ≤ 0 :=
    ⟨fun h => by by_contra hn; exact not_le_of_gt (mul_pos hc (lt_of_not_ge hn)) h,
     fun h => mul_nonpos_of_nonneg_of_nonpos hc.le h⟩
  have hs : c * p.1 + c * p.2 ≤ 0 ↔ p.1 + p.2 ≤ 0 := by rw [← mul_add]; exact hprod _
  simp only [choose, hprod, hs]

theorem normalized_coordinate (r : Space) (i : Fin 4) :
    (z r) i = (Real.sqrt (1 + ‖r‖^2))⁻¹ * r i := by
  simp [z, prepared, NormalizedRecordAdmission.normalize, Homeomorph.unitBall_apply_coe,
    OpenPartialHomeomorph.univUnitBall_apply]

/-- Arbitrary raw records at this admitted read, not a four-example lookup. -/
theorem one_record_choice (r : Space) : source.out [r] 0 = some (choose (r 1,r 3)) := by
  rw [source_choice]
  let c := k 0 r * (Real.sqrt (1 + ‖r‖ ^ 2))⁻¹
  have hc : 0 < c := mul_pos (positive 0 r) (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  have hi : image ([r] ++ [0]) 0 = (c * r 1, c * r 3) := by
    simp [image, state, DecisionMemory.state, DecisionMemory.contrast,
      QueryMemory.build, QueryMemory.add, QueryMemory.zero, qr, coord,
      z_zero, v, consumer, normalized_coordinate, c, mul_assoc]
  rw [hi, choose_scale c (r 1, r 3) hc]

def raw (a b : ℝ) : Space := WithLp.toLp 2 ![0, a, 0, b]

def winnerRecord (i : Fin 4) : Space := ![raw (-1) (-1), raw 1 (-2), raw (-1) 2, raw 1 1] i

theorem every_winner_attained (i : Fin 4) : source.out [winnerRecord i] 0 = some i := by
  rw [one_record_choice]
  fin_cases i <;> (simp [winnerRecord, raw]; norm_num [choose])

end
end VerificationKernel.Mechanics.Calibration.SourceImageMemoryControls

end

section

namespace VerificationKernel.Mechanics.Calibration.DecisionValueMemoryControls
open VerificationKernel.Mechanics.Recovered QueryMemory SharedRecordProbes NormalizedRecordAdmission
open DecisionMemoryControls
noncomputable section

def consumer : Space →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi (fun i => coord 0 + (LinearMap.proj i).comp SourceImageMemoryControls.consumer)

def v (r : Space) : Fin 4 → ℝ := consumer (z r)

def gap : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (1 : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (0 : Fin 4)

def absolute : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1 : Fin 4)

def cancelled : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  2 • LinearMap.proj (0 : Fin 4) - 2 • LinearMap.proj (1 : Fin 4) -
    LinearMap.proj (2 : Fin 4) + LinearMap.proj (3 : Fin 4)

def source (l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) := DecisionValueMemory.source k v l qr (fun _ => 0)

theorem payload (r : Space) (i : Fin 4) : v r i = qr r + SourceImageMemoryControls.v r i := rfl

theorem centered_state (xs : List Space) :
    DecisionMemory.state 0 k v qr xs = SourceImageMemoryControls.state xs := by
  funext a i
  change DecisionMemory.contrast 0 k v xs (qr a) i =
    DecisionMemory.contrast 0 k SourceImageMemoryControls.v xs (qr a) i
  induction xs with
  | nil => rfl
  | cons r xs ih =>
      simp only [DecisionMemory.contrast, build, add] at ih ⊢
      rw [payload, payload, SourceImageMemoryControls.reference_zero]
      linarith

theorem ready : SourceImageMemory.Ready (0 : Space) LinearMap.id (coord 0)
    keys consumer addressing 0 (0 : Fin 4) := fun a => by
  obtain ⟨b, hq, hn, hcomp⟩ := SourceImageMemoryControls.ready a
  refine ⟨b, hq, fun i => by
    change v b i = v b 0; rw [payload, payload]; exact congrArg (fun t => qr b + t) (hn i), ?_⟩
  have he : SourceImageMemory.readMap LinearMap.id consumer (0 : Fin 4) =
      SourceImageMemory.readMap LinearMap.id SourceImageMemoryControls.consumer 0 := by
    ext u i; simp [SourceImageMemory.readMap, SourceImageMemory.centered, consumer]
  simpa only [SourceImageMemory.Compensates, he] using hcomp

theorem midpoints : MidpointMemory.AdmitsMidpoints (0 : Fin 4) k v qr :=
  SourceImageMemory.admits_midpoints 0 LinearMap.id (coord 0) keys consumer
    addressing 0 (fun q => q ^ 2) 0 ready

/-- Reuse actual normalized paired records, retaining all shared source roles. -/
theorem value_pairs (l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hu : ∀ q : ℝ, l (consumer (direction q ![0,1,0])) ≠ 0) :
    ∀ a : Space, ∃ b : Space, qr b = qr a ∧
      k (qr a) a = k (qr a) b ∧ l (v a) ≠ l (v b) := by
  let C : Space →ₗ[ℝ] (Unit → ℝ) := LinearMap.pi (fun _ => l.comp consumer)
  have sep : NormalizedMemory.Separates 0 LinearMap.id (coord 0) keys C addressing 0 := fun a =>
    ⟨direction (qr a) ![0, 1, 0], (), by simp [direction, coord],
      by simp [address, keys, addressing, direction, coord, qr, z], hu (qr a)⟩
  intro a
  obtain ⟨b, _, h⟩ := NormalizedMemory.source_pairs 0 LinearMap.id (coord 0)
    keys C addressing 0 (fun q => q ^ 2) sep a
  exact ⟨b, h⟩

theorem gap_pairs : ∀ a : Space, ∃ b : Space, qr b = qr a ∧
    k (qr a) a = k (qr a) b ∧ gap (v a) ≠ gap (v b) :=
  value_pairs gap fun _ => by
    norm_num [gap, consumer, SourceImageMemoryControls.consumer, direction, coord]

theorem absolute_pairs : ∀ a : Space, ∃ b : Space, qr b = qr a ∧
    k (qr a) a = k (qr a) b ∧ absolute (v a) ≠ absolute (v b) :=
  value_pairs absolute fun _ => by
    norm_num [absolute, consumer, SourceImageMemoryControls.consumer, direction, coord]

theorem gap_gain : DecisionValueMemory.commonGain gap = 0 := by
  norm_num [DecisionValueMemory.commonGain, gap]

theorem absolute_gain : DecisionValueMemory.commonGain absolute ≠ 0 := by
  norm_num [DecisionValueMemory.commonGain, absolute]

theorem gap_future_iff (xs ys : List Space) :
    (∀ w, (source gap).fullTrace xs w = (source gap).fullTrace ys w) ↔
      DecisionValueMemory.contrastMass 0 (AccessibleMemory.pull qr (build k v xs)) =
        DecisionValueMemory.contrastMass 0 (AccessibleMemory.pull qr (build k v ys)) :=
  DecisionValueMemory.future_iff_contrast_mass 0 k v gap qr (fun _ => 0)
    positive midpoints gap_pairs gap_gain xs ys

theorem absolute_future_iff (xs ys : List Space) :
    (∀ w, (source absolute).fullTrace xs w = (source absolute).fullTrace ys w) ↔
      AccessibleMemory.pull qr (build k v xs) = AccessibleMemory.pull qr (build k v ys) :=
  DecisionValueMemory.future_iff_full_field 0 k v absolute qr (fun _ => 0)
    positive midpoints absolute_pairs absolute_gain xs ys

theorem replacement_program (l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (xs w : List Space) :
    (source l).fullTrace xs w =
      (DecisionValueMemory.program 0 k v l qr (fun _ => 0)).fullTrace
        (DecisionValueMemory.state 0 k v l qr xs) w :=
  DecisionValueMemory.source_trace 0 k v l qr (fun _ => 0) positive xs w

theorem gap_replacement (xs w : List Space) :
    (source gap).fullTrace xs w =
      (DecisionValueMemory.gapProgram 0 k v gap qr (fun _ => 0)).fullTrace
        (DecisionValueMemory.contrastMass 0 (AccessibleMemory.pull qr (build k v xs))) w :=
  DecisionValueMemory.gap_program_trace 0 k v gap qr (fun _ => 0) positive gap_gain xs w

/-- The prior readable decision tree applies to every admitted original history. -/
theorem complete_choice (l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (xs : List Space) (r : Space) :
    ((source l).out xs r).1 =
      some (SourceImageMemoryControls.choose (SourceImageMemoryControls.image (xs ++ [r]) r)) := by
  change (DecisionMemory.source k v qr).out xs r = _
  rw [DecisionMemory.source_out 0 k v qr positive]
  change firstMax (DecisionMemory.state 0 k v qr (xs ++ [r]) r) Finset.univ = _
  rw [centered_state, ← SourceImageMemoryControls.expansion]
  exact SourceImageMemoryControls.choice_expansion _

theorem cancelled_payload (r : Space) : cancelled (v r) = 0 := by
  simp [cancelled, v, consumer, SourceImageMemoryControls.consumer, coord]
  ring

theorem cancelled_futures (xs ys : List Space) :
    (∀ w, (source cancelled).fullTrace xs w = (source cancelled).fullTrace ys w) ↔
      SourceImageMemoryControls.state xs = SourceImageMemoryControls.state ys := by
  unfold source
  rw [DecisionValueMemory.constant_future_iff 0 k v cancelled qr (fun _ => 0)
    positive midpoints 0 cancelled_payload, centered_state, centered_state]

theorem cancelled_pairs_refused : ¬ (∀ a : Space, ∃ b : Space, qr b = qr a ∧
    k (qr a) a = k (qr a) b ∧ cancelled (v a) ≠ cancelled (v b)) := fun h => by
  obtain ⟨_, _, _, hne⟩ := h 0
  exact hne (by rw [cancelled_payload, cancelled_payload])

theorem zero_payload : v (0 : Space) = 0 := by simp [v, z_zero]

theorem same_choice_with_different_mass (w : List Space) :
    (DecisionMemory.source k v qr).fullTrace [0] w =
      (DecisionMemory.source k v qr).fullTrace [0,0] w := by
  apply DecisionMemory.state_preserves_futures 0 k v qr positive
  funext a i
  simp [DecisionMemory.state, DecisionMemory.contrast, build, add, zero, zero_payload]

/-- Exact source binding reuses the paid numerical counterexample. -/
theorem gap_output_old (xs : List Space) (r : Space) :
    ((source gap).out xs r).2 () =
      response (build k DecisionMemoryControls.v (xs ++ [r])) (qr r) 1 := by
  change ((DecisionValueMemory.source k v gap qr (fun _ => 0)).out xs r).2 () = _
  rw [DecisionValueMemory.scalar_output, EndogenousMemory.source_output]
  have he : DecisionValueMemory.scalar gap v =
      DecisionValueMemory.scalar (LinearMap.proj (1 : Fin 3)) DecisionMemoryControls.v := by
    funext s u
    simp [DecisionValueMemory.scalar, gap, v, consumer, SourceImageMemoryControls.consumer,
      DecisionMemoryControls.v, DecisionMemoryControls.consumer, coord]
  rw [he, DecisionValueMemory.project_build]
  simp [DecisionValueMemory.project, QueryMemory.response]

theorem mass_changes_gap : ((source gap).out [0] half).2 () = 1/4 ∧
    ((source gap).out [0,0] half).2 () = 1/6 := by
  have hq : qr half = 0 := (atValue_roles (1 / 2) (by norm_num)).1
  rw [gap_output_old, gap_output_old, hq]
  exact numerical_scores_not_preserved

/-- Same preparation and actual role assignment, with only the query-coordinate changed. -/
def atCommon (t : ℝ) (ht : ‖t‖ < 1) : Space :=
  (Homeomorph.unitBall (E := Space)).symm
    ⟨PiLp.single 2 (0 : Fin 4) t, mem_ball_zero_iff.mpr (by simpa using ht)⟩

theorem common_prepared (t : ℝ) (ht : ‖t‖ < 1) :
    z (atCommon t ht) = PiLp.single 2 (0 : Fin 4) t := by
  simp [z, prepared, NormalizedRecordAdmission.normalize, atCommon]

theorem common_weight (t : ℝ) (ht : ‖t‖ < 1) (q : ℝ) :
    k q (atCommon t ht) = Real.exp (q^2) := by
  simp [k, weight, common_prepared, address, keys, addressing, coord]

theorem common_payload (t : ℝ) (ht : ‖t‖ < 1) : v (atCommon t ht) = fun _ => t :=
  funext fun i => by
    fin_cases i <;> simp [v, consumer, common_prepared, SourceImageMemoryControls.consumer, coord]

def plus : Space := atCommon (1 / 2) (by norm_num)

def minus : Space := atCommon (-1 / 2) (by norm_num)

theorem common_gap_futures (w : List Space) :
    (source gap).fullTrace [plus] w = (source gap).fullTrace [minus] w := by
  apply (gap_future_iff [plus] [minus]).mpr
  refine Prod.ext (funext fun a => funext fun i => ?_) (funext fun a => ?_)
  · simp [DecisionValueMemory.contrastMass, AccessibleMemory.pull, build, add, zero,
      plus, minus, common_payload, common_weight]
  · simp [DecisionValueMemory.contrastMass, AccessibleMemory.pull, build, add, zero,
      plus, minus, common_weight]

theorem common_changes_absolute : ((source absolute).out [plus] 0).2 () = 1/4 ∧
    ((source absolute).out [minus] 0).2 () = -1/4 := by
  have hq : qr (0 : Space) = 0 := by simp [qr, z_zero]
  norm_num [source, DecisionValueMemory.source, response, build, add, zero, absolute,
    hq, zero_weight, zero_payload, plus, minus, common_weight, common_payload]

theorem common_absolute_futures_refused :
    ¬ (∀ w, (source absolute).fullTrace [plus] w = (source absolute).fullTrace [minus] w) := by
  intro h
  have he := congrArg (fun t => t.2.head?.map (fun p => p.1.2 ())) (h [0])
  simp only [Transducer.fullTrace, Transducer.trace, List.head?_cons, Option.map_some] at he
  rw [common_changes_absolute.1, common_changes_absolute.2] at he
  norm_num at he

end
end VerificationKernel.Mechanics.Calibration.DecisionValueMemoryControls

end
