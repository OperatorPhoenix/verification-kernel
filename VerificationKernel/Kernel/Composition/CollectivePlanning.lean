import VerificationKernel.Kernel.Composition.Progress
import VerificationKernel.Kernel.Composition.ResourceChoice
import VerificationKernel.Kernel.Composition.SharedResponse
import Mathlib.Logic.Relation

/-!
# Collective Planning

Eliminate and reassemble local choices on a common resource and live state.
-/

section

/-! Exact conditional elimination with retained ties and a shared nonlinear
consumer. A summary may discard private choices only when every extension has
the same added cost and eligibility at that boundary. The attaining action,
not merely its value, is retained for the actual successor. -/
namespace VerificationKernel.Mechanics.Recovered.CollectiveElimination

def Dominates {A : Type*} (cost : A → ℝ) (rank : A → ℕ) (x y : A) : Prop :=
  cost x ≤ cost y ∧ (cost x = cost y → rank x ≤ rank y)

theorem dominates_refl {A : Type*} (cost : A → ℝ) (rank : A → ℕ) (x : A) :
    Dominates cost rank x x := ⟨le_refl _,fun _ => le_refl _⟩

theorem dominates_trans {A : Type*} {cost : A → ℝ} {rank : A → ℕ} {x y z : A}
    (hxy : Dominates cost rank x y) (hyz : Dominates cost rank y z) :
    Dominates cost rank x z := by
  refine ⟨hxy.1.trans hyz.1,fun he => ?_⟩
  have h₁ : cost x = cost y := by linarith [hxy.1,hyz.1]
  have h₂ : cost y = cost z := by linarith [hxy.1,hyz.1]
  exact (hxy.2 h₁).trans (hyz.2 h₂)

theorem dominates_same {A : Type*} {cost : A → ℝ} {rank : A → ℕ} {x y : A}
    (injective : Function.Injective rank)
    (hxy : Dominates cost rank x y) (hyx : Dominates cost rank y x) : x = y := by
  have he := le_antisymm hxy.1 hyx.1
  apply injective
  exact le_antisymm (hxy.2 he) (hyx.2 he.symm)

/-- A common extension preserves the complete first-minimum relation. Natural
rank encodes the original action order; a native implementation must preserve
that order without rounding a large rank into a floating-point scalar. -/
theorem common_extension {A B : Type*} (cost : A → ℝ) (rank : A → ℕ)
    (outCost : B → ℝ) (outRank : B → ℕ) (extend : A → B)
    (x y : A) (added : ℝ) (base digit : ℕ)
    (cx : outCost (extend x) = cost x + added)
    (cy : outCost (extend y) = cost y + added)
    (rx : outRank (extend x) = base*rank x + digit)
    (ry : outRank (extend y) = base*rank y + digit)
    (h : Dominates cost rank x y) :
    Dominates outCost outRank (extend x) (extend y) := by
  constructor
  · rw [cx,cy]
    linarith [h.1]
  · intro he
    have hc : cost x = cost y := by rw [cx,cy] at he; linarith
    rw [rx,ry]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left base (h.2 hc)) digit

def Covers {A K : Type*} (boundary : A → K) (cost : A → ℝ) (rank : A → ℕ)
    (kept original : Set A) : Prop :=
  ∀ x ∈ original, ∃ y ∈ kept, boundary y = boundary x ∧ Dominates cost rank y x

theorem covers_trans {A K : Type*} {boundary : A → K} {cost : A → ℝ}
    {rank : A → ℕ} {a b c : Set A}
    (hab : Covers boundary cost rank a b) (hbc : Covers boundary cost rank b c) :
    Covers boundary cost rank a c := by
  intro x hx
  obtain ⟨y,hy,hb,hd⟩ := hbc x hx
  obtain ⟨z,hz,hb',hd'⟩ := hab y hy
  exact ⟨z,hz,hb'.trans hb,dominates_trans hd' hd⟩

/-- Exact pruning commutes with all admitted extensions only when both
eligibility and dominance transport along the SAME retained boundary. -/
theorem extend_cover {A B K L E : Type*}
    (boundary : A → K) (cost : A → ℝ) (rank : A → ℕ)
    (outBoundary : B → L) (outCost : B → ℝ) (outRank : B → ℕ)
    (extend : A → E → B) (allowedExtension : K → E → Prop) (kept original : Set A)
    (cover : Covers boundary cost rank kept original)
    (boundary_law : ∀ x y e, boundary x = boundary y →
      outBoundary (extend x e) = outBoundary (extend y e))
    (dominance_law : ∀ x y e, boundary x = boundary y →
      Dominates cost rank x y → Dominates outCost outRank (extend x e) (extend y e)) :
    Covers outBoundary outCost outRank
      {z | ∃ x ∈ kept, ∃ e, allowedExtension (boundary x) e ∧ z = extend x e}
      {z | ∃ x ∈ original, ∃ e, allowedExtension (boundary x) e ∧ z = extend x e} := by
  rintro z ⟨x,hx,e,ha,rfl⟩
  obtain ⟨y,hy,hb,hd⟩ := cover x hx
  refine ⟨extend y e,⟨y,hy,e,?_,rfl⟩,boundary_law y x e hb,dominance_law y x e hb hd⟩
  simpa [hb] using ha

/-- A minimum over an attained covering frontier is a minimum over EVERY
original rival. No global roster is needed in the executing algorithm. -/
theorem frontier_complete {A K : Type*} {boundary : A → K} {cost : A → ℝ}
    {rank : A → ℕ} {kept original : Set A} {winner : A}
    (cover : Covers boundary cost rank kept original)
    (best : ∀ x ∈ kept, Dominates cost rank winner x) :
    ∀ x ∈ original, Dominates cost rank winner x := by
  intro x hx
  obtain ⟨y,hy,_,hd⟩ := cover x hx
  exact dominates_trans (best y hy) hd

/-- The owned complete fold can discharge the scalar part of the frontier
selection; its original tie order must encode the retained action ordering. -/
theorem owned_fold_minimum (score : ℕ → ℝ) (eligible : ℕ → Prop)
    [DecidablePred eligible] (n k : ℕ)
    (selected : ComponentChoiceFold.run score eligible n = some k) :
    ∀ i < n, eligible i → Dominates score id k i := by
  have hp := ComponentChoiceFold.complete_first_minimum score eligible n
  rw [selected] at hp
  rcases hp with ⟨_,_,hm,ht⟩
  intro i hi he
  exact ⟨hm i hi he,ht i hi he⟩

def jointCost (localCost aggregate suffixCost suffixAggregate drive threshold weight : ℝ) : ℝ :=
  localCost + suffixCost + weight * max 0 (drive + aggregate + suffixAggregate - threshold)^2

theorem same_aggregate_dominance (cx cy ax ay tail tailAggregate d t weight : ℝ)
    (same : ax = ay) (better : cx ≤ cy) :
    jointCost cx ax tail tailAggregate d t weight ≤
      jointCost cy ay tail tailAggregate d t weight := by
  subst ay
  unfold jointCost
  linarith

/-- Permanent obstruction: a smaller prefix value cannot justify discarding
a different shared aggregate. The same suffix reverses their order. -/
theorem omitted_aggregate_changes_winner :
    (0 : ℝ) < 1 ∧ jointCost 1 (-1) 0 2 0 1 4 < jointCost 0 1 0 2 0 1 4 := by
  norm_num [jointCost]

theorem preserved_choice_preserves_update {A Q : Type*} (update : A → Q) (x y : A)
    (same : x = y) : update x = update y := congrArg update same

end VerificationKernel.Mechanics.Recovered.CollectiveElimination

end

section

/-! Bounded response-parameter identification from actual selected feedback.
This is a declared quantized construction, not a discretization of a learned
continuous source. A constant observed target and sufficient selected samples
are explicit premises. Unobserved coordinates do not acquire knowledge. -/
namespace VerificationKernel.Mechanics.Recovered.CollectiveAdaptation

def update (estimate observed : ℕ) : ℕ :=
  if estimate < observed then estimate+1
  else if observed < estimate then estimate-1 else estimate

def error (estimate target : ℕ) : ℕ := estimate-target + (target-estimate)

theorem update_bound (estimate observed bound : ℕ)
    (he : estimate ≤ bound) (ho : observed ≤ bound) : update estimate observed ≤ bound := by
  unfold update
  split_ifs <;> omega

theorem error_zero (estimate target : ℕ) : error estimate target = 0 ↔ estimate = target := by
  unfold error
  omega

theorem exact_error_step (estimate target : ℕ) :
    error (update estimate target) target = error estimate target - 1 := by
  unfold update error
  split_ifs <;> omega

theorem actual_adjustment (estimate target : ℕ) (different : estimate ≠ target) :
    update estimate target ≠ estimate := by
  unfold update
  split_ifs <;> omega

def learn (target initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | n+1 => update (learn target initial n) target

theorem selected_sample_error (target initial n : ℕ) :
    error (learn target initial n) target = error initial target - n := by
  induction n with
  | zero => simp [learn]
  | succ n ih =>
    rw [learn,exact_error_step,ih]
    omega

theorem finite_identification (target initial n : ℕ) (samples : error initial target ≤ n) :
    learn target initial n = target := by
  apply (error_zero _ _).mp
  rw [selected_sample_error]
  omega

theorem stays_admitted (target initial bound n : ℕ)
    (ht : target ≤ bound) (hi : initial ≤ bound) : learn target initial n ≤ bound := by
  induction n with
  | zero => exact hi
  | succ n ih => exact update_bound _ _ _ ih ht

theorem unselected_coordinate {J : Type*} (estimate observed : J → ℕ)
    (selected : J → Bool) (j : J) (off : selected j = false) :
    (if selected j then update (estimate j) (observed j) else estimate j) = estimate j := by
  simp [off]

/-- Admission of every possible estimate preserves a strict singleton reward
margin throughout learning; one good estimate is not enough. -/
theorem uniform_progress_margin (reward bound estimate : ℕ)
    (whole_family : bound+2 < reward) (admitted : estimate ≤ bound) :
    estimate+2 < reward := by omega

/-- Identification has a decision consequence only through the actual score
law and complete minimum. The true costs are not inputs to earlier choices. -/
theorem identified_minimum {A : Type*} (estimated actual : A → ℝ) (chosen : A)
    (identified : ∀ a, estimated a = actual a)
    (complete : ∀ a, estimated chosen ≤ estimated a) :
    ∀ a, actual chosen ≤ actual a := by
  intro a
  simpa only [identified] using complete a

end VerificationKernel.Mechanics.Recovered.CollectiveAdaptation

end

section

/-! Requirements-derived parameter regions for the shared rectified-square
field, and the connection constraints induced by required shared responses.
These are complete all-cardinality comparisons, not fits to successful runs.
Concrete resource feasibility and numerical correspondence remain separate. -/
namespace VerificationKernel.Mechanics.Recovered.CollectiveSynthesis

noncomputable def cost (benefit weight : ℝ) (threshold count : ℕ) : ℝ :=
  -benefit*(count:ℝ) + weight*(max 0 ((count:ℝ)-(threshold:ℝ)))^2

theorem threshold_unique (benefit weight : ℝ) (threshold k : ℕ)
    (positive : 0 < benefit) (small : benefit < weight) (other : k ≠ threshold) :
    cost benefit weight threshold threshold < cost benefit weight threshold k := by
  have hw : 0 < weight := lt_trans positive small
  by_cases hk : k ≤ threshold
  · have hkn : k < threshold := by omega
    have hr : (k:ℝ) < (threshold:ℝ) := by exact_mod_cast hkn
    simp only [cost,sub_self,max_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    rw [max_eq_left (by linarith)]
    have hp := mul_pos positive (sub_pos.mpr hr)
    nlinarith
  · have hn : threshold+1 ≤ k := by omega
    have hr : (threshold:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hn
    simp only [cost,sub_self,max_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    rw [max_eq_right (by linarith)]
    have hm : 0 ≤ weight*((k:ℝ)-(threshold:ℝ)-1) := mul_nonneg (le_of_lt hw) (by linarith)
    have hb : 0 < weight*((k:ℝ)-(threshold:ℝ))-benefit := by linarith
    have hp := mul_pos (show 0 < (k:ℝ)-(threshold:ℝ) by linarith) hb
    nlinarith

theorem next_threshold_unique (benefit weight : ℝ) (threshold k : ℕ)
    (weight_pos : 0 < weight) (low : weight < benefit) (high : benefit < 3*weight)
    (other : k ≠ threshold+1) :
    cost benefit weight threshold (threshold+1) < cost benefit weight threshold k := by
  have center : cost benefit weight threshold (threshold+1) =
      -benefit*((threshold:ℝ)+1)+weight := by
    simp [cost,Nat.cast_add,Nat.cast_one]
  rw [center]
  by_cases hk : k ≤ threshold
  · have hr : (k:ℝ) ≤ (threshold:ℝ) := by exact_mod_cast hk
    unfold cost
    rw [max_eq_left (by linarith)]
    have hp : 0 ≤ benefit*((threshold:ℝ)-(k:ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hn : threshold+2 ≤ k := by omega
    have hr : (threshold:ℝ)+2 ≤ (k:ℝ) := by exact_mod_cast hn
    unfold cost
    rw [max_eq_right (by linarith)]
    have hm : 0 ≤ weight*((k:ℝ)-(threshold:ℝ)-2) :=
      mul_nonneg (le_of_lt weight_pos) (by linarith)
    have hb : 0 < weight*((k:ℝ)-(threshold:ℝ)+1)-benefit := by linarith
    have hp := mul_pos (show 0 < (k:ℝ)-(threshold:ℝ)-1 by linarith) hb
    nlinarith

def IntegerFamily (maximum weight initialBenefit : ℕ) : Prop :=
  maximum < initialBenefit ∧ initialBenefit < maximum+weight ∧
  weight < initialBenefit ∧ initialBenefit < 3*weight

theorem integer_family_interval (maximum weight initialBenefit : ℕ) :
    IntegerFamily maximum weight initialBenefit ↔
      max (maximum+1) (weight+1) ≤ initialBenefit ∧
      initialBenefit+1 ≤ min (maximum+weight) (3*weight) := by
  unfold IntegerFamily
  omega

theorem integer_family_exists (maximum weight : ℕ) :
    (∃ benefit, IntegerFamily maximum weight benefit) ↔
      max (maximum+1) (weight+1)+1 ≤ min (maximum+weight) (3*weight) := by
  constructor
  · rintro ⟨b,hb⟩
    rw [integer_family_interval] at hb
    omega
  · intro h
    exact ⟨max (maximum+1) (weight+1), (integer_family_interval _ _ _).mpr ⟨le_refl _,h⟩⟩

/-- The requirement has no solution in this family when no response change
is available. This is a certified class obstruction, not a failed search. -/
theorem zero_learning_range_obstruction (weight benefit : ℕ) :
    ¬ IntegerFamily 0 weight benefit := by
  unfold IntegerFamily
  omega

theorem whole_parameter_progress (maximum weight benefit estimate : ℕ)
    (family : IntegerFamily maximum weight benefit) (bound : estimate ≤ maximum) :
    estimate+2 < benefit+2 := by
  have := family.1
  omega

/-- Mathlib's generated equivalence, applied to one declared connection
requirement. This reuses the closure mechanism rather than inventing another
notion of component identity. -/
theorem required_connections {I G : Type*} (required : I → I → Prop) (group : I → G)
    (bind : ∀ x y, required x y → group x = group y) {x y : I}
    (chain : Relation.EqvGen required x y) : group x = group y := by
  induction chain with
  | rel x y h => exact bind x y h
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem required_separation_obstruction {I G : Type*}
    (required : I → I → Prop) (group : I → G)
    (bind : ∀ x y, required x y → group x = group y) {x y : I}
    (chain : Relation.EqvGen required x y) (separate : group x ≠ group y) : False :=
  separate (required_connections required group bind chain)

/-- On a three-member source probe each group contributes only if it carries
all three shared members. Proper subgroups have exactly zero nonlinear field.
The incidence reader must bind `count` to that original shared membership. -/
theorem triple_group_field (weight : ℝ) (count : ℕ) (bounded : count ≤ 3) :
    weight*(max (0:ℝ) ((count:ℝ)-2))^2 = if count = 3 then weight else 0 := by
  interval_cases count <;> norm_num

end VerificationKernel.Mechanics.Recovered.CollectiveSynthesis

end

section

/-! Live supply and service envelopes at a common state. The stock balance is
the owned weighted-transfer law. The new join makes the busy/empty distinction
explicit and derives backlog/completion conditions for continuing arrivals.
Source-selected discharge, availability and all arrival envelopes remain
concrete applicability obligations; no environmental fairness is invented. -/
namespace VerificationKernel.Mechanics.Recovered.CollectiveContinuation
open scoped BigOperators
open ComponentProgress

section Stock
variable {J : Type*} [Fintype J]

theorem live_discharge (w before after spent spawned supplied : J → ℕ) (d : ℕ)
    (balance : ∀ j, after j + spent j = before j + spawned j + supplied j)
    (productive : creditTotal w spent = creditTotal w spawned + d) :
    creditTotal w after + d = creditTotal w before + creditTotal w supplied := by
  have h := transfer_with_supply w before after spent spawned supplied balance
  omega

theorem retained_stock (before after spent spawned supplied : J → ℕ) (j : J)
    (balance : after j + spent j = before j + spawned j + supplied j)
    (idle : spent j = 0) : before j ≤ after j := by omega

end Stock

theorem cumulative_discharge (H arrival discharge : ℕ → ℕ)
    (step : ∀ t, H (t+1) + discharge t = H t + arrival t) (n : ℕ) :
    H n + (∑ t ∈ Finset.range n, discharge t) =
      H 0 + (∑ t ∈ Finset.range n, arrival t) := by
  have h := history_account H discharge (fun _ => 0) (fun _ => 0) arrival
    (fun t => by simpa using (step t).symm) n
  simpa using h

/-- If the stock empties during a window, only the window's supplied work can
remain; otherwise the guaranteed service removes at least one net unit. -/
theorem service_window (H A D : ℕ → ℕ) (n b : ℕ)
    (account : ∀ t ≤ n, H t + D t = H 0 + A t)
    (discharge_mono : ∀ t ≤ n, D t ≤ D n)
    (arrivals : A n ≤ b)
    (busy_service : (∀ t ≤ n, 0 < H t) → b+1 ≤ D n) :
    H n ≤ max b (H 0 - 1) := by
  by_cases busy : ∀ t ≤ n, 0 < H t
  · have hs := busy_service busy
    have ha := account n (le_refl n)
    omega
  · push Not at busy
    obtain ⟨t, ht, he⟩ := busy
    have hi := account t ht
    have hn := account n (le_refl n)
    have hm := discharge_mono t ht
    omega

theorem window_backlog (H : ℕ → ℕ) (b : ℕ)
    (step : ∀ t, H (t+1) ≤ max b (H t - 1)) (n : ℕ) :
    H n ≤ max (H 0) b := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    exact (step n).trans (max_le (le_max_right _ _) ((Nat.sub_le _ _).trans ih))

theorem window_drop_above (H : ℕ → ℕ) (b t : ℕ)
    (step : H (t+1) ≤ max b (H t - 1)) (high : b < H t) :
    H (t+1) < H t := by omega

/-- An interval cannot remain busy when certified service exceeds initial
work plus all supplied work. This is not a sampled-state fairness assertion. -/
theorem service_forces_empty (H A D : ℕ → ℕ) (n s : ℕ)
    (account : H n + D n = H 0 + A n)
    (busy_service : (∀ t ≤ n, 0 < H t) → s ≤ D n)
    (excess : H 0 + A n < s) : ∃ t ≤ n, H t = 0 := by
  by_contra hn
  have busy : ∀ t ≤ n, 0 < H t := by
    intro t ht
    by_contra hz
    exact hn ⟨t, ht, by omega⟩
  have hs := busy_service busy
  omega

/-- Explicit completion horizon measured in the declared service windows.
Uniform use from every admitted arrival requires these envelopes there too. -/
theorem envelope_completion (H A D : ℕ → ℕ) (a sigma tau : ℕ)
    (account : ∀ n, H n + D n = H 0 + A n)
    (arrivals : ∀ n, A n ≤ a*n + sigma)
    (service : ∀ n, (∀ t ≤ n, 0 < H t) → (a+1)*n ≤ D n + tau) :
    ∃ t ≤ H 0 + sigma + tau + 1, H t = 0 := by
  let n := H 0 + sigma + tau + 1
  by_contra hn
  have busy : ∀ t ≤ n, 0 < H t := by
    intro t ht
    by_contra hz
    exact hn ⟨t, ht, by omega⟩
  have hs := service n busy
  have ha := arrivals n
  have hc := account n
  have expand : (a+1)*n = a*n + n := by ring
  rw [expand] at hs
  dsimp [n] at *
  omega

/-- A count-only reset would erase existing work. It is not an alternative
implementation of the additive arrival interface. -/
theorem busy_reset_refused (old supplied : ℕ) (h : 0 < old) :
    supplied ≠ old + supplied := by omega

/-- Bounds between service-window endpoints follow from the actual prefix
account; a small sampled backlog alone would not imply this. -/
theorem inside_window (H A D : ℕ → ℕ) (n b : ℕ)
    (account : H n + D n = H 0 + A n) (arrival : A n ≤ b) :
    H n ≤ H 0 + b := by omega

/-- Keep every service boundary in the quantified history when rate envelopes
are specified per window. Checking only window endpoints could conceal an
internal empty state and would not justify the busy-service premise. -/
theorem full_history_window_completion (H A D : ℕ → ℕ) (width a sigma tau : ℕ)
    (account : ∀ t, H t + D t = H 0 + A t)
    (arrivals : ∀ n, A (width*n) ≤ a*n + sigma)
    (service : ∀ n, (∀ t ≤ width*n, 0 < H t) →
      (a+1)*n ≤ D (width*n) + tau) :
    ∃ t ≤ width*(H 0 + sigma + tau + 1), H t = 0 := by
  let n := H 0 + sigma + tau + 1
  by_contra hn
  have busy : ∀ t ≤ width*n, 0 < H t := by
    intro t ht
    by_contra hz
    exact hn ⟨t, ht, by omega⟩
  have hs := service n busy
  have ha := arrivals n
  have hc := account (width*n)
  have expand : (a+1)*n = a*n + n := by ring
  rw [expand] at hs
  dsimp [n] at *
  omega

end VerificationKernel.Mechanics.Recovered.CollectiveContinuation

end

section

/-! Inductive exact-frontier coverage and the connected path carrier.
Native loop/source bindings remain separately checked premises. Counting here
uses the same path language, not a global executing action catalogue. -/
namespace VerificationKernel.Mechanics.Recovered.CollectiveFrontier
open CollectiveElimination

def extensions {A E K : Type*} (boundary : A → K) (extend : A → E → A)
    (allowed : K → E → Prop) (states : Set A) : Set A :=
  {z | ∃ x ∈ states, ∃ e, allowed (boundary x) e ∧ z = extend x e}

def complete {A E K : Type*} (initial : A) (boundary : ℕ → A → K)
    (extend : ℕ → A → E → A) (allowed : ℕ → K → E → Prop) : ℕ → Set A
  | 0 => {initial}
  | n+1 => extensions (boundary n) (extend n) (allowed n)
      (complete initial boundary extend allowed n)

/-- Only the retained conditional frontier is carried by the algorithm. The
proof keeps every complete original prefix as a quantified rival. -/
theorem frontier_induction {A E K : Type*} (initial : A)
    (boundary : ℕ → A → K) (cost : ℕ → A → ℝ) (rank : ℕ → A → ℕ)
    (extend : ℕ → A → E → A) (allowed : ℕ → K → E → Prop)
    (frontier : ℕ → Set A)
    (start : Covers (boundary 0) (cost 0) (rank 0) (frontier 0) {initial})
    (extension_boundary : ∀ n x y e, boundary n x = boundary n y →
      boundary (n+1) (extend n x e) = boundary (n+1) (extend n y e))
    (extension_dominance : ∀ n x y e, boundary n x = boundary n y →
      Dominates (cost n) (rank n) x y →
      Dominates (cost (n+1)) (rank (n+1)) (extend n x e) (extend n y e))
    (compression : ∀ n, Covers (boundary (n+1)) (cost (n+1)) (rank (n+1))
      (frontier (n+1)) (extensions (boundary n) (extend n) (allowed n) (frontier n))) :
    ∀ n, Covers (boundary n) (cost n) (rank n) (frontier n)
      (complete initial boundary extend allowed n) := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih =>
    apply covers_trans (compression n)
    exact extend_cover (boundary n) (cost n) (rank n) (boundary (n+1)) (cost (n+1))
      (rank (n+1)) (extend n) (allowed n) (frontier n)
      (complete initial boundary extend allowed n) ih
      (extension_boundary n) (extension_dominance n)

/-- A lexicographic comparison may run on individual bits. Encoding the whole
rank as binary32 is unnecessary and unsafe at the proposed scale. -/
theorem next_prefix_equal (p q x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
    2*p+x = 2*q+y ↔ p=q ∧ x=y := by omega

theorem next_prefix_less (p q x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
    2*p+x < 2*q+y ↔ p<q ∨ p=q ∧ x<y := by omega

def prepend (b : Bool) : List Bool ↪ List Bool :=
  ⟨List.cons b,fun _ _ h => List.cons.inj h |>.2⟩

def paths : ℕ → Bool → Finset (List Bool)
  | 0, _ => {[]}
  | n+1, true => (paths n false).map (prepend false)
  | n+1, false => (paths n false).map (prepend false) ∪ (paths n true).map (prepend true)

def counts : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 => let c := counts n; (c.1+c.2,c.1)

theorem different_heads (a b : Finset (List Bool)) :
    Disjoint (a.map (prepend false)) (b.map (prepend true)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hx
  obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hy
  have he := hu.trans hv.symm
  simp [prepend] at he

theorem path_cardinality (n : ℕ) :
    (paths n false).card = (counts n).1 ∧ (paths n true).card = (counts n).2 := by
  induction n with
  | zero => simp [paths,counts]
  | succ n ih =>
    constructor
    · rw [paths,Finset.card_union_of_disjoint (different_heads _ _)]
      simpa only [Finset.card_map,counts] using congrArg₂ (fun a b : ℕ => a+b) ih.1 ih.2
    · simpa only [paths,Finset.card_map,counts] using ih.1

theorem path32_count : (counts 32).1 = 5702887 := by decide

theorem connected_scale_carrier : 2^20 ≤ (paths 32 false).card := by
  rw [(path_cardinality 32).1,path32_count]
  norm_num

end VerificationKernel.Mechanics.Recovered.CollectiveFrontier

end

section

/-! Three original switches through each actual bus, followed by summation
over buses. This is a candidate-field dividend, not the dividend after argmin.
It derives the connection constraint used by the inverse constructor. -/
namespace VerificationKernel.Mechanics.Recovered.CollectiveConnections
open scoped BigOperators

noncomputable def pulse (weight : ℝ) (a b c : Bool) : ℝ :=
  weight * (max 0 ((if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)-2))^2

noncomputable def dividend (weight : ℝ) (a b c : Bool) : ℝ :=
  pulse weight a b c-pulse weight a b false-pulse weight a false c-
    pulse weight false b c+pulse weight a false false+
    pulse weight false b false+pulse weight false false c-pulse weight false false false

theorem bus_dividend (weight : ℝ) (a b c : Bool) :
    dividend weight a b c = if a ∧ b ∧ c then weight else 0 := by
  cases a <;> cases b <;> cases c <;> norm_num [dividend,pulse]

theorem partition_dividend {G : Type*} [Fintype G] [DecidableEq G]
    (weight : G → ℝ) (g₀ g₁ g₂ : G) :
    (∑ g, dividend (weight g) (decide (g₀=g)) (decide (g₁=g)) (decide (g₂=g))) =
      if g₀=g₁ ∧ g₁=g₂ then weight g₀ else 0 := by
  simp_rw [bus_dividend]
  by_cases h : g₀=g₁ ∧ g₁=g₂
  · obtain ⟨rfl,rfl⟩ := h
    simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro g hg
    have hn : ¬(g₀=g ∧ g₁=g ∧ g₂=g) := by
      rintro ⟨h₀,h₁,h₂⟩
      exact h ⟨h₀.trans h₁.symm,h₁.trans h₂.symm⟩
    simpa using (if_neg hn : (if g₀=g ∧ g₁=g ∧ g₂=g then weight g else 0)=0)

theorem positive_iff_shared {G : Type*} [Fintype G] [DecidableEq G]
    (weight : G → ℝ) (g₀ g₁ g₂ : G) (positive : ∀ g, 0<weight g) :
    0<(∑ g, dividend (weight g) (decide (g₀=g)) (decide (g₁=g)) (decide (g₂=g))) ↔
      g₀=g₁ ∧ g₁=g₂ := by
  rw [partition_dividend]
  split_ifs <;> simp_all

/-- Retained local linear scores cannot supply or erase this higher dividend. -/
theorem local_scores_preserve {I : Type*} [DecidableEq I]
    (field : Finset I → ℝ) (scores : I → ℝ) (switches : Finset I) (size : 2≤switches.card) :
    Deciding.interaction (ComponentOffsets.shifted field scores) switches =
      Deciding.interaction field switches :=
  ComponentOffsets.interaction_shift_higher field scores switches size

end VerificationKernel.Mechanics.Recovered.CollectiveConnections

end

section

/-! Exact response changes used by the retained-preparation and experience
contrasts. The nonlinear response remains a complete shared function. These
identities do not replace its all-rival feasible selection. -/
namespace VerificationKernel.Mechanics.Recovered.CollectiveRegimes
open scoped BigOperators

noncomputable def response {I : Type*} [Fintype I]
    (q theta a : I → ℝ) (reward : ℝ) (shared : (I → ℝ) → ℝ) : ℝ :=
  (∑ i, q i) + (∑ i, (2-2*q i-reward+theta i)*a i) + shared a

theorem preparation_shift {I : Type*} [Fintype I]
    (q theta a : I → ℝ) (reward : ℝ) (shared : (I → ℝ) → ℝ) :
    response q theta a reward shared-response (fun _ => 0) theta a reward shared =
      (∑ i, q i)-2*(∑ i, q i*a i) := by
  unfold response
  simp only [Finset.sum_const_zero,zero_add]
  have h : (∑ i, (2-2*q i-reward+theta i)*a i) =
      (∑ i, (2-2*0-reward+theta i)*a i)-2*(∑ i,q i*a i) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [h];ring

theorem observed_parameter_shift {I : Type*} [Fintype I]
    (q theta eta a : I → ℝ) (reward : ℝ) (shared : (I → ℝ) → ℝ) :
    response q eta a reward shared-response q theta a reward shared =
      ∑ i, (eta i-theta i)*a i := by
  unfold response
  have h : (∑ i, (2-2*q i-reward+eta i)*a i) =
      (∑ i, (2-2*q i-reward+theta i)*a i)+(∑ i,(eta i-theta i)*a i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [h];ring

theorem whole_score_gap (ca cb da db : ℝ) :
    (ca+da)-(cb+db)=(ca-cb)+(da-db) := by ring

end VerificationKernel.Mechanics.Recovered.CollectiveRegimes

end

section

/-! Actual arrival, selected-stage balance and nonempty service. Source-bound
phase/eligibility/update equations discharge these premises in the application.
No asynchronous mid-action event or unrestricted demand is implicit. -/
namespace VerificationKernel.Mechanics.Recovered.CollectiveLive

def admitted (h depth : ℕ) (arrival : Bool) : ℕ :=
  if h=0 ∧ arrival=true then depth else 0

def prepared (h depth : ℕ) (arrival : Bool) : ℕ := h+admitted h depth arrival

def after (h depth : ℕ) (arrival selected : Bool) : ℕ :=
  prepared h depth arrival - if selected then 1 else 0

theorem busy_refusal (h d : ℕ) (a : Bool) (busy : 0<h) :
    prepared h d a=h ∧ admitted h d a=0 := by
  simp [prepared,admitted,Nat.ne_of_gt busy]

theorem arrival_capacity (h d : ℕ) (a : Bool) (bound : h≤d) :
    prepared h d a≤d := by
  unfold prepared admitted
  split_ifs with hs
  · simp [hs.1]
  · simpa using bound

theorem stage_balance (h d : ℕ) (a s : Bool)
    (enabled : s=true → 0<prepared h d a) :
    after h d a s + (if s then 1 else 0) = h+admitted h d a := by
  cases s with
  | false => simp [after,prepared]
  | true =>
    have hp := enabled rfl
    simp only [after,↓reduceIte]
    unfold prepared at *
    omega

theorem collective_balance {I : Type*} (slots : Finset I)
    (h d : I → ℕ) (a s : I → Bool)
    (enabled : ∀ i ∈ slots, s i=true → 0<prepared (h i) (d i) (a i)) :
    (∑ i ∈ slots, after (h i) (d i) (a i) (s i)) +
      (∑ i ∈ slots, if s i then 1 else 0) =
      (∑ i ∈ slots, h i) + (∑ i ∈ slots, admitted (h i) (d i) (a i)) := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact stage_balance (h i) (d i) (a i) (s i) (enabled i hi)

theorem singleton_ramp (drive load threshold : ℝ)
    (hd : drive≤1) (hl : load≤1) (ht : 2≤threshold) :
    max 0 (drive+load-threshold)=0 := by
  apply max_eq_left
  linarith

theorem singleton_improves (q theta reward baseline drive load threshold weight : ℝ)
    (hq : 0≤q) (htheta : theta≤3) (hr : 6≤reward)
    (hd : drive≤1) (hl : load≤1) (ht : 2≤threshold) :
    baseline+(2-2*q-reward+theta)+weight*(max 0 (drive+load-threshold))^2 < baseline := by
  rw [singleton_ramp drive load threshold hd hl ht]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
  linarith

theorem complete_minimum_services {A : Type*} (cost : A → ℝ)
    (empty winner singleton : A) (available : cost singleton<cost empty)
    (complete : cost winner≤cost singleton) : winner≠empty := by
  intro he
  rw [he] at complete
  linarith

end VerificationKernel.Mechanics.Recovered.CollectiveLive

end

section

/-! From actual opportunities to continuing completion. Opportunities are a
declared environment/source premise, not a fairness claim invented by the
optimizer. The finite application records verify this premise separately. -/
namespace VerificationKernel.Mechanics.Recovered.CollectiveService
open scoped BigOperators

theorem opportunity_discharge (opportunity discharge : ℕ → ℕ) (n : ℕ)
    (actual : ∀ t < n, opportunity t ≤ discharge t) :
    (∑ t ∈ Finset.range n, opportunity t) ≤ ∑ t ∈ Finset.range n, discharge t := by
  exact Finset.sum_le_sum (fun t ht => actual t (Finset.mem_range.mp ht))

theorem completion_from_opportunities (H A D O : ℕ → ℕ) (width budget : ℕ)
    (account : ∀ t, H t + D t = H 0 + A t)
    (arrivals : ∀ n, A (width*n) ≤ budget*n)
    (opportunities : ∀ n, (budget+1)*n ≤ O (width*n))
    (actual : ∀ n, (∀ t ≤ width*n, 0 < H t) → O (width*n) ≤ D (width*n)) :
    ∃ t ≤ width*(H 0+1), H t=0 := by
  have h := CollectiveContinuation.full_history_window_completion H A D width budget 0 0
    account (by simpa using arrivals)
    (fun n hb => by simpa using (opportunities n).trans (actual n hb))
  simpa using h

/-- A pending admitted job cannot survive an empty whole stock. It may have
finished earlier and been replaced; the original job is then already done. -/
theorem covered_job_finishes (H job : ℕ → ℕ) (horizon : ℕ)
    (contained : ∀ t, job t ≤ H t)
    (completion : ∃ t ≤ horizon, H t=0) : ∃ t ≤ horizon, job t=0 := by
  obtain ⟨t,ht,hz⟩ := completion
  exact ⟨t,ht,by have := contained t; omega⟩

theorem uniform_horizon (H A D O : ℕ → ℕ) (width budget capacity : ℕ)
    (account : ∀ t, H t+D t=H 0+A t)
    (arrivals : ∀ n, A (width*n)≤budget*n)
    (opportunities : ∀ n, (budget+1)*n≤O (width*n))
    (actual : ∀ n, (∀ t≤width*n, 0<H t) → O (width*n)≤D (width*n))
    (capacity_bound : H 0≤capacity) :
    ∃ t≤width*(capacity+1), H t=0 := by
  obtain ⟨t,ht,hz⟩ := completion_from_opportunities H A D O width budget account arrivals opportunities actual
  exact ⟨t,ht.trans (Nat.mul_le_mul_left width (by omega)),hz⟩

end VerificationKernel.Mechanics.Recovered.CollectiveService

end

section

/-! Group transformers carry the same conditional frontier, not independent
child minima. Actual stage clocks preserve learned-protocol event order. -/
namespace VerificationKernel.Mechanics.Recovered.CollectiveHierarchy

inductive Group where
  | leaf : ℕ → Group
  | join : Group → Group → Group

def leaves : Group → List ℕ
  | .leaf i => [i]
  | .join a b => leaves a ++ leaves b

def execute {Q : Type*} (step : Q → ℕ → Q) : Group → Q → Q
  | .leaf i, q => step q i
  | .join a b, q => execute step b (execute step a q)

theorem ordered_group_exact {Q : Type*} (step : Q → ℕ → Q) (g : Group) (q : Q) :
    execute step g q = (leaves g).foldl step q := by
  induction g generalizing q with
  | leaf i => rfl
  | join a b ha hb => simp [execute,leaves,List.foldl_append,ha,hb]

theorem regrouping_exact {Q : Type*} (step : Q → ℕ → Q) (a b : Group)
    (same : leaves a=leaves b) (q : Q) : execute step a q=execute step b q := by
  rw [ordered_group_exact,ordered_group_exact,same]

def advance (h : ℕ) (selected : Bool) := h - if selected then 1 else 0

def serviceCount (word : List Bool) : ℕ := (word.map (fun b => if b then 1 else 0)).sum

theorem actual_stage_clock (word : List Bool) (h : ℕ) :
    word.foldl advance h = h-serviceCount word := by
  induction word generalizing h with
  | nil => simp [serviceCount]
  | cons b rest ih =>
    simp only [List.foldl_cons,ih,advance,serviceCount,List.map_cons,List.sum_cons]
    omega

def handoffCommand (h : ℕ) : ℕ := if h=4 ∨ h=2 then 1 else if h=3 then 0 else 3

theorem actual_handoff_order :
    ([4,3,2,1].map handoffCommand)=[1,0,1,3] := by decide

theorem four_selected_services_complete (word : List Bool)
    (paid : serviceCount word=4) : word.foldl advance 4=0 := by
  rw [actual_stage_clock,paid]

theorem unselected_is_identity (h : ℕ) : advance h false=h := by simp [advance]

end VerificationKernel.Mechanics.Recovered.CollectiveHierarchy

end
