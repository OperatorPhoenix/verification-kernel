import VerificationKernel.Kernel.Witnesses.SharedSupport.ConsumerAndSourceJoinControls

/-!
# Shared Support — SeparatorWitnessAndHullControls

Exact controls for separator native hierarchy decisions, witness selection policies,
and signed source-cell hulls versus global convexification.
-/

section

/-! A full source family, a valid two-leaf hierarchy, and a complete native
comparison with a retained real arithmetic contact. No learned-source run. -/
namespace VerificationKernel.Mechanics.Calibration.SeparatorNativeControl
open Finset VerificationKernel.Mechanics.Recovered
open Deciding DecidingComposition.SourceCeiling ConditionedSupport SourceJoin SeparatorHierarchy CouplingHierarchy
open SourceJoinControls
noncomputable section

def twoTree : Tree Bool univ := by
  have h : ({false} ∪ {true} : Finset Bool) = univ := by decide
  exact h ▸ Tree.join (by decide) (.leaf {false}) (.leaf {true})

def originals : Set (Bool → Bool) := Set.univ
def sourceBase : originals := ⟨fun _ => false, Set.mem_univ _⟩
def maximizingSource : originals := ⟨Bool.not, Set.mem_univ _⟩
def views (i : Bool) (x : Bool → Bool) : Bool := x i
def reads (i b : Bool) : ℝ := if i then fall b else rise b - 3

theorem full_tree_admitted : Admitted originals views twoTree := product_admitted twoTree

theorem full_support : support originals sourceBase views reads twoTree = -1 := by
  rw [support_exact originals sourceBase views reads twoTree full_tree_admitted]
  exact region_max_from_witness originals sourceBase maximizingSource _ (-1)
    (fun x _ => by
      simp only [Fintype.sum_bool, reads, views, Bool.false_eq_true, if_false, if_true]
      linarith [rise_le_one (x false), fall_le_one (x true)])
    (by norm_num [Fintype.sum_bool, maximizingSource, reads, views, rise, fall])

def score (x : Bool → Bool) (error : ℝ) (rival : Bool) : ℝ :=
  if rival then rise (x false) + fall (x true) + error else 3

/-- All four original inputs and EVERY error in the declared interval. -/
theorem native_decision (x : Bool → Bool) (error : ℝ)
    (hlo : -(1 / 4 : ℝ) ≤ error) (hhi : error ≤ 1 / 4) :
    score x error true < score x error false :=
  SeparatorHierarchy.native_all_rivals originals sourceBase views twoTree full_tree_admitted
    () (fun (_ : Bool) (_ : Unit) => reads) x (Set.mem_univ x) false (score x error)
    (univ : Finset Unit) (fun _ _ => 1) (fun _ => error) (fun _ => -(1 / 4)) (fun _ => 1 / 4)
    (fun r hr => by
      cases r
      · exact (hr rfl).elim
      · simp only [score, ConsumerSupport.envelope, finiteMaximum_const,
          Fintype.sum_bool, Fintype.sum_unique, reads, views, Bool.false_eq_true, if_false, if_true, one_mul]
        ring)
    (fun _ _ _ _ _ => hlo) (fun _ _ _ _ _ => hhi)
    (fun _ _ => by simp only [full_support, finiteMaximum_const]; norm_num [boxSupport])
    true (by decide)

end
end VerificationKernel.Mechanics.Calibration.SeparatorNativeControl

end

section

/-! Exact mathematical controls, including an entire real-source family.
No learned-source executions, measured native discrepancies, or future claims. -/
namespace VerificationKernel.Mechanics.Calibration.WitnessSelectionControls
open Finset VerificationKernel.Mechanics.Recovered
open Deciding DecidingComposition.SourceCeiling ConsumerSupport WitnessSelection
open SignedConsumerWitness ConsumerSupportControls NativeSelection
noncomputable section

def aliasB (n x : Bool) : ℝ := if x = n then 0 else 1
def aliasCost : Bool → Bool → ℝ := witnessCost () (fun _ _ => 0) aliasB

theorem alias_read_constant (x : Bool) :
    completeRead () false (fun _ _ => 0) aliasB x = -1 := by
  cases x <;> norm_num [completeRead, envelope, maximum_bool, aliasB]

theorem alias_pointwise : pointwiseBudget false false aliasCost = -1 := by
  unfold pointwiseBudget aliasCost
  simp_rw [minimum_cost_eq_read () false, alias_read_constant]
  exact finiteMaximum_const false (-1)

theorem alias_constant_budget :
    optimalBudget (fun _ : Bool => ()) (fun _ => false) (fun z => by cases z; rfl)
      false false aliasCost = 0 := by
  rw [constant_budget]
  have h (n : Bool) : finiteMaximum false (fun x => aliasCost x n) = 0 := by
    cases n <;> norm_num [maximum_bool, aliasCost, witnessCost, envelope, aliasB]
  simp_rw [h]; exact finiteMinimum_const false 0

theorem alias_identity_budget :
    optimalBudget id id (fun _ : Bool => rfl) false false aliasCost = -1 := by
  rw [identity_budget, alias_pointwise]

theorem alias_refinement_receipt :
    optimalBudget id id (fun _ : Bool => rfl) false false aliasCost ≤
      optimalBudget (fun _ : Bool => ()) (fun _ => false) (fun z => by cases z; rfl)
        false false aliasCost :=
  refinement_mono id id (fun _ => rfl) (fun _ => ()) (fun _ => false)
    (fun z => by cases z; rfl) (fun _ => ()) (fun _ => rfl) false false aliasCost

/-- The actual read is constant; the obstruction belongs to the witness class. -/
theorem alias_coarse_refusal :
    ¬∃ policy : Unit → Bool, ∀ x, aliasCost x (policy ()) ≤ -(1 / 2 : ℝ) := fun h => by
  have hb := (budget_le_iff_policy (fun _ : Bool => ()) (fun _ => false)
    (fun z => by cases z; rfl) false false aliasCost (-(1 / 2 : ℝ))).mpr h
  rw [alias_constant_budget] at hb; norm_num at hb

def headA (_ : Unit) (x : Bool) : ℝ := if x then 0 else 1
def headB (n x : Bool) : ℝ := if n then (if x then 2 else 0) else 1

theorem headroom_absorbs_local_loss :
    witnessLoss false headB true false = 1 ∧
      policyMaximum (fun _ : Bool => ()) false (witnessCost () headA headB) (fun _ => false) -
        finiteMaximum false (completeRead () false headA headB) = 0 := by
  norm_num [witnessLoss, envelope, maximum_bool, headB, headA, policyMaximum, witnessCost, completeRead]

theorem headroom_no_common_maximizer :
    ¬∃ n, ∀ x, headB n x = envelope false headB x := by
  rintro ⟨n, hn⟩; cases n
  · have h := hn true; norm_num [headB, envelope, maximum_bool] at h
  · have h := hn false; norm_num [headB, envelope, maximum_bool] at h

theorem headroom_sharp_budget :
    optimalBudget (fun _ : Bool => ()) (fun _ => false) (fun z => by cases z; rfl)
        false false (witnessCost () headA headB) =
      finiteMaximum false (completeRead () false headA headB) :=
  (budget_sharp_iff () false headA headB _ _ _ false).mpr fun _ =>
    ⟨false, fun x _ => by cases x <;> norm_num [witnessLoss, completeRead, envelope, maximum_bool, headA, headB]⟩

def positive (_ : Fin 3) (p : Bool) (_ : ℝ) : ℝ := if p then -1 else 0
def negative (r : Fin 3) (n : Bool) (x : ℝ) : ℝ := (r.val : ℝ) * (if n then -x else x)
def signSummary (x : ℝ) : Bool := if 0 ≤ x then false else true
def contactRow (r : Fin 3) (_ : Unit) : ℝ := if r = 1 then 1 else -1
def nativeScore (x e : ℝ) (r : Fin 3) : ℝ :=
  if r = 0 then 0 else completeRead false false (positive r) (negative r) x + contactRow r () * e

theorem selected_negative (r : Fin 3) (x : ℝ) :
    negative r (signSummary x) x = (r.val : ℝ) * |x| := by
  by_cases hx : 0 ≤ x
  · simp [negative, signSummary, hx, abs_of_nonneg hx]
  · simp [negative, signSummary, hx, abs_of_neg (lt_of_not_ge hx)]

theorem negative_support (r : Fin 3) (x : ℝ) :
    envelope false (negative r) x = (r.val : ℝ) * |x| := by
  rw [envelope, maximum_bool]
  simp only [negative, Bool.false_eq_true, if_false, if_true, mul_neg]
  by_cases hx : 0 ≤ x
  · rw [max_eq_left (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r.val) hx]), abs_of_nonneg hx]
  · have hp := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) r.val) (le_of_lt (lt_of_not_ge hx))
    rw [max_eq_right (by linarith), abs_of_neg (lt_of_not_ge hx)]; ring

theorem complete_absolute_read (r : Fin 3) (x : ℝ) :
    completeRead false false (positive r) (negative r) x = -(r.val : ℝ) * |x| := by
  unfold completeRead; rw [negative_support]; norm_num [envelope, maximum_bool, positive]

theorem continuous_native_all_rivals (x e : ℝ) (hx : 1 ≤ |x|)
    (he : e ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    ∀ r, r ≠ 0 → nativeScore x e r < nativeScore x e 0 := by
  apply native_witness_all_rivals false false positive negative signSummary
    (fun _ => id) (fun r _ => -(r.val : ℝ)) {y | 1 ≤ |y|} x hx 0
    (nativeScore x e) (univ : Finset Unit) contactRow (fun _ => e)
    (fun _ => -(1 / 4 : ℝ)) (fun _ => (1 / 4 : ℝ))
  · intro r hr; simp [nativeScore, hr]
  · intro y hy r _ p
    change (if p then (-1 : ℝ) else 0) - negative r (signSummary y) y ≤ -(r.val : ℝ)
    rw [selected_negative]
    have hnonneg : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
    change 1 ≤ |y| at hy; cases p <;> dsimp <;> nlinarith
  · intro _ _ _ _ _; exact he.1
  · intro _ _ _ _ _; exact he.2
  · intro r hr; fin_cases r
    · exact (hr rfl).elim
    · norm_num [finiteMaximum_const, boxSupport, contactRow, Fin.ext_iff]
    · norm_num [finiteMaximum_const, boxSupport, contactRow, Fin.ext_iff]

theorem continuous_native_selection (x e : ℝ) (hx : 1 ≤ |x|)
    (he : e ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    firstMax (nativeScore x e) univ = some 0 :=
  firstMax_eq_of_strict (nativeScore x e) univ 0 (mem_univ 0)
    (fun r _ hr => continuous_native_all_rivals x e hx he r hr)

def finiteScore (x : Bool) (e : ℝ) (r : Fin 3) : ℝ :=
  if r = 0 then 0 else completeRead () false (fun _ _ => 0) aliasB x + contactRow r () * e

theorem optimal_budget_native_connection (x : Bool) (e : ℝ)
    (he : e ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    ∀ r, r ≠ 0 → finiteScore x e r < finiteScore x e 0 := by
  apply native_optimal_all_rivals () false (fun _ _ _ => 0) (fun _ => aliasB)
    id id (fun _ => rfl) false x (fun _ => -1) 0 (finiteScore x e)
    (univ : Finset Unit) contactRow (fun _ => e)
    (fun _ => -(1 / 4 : ℝ)) (fun _ => (1 / 4 : ℝ))
  · intro r hr; simp [finiteScore, hr]
  · intro _ _; exact le_of_eq alias_identity_budget
  · intro _ _ _ _ _; exact he.1
  · intro _ _ _ _ _; exact he.2
  · intro r hr; fin_cases r
    · exact (hr rfl).elim
    · norm_num [boxSupport, contactRow, Fin.ext_iff]
    · norm_num [boxSupport, contactRow, Fin.ext_iff]

end
end VerificationKernel.Mechanics.Calibration.WitnessSelectionControls

end

section

/-! Four original corners, complete |s|-|t| consumer, safe source-cell hulls,
and an unsafe globally convexified point. These are exact mathematical controls,
not learned-source/model executions or native hardware admissions. -/
namespace VerificationKernel.Mechanics.Calibration.SignedSourceHullControls
open Finset VerificationKernel.Mechanics.Recovered SignedSourceHull SignedSourceMixture
open ConsumerSupport SignedConsumerWitness DecidingComposition.SourceCeiling
open ConsumerSupportControls (maximum_bool)
noncomputable section

def positive (p : Bool) : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  if p then (LinearMap.fst ℝ ℝ ℝ).toAffineMap else -(LinearMap.fst ℝ ℝ ℝ).toAffineMap

def negative (n : Bool) : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  if n then (LinearMap.snd ℝ ℝ ℝ).toAffineMap else -(LinearMap.snd ℝ ℝ ℝ).toAffineMap

def level (b : Bool) : ℝ := if b then 1 else -1
def source (x : Bool × Bool) : ℝ × ℝ := (if x.1 then 1 / 2 else -(1 / 2), level x.2)
def phantom : ℝ × ℝ := (1 / 2, 0)

theorem positive_envelope (v : ℝ × ℝ) : envelope false (fun p => positive p) v = |v.1| := by
  simp [envelope, maximum_bool, positive, abs_eq_max_neg, max_comm]

theorem negative_envelope (v : ℝ × ℝ) : envelope false (fun n => negative n) v = |v.2| := by
  simp [envelope, maximum_bool, negative, abs_eq_max_neg, max_comm]

theorem read_formula (v : ℝ × ℝ) :
    completeRead false false (fun p => positive p) (fun n => negative n) v = |v.1| - |v.2| := by
  unfold completeRead; rw [positive_envelope, negative_envelope]

theorem source_value (x : Bool × Bool) :
    completeRead false false (fun p => positive p) (fun n => negative n) (source x) = -(1 / 2) := by
  rw [read_formula]; obtain ⟨a, b⟩ := x; cases a <;> cases b <;> norm_num [source, level]

theorem source_cell_iff (n : Bool) (x : Bool × Bool) :
    x ∈ sourceCell Set.univ source negative n ↔ x.2 = n := by
  obtain ⟨a, b⟩ := x
  cases n <;> cases a <;> cases b <;> norm_num [sourceCell, cell, negative, source, level, Bool.forall_bool]

theorem endpoint_in_hull (a n : Bool) : source (a, n) ∈ sourceHull Set.univ source negative n :=
  subset_convexHull ℝ _ ⟨(a, n), (source_cell_iff n (a, n)).mpr rfl, rfl⟩

theorem source_hull_segment (n : Bool) :
    sourceHull Set.univ source negative n =
      Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ ({level n} : Set ℝ) := by
  refine Set.Subset.antisymm (convexHull_min ?_ ((convex_Icc _ _).prod (convex_singleton (level n)))) fun v hv => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨by cases h : x.1 <;> norm_num [source, h], by change level x.2 = level n; rw [(source_cell_iff n x).mp hx]⟩
  · have h := (convex_convexHull ℝ (source '' sourceCell Set.univ source negative n))
      (endpoint_in_hull false n) (endpoint_in_hull true n)
      (show 0 ≤ 1 / 2 - v.1 by linarith [hv.1.2]) (show 0 ≤ v.1 + 1 / 2 by linarith [hv.1.1]) (by ring)
    have he : (1 / 2 - v.1) • source (false, n) + (v.1 + 1 / 2) • source (true, n) = v :=
      Prod.ext (by simp [source]; ring)
        (by change (1 / 2 - v.1) * level n + (v.1 + 1 / 2) * level n = v.2
            rw [Set.mem_singleton_iff.mp hv.2]; ring)
    rwa [he] at h

theorem positive_branch_changes (n : Bool) :
    source (false, n) ∈ sourceHull Set.univ source negative n ∧
    source (true, n) ∈ sourceHull Set.univ source negative n ∧
    positive true (source (false, n)) < positive false (source (false, n)) ∧
    positive false (source (true, n)) < positive true (source (true, n)) :=
  ⟨endpoint_in_hull false n, endpoint_in_hull true n,
   by norm_num [positive, source], by norm_num [positive, source]⟩

theorem shadow_upper (v : ℝ × ℝ) (hv : v ∈ shadow Set.univ source negative) :
    completeRead false false (fun p => positive p) (fun n => negative n) v ≤ -(1 / 2) :=
  (uniform_upper_iff Set.univ source false false positive negative (-(1 / 2))).mp
    (fun x _ => le_of_eq (source_value x)) v hv

theorem exact_shadow_maximum :
    IsGreatest ((fun v => completeRead false false (fun p => positive p) (fun n => negative n) v) ''
      shadow Set.univ source negative) (-(1 / 2 : ℝ)) := by
  obtain ⟨_, _, hx⟩ := maximum_attained_original Set.univ ⟨(false, false), Set.mem_univ _⟩
    source false false positive negative
  simpa only [source_value] using hx

theorem source_score_range_not_preserved :
    ((0, 1) : ℝ × ℝ) ∈ shadow Set.univ source negative ∧
    completeRead false false (fun p => positive p) (fun n => negative n) (0, 1) = -1 ∧
    ∀ x : Bool × Bool,
      completeRead false false (fun p => positive p) (fun n => negative n) (source x) ≠
      completeRead false false (fun p => positive p) (fun n => negative n) (0, 1) :=
  ⟨⟨true, by rw [source_hull_segment]; norm_num [level]⟩,
   by rw [read_formula]; norm_num,
   fun x => by rw [source_value, read_formula]; norm_num⟩

theorem mixture_phantom : (∑ b : Bool, (1 / 2 : ℝ) • source (true, b)) = phantom :=
  Prod.ext (by norm_num [Fintype.sum_bool, source, level, phantom])
    (by norm_num [Fintype.sum_bool, source, level, phantom])

theorem phantom_in_global_hull : phantom ∈ convexHull ℝ (source '' Set.univ) := by
  have h := (convex_convexHull ℝ (source '' Set.univ))
    (subset_convexHull ℝ _ ⟨(true, false), Set.mem_univ _, rfl⟩)
    (subset_convexHull ℝ _ ⟨(true, true), Set.mem_univ _, rfl⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • source (true, false) + (1 / 2 : ℝ) • source (true, true) = phantom :=
    Prod.ext (by norm_num [source, level, phantom]) (by norm_num [source, level, phantom])
  rwa [he] at h

theorem phantom_in_every_normal_cell (n : Bool) : phantom ∈ cell negative n := fun m => by
  cases n <;> cases m <;> norm_num [negative, phantom]

theorem phantom_value :
    completeRead false false (fun p => positive p) (fun n => negative n) phantom = 1 / 2 := by
  rw [read_formula]; norm_num [phantom]

theorem phantom_not_shadow : phantom ∉ shadow Set.univ source negative := fun h => by
  have hb := shadow_upper phantom h; rw [phantom_value] at hb; norm_num at hb

theorem conditioning_after_hull_refused (n : Bool) :
    phantom ∈ convexHull ℝ (source '' Set.univ) ∩ cell negative n ∧
      phantom ∉ sourceHull Set.univ source negative n :=
  ⟨⟨phantom_in_global_hull, phantom_in_every_normal_cell n⟩, fun h => phantom_not_shadow ⟨n, h⟩⟩

theorem positive_defect_zero :
    defect false positive (fun _ : Bool => (1 / 2 : ℝ)) (fun b => source (true, b)) = 0 := by
  unfold defect; rw [mixture_phantom]; norm_num [Fintype.sum_bool, positive_envelope, source, phantom]

theorem negative_defect_one :
    defect false negative (fun _ : Bool => (1 / 2 : ℝ)) (fun b => source (true, b)) = 1 := by
  unfold defect; rw [mixture_phantom]; norm_num [Fintype.sum_bool, negative_envelope, source, level, phantom]

theorem complete_phantom_account :
    completeRead false false (fun p => positive p) (fun n => negative n) phantom - (-(1 / 2)) =
      defect false negative (fun _ : Bool => (1 / 2 : ℝ)) (fun b => source (true, b)) -
      defect false positive (fun _ : Bool => (1 / 2 : ℝ)) (fun b => source (true, b)) := by
  simpa only [mixture_phantom, source_value, sub_self, mul_zero, sum_const_zero, sub_zero] using
    mixture_headroom_identity false false positive negative (fun _ : Bool => (1 / 2 : ℝ))
      (fun b => source (true, b)) (by norm_num [Fintype.sum_bool]) (-(1 / 2))

theorem no_common_negative_branch :
    ¬∃ n, ∀ b : Bool, negative n (source (true, b)) =
      envelope false (fun m => negative m) (source (true, b)) := by
  rintro ⟨n, hn⟩
  have hz := (defect_zero_iff_common false negative (fun _ : Bool => (1 / 2 : ℝ))
    (fun b => source (true, b)) (fun _ => by norm_num) (by norm_num [Fintype.sum_bool])).mpr
    ⟨n, fun b _ => hn b⟩
  rw [negative_defect_one] at hz; norm_num at hz

theorem zero_weight_defect :
    defect false negative (fun b : Bool => if b then (1 : ℝ) else 0) (fun b => source (true, b)) = 0 :=
  (defect_zero_iff_common false negative _ _ (fun b => by cases b <;> norm_num)
    (by norm_num [Fintype.sum_bool])).mpr ⟨true, fun b hb => by
      cases b; · norm_num at hb
      · rw [negative_envelope]; norm_num [negative, source, level]⟩

theorem common_support_cancellation :
    defect false negative (fun _ : Bool => (1 / 2 : ℝ)) (fun b => source (true, b)) = 1 ∧
    ∀ v : ℝ × ℝ, completeRead false false (fun n => negative n) (fun n => negative n) v = 0 :=
  ⟨negative_defect_one, fun _ => sub_self _⟩

def nativeScore (v : ℝ × ℝ) (e : ℝ) (r : Bool) : ℝ :=
  if r then 0 else completeRead false false (fun p => positive p) (fun n => negative n) v + e

theorem uniform_native_certificate (v : ℝ × ℝ) (hv : v ∈ shadow Set.univ source negative)
    (e : ℝ) (he : e ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) :
    ∀ r, r ≠ true → nativeScore v e r < nativeScore v e true := by
  apply ConsumerSupport.native_all_rivals ()
    (fun (_ : Bool) (_ : Unit) (_ : Unit) y =>
      completeRead false false (fun p => positive p) (fun n => negative n) y)
    (fun _ _ => -(1 / 2)) (shadow Set.univ source negative) v hv true (nativeScore v e)
    (univ : Finset Unit) (fun _ _ => 1) (fun _ => e)
    (fun _ => -(1 / 8 : ℝ)) (fun _ => (1 / 8 : ℝ))
  · intro r hr; cases r
    · simp [nativeScore, envelope, finiteMaximum_const]
    · exact (hr rfl).elim
  · intro y hy _ _ _; simpa only [Fintype.sum_unique] using shadow_upper y hy
  · intro _ _ _ _ hneg; norm_num at hneg
  · intro _ _ _ _ _; exact he.2
  · intro _ _; norm_num [finiteMaximum_const, boxSupport]

end
end VerificationKernel.Mechanics.Calibration.SignedSourceHullControls

end
