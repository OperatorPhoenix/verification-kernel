import VerificationKernel.Kernel.Decisions.CoupledSupport.SeparatorAndWitnessSelection
import Mathlib.LinearAlgebra.AffineSpace.Combination

/-! Signed consumer witnesses, source-mixture defects, and conditioned negative-face source hulls. -/

section

/-! A witness deficit stays on the same source as both complete supports.
The optimal policy theorem is finite; the native bridge has arbitrary source X. -/
namespace VerificationKernel.Mechanics.Recovered.SignedConsumerWitness
open Finset Deciding DecidingComposition.SourceCeiling ConsumerSupport WitnessSelection
noncomputable section
variable {X Q P N : Type*} [Fintype P] [Fintype N]

def completeRead (p0 : P) (n0 : N) (A : P → X → ℝ) (B : N → X → ℝ) (x : X) : ℝ :=
  envelope p0 A x - envelope n0 B x

def witnessCost (p0 : P) (A : P → X → ℝ) (B : N → X → ℝ) (x : X) (n : N) : ℝ :=
  envelope p0 A x - B n x

def witnessLoss (n0 : N) (B : N → X → ℝ) (x : X) (n : N) : ℝ :=
  envelope n0 B x - B n x

theorem loss_nonneg (n0 : N) (B : N → X → ℝ) (x : X) (n : N) :
    0 ≤ witnessLoss n0 B x n :=
  sub_nonneg.mpr (le_finiteMaximum n0 (fun k => B k x) n)

theorem cost_identity (p0 : P) (n0 : N) (A : P → X → ℝ) (B : N → X → ℝ)
    (x : X) (n : N) :
    witnessCost p0 A B x n = completeRead p0 n0 A B x + witnessLoss n0 B x n := by
  unfold witnessCost completeRead witnessLoss
  ring

theorem minimum_cost_eq_read (p0 : P) (n0 : N) (A : P → X → ℝ) (B : N → X → ℝ)
    (x : X) : finiteMinimum n0 (witnessCost p0 A B x) = completeRead p0 n0 A B x :=
  finiteMinimum_sub_maximum n0 (fun n => B n x) (envelope p0 A x)

theorem cost_le_iff_loss_budget (p0 : P) (n0 : N) (A : P → X → ℝ) (B : N → X → ℝ)
    (x : X) (n : N) (t : ℝ) :
    witnessCost p0 A B x n ≤ t ↔ witnessLoss n0 B x n ≤ t - completeRead p0 n0 A B x := by
  rw [cost_identity p0 n0]
  constructor <;> intro h <;> linarith

theorem exact_expansion (p0 : P) (n0 : N) (A : P → X → ℝ) (B : N → X → ℝ)
    (q : X → Q) (policy : Q → N) (x : X) :
    envelope p0 (fun p y => A p y - B (policy (q y)) y - witnessLoss n0 B y (policy (q y))) x =
      completeRead p0 n0 A B x := by
  change finiteMaximum p0 (fun p => A p x - B (policy (q x)) x -
    witnessLoss n0 B x (policy (q x))) = _
  rw [finiteMaximum_sub_const, finiteMaximum_sub_const]
  unfold witnessLoss completeRead envelope
  ring

theorem policy_slack [Fintype X] (p0 : P) (n0 : N) (A : P → X → ℝ) (B : N → X → ℝ)
    (q : X → Q) (policy : Q → N) (x0 : X) :
    policyMaximum q x0 (witnessCost p0 A B) policy - finiteMaximum x0 (completeRead p0 n0 A B) =
      finiteMaximum x0 (fun x => witnessLoss n0 B x (policy (q x)) -
        (finiteMaximum x0 (completeRead p0 n0 A B) - completeRead p0 n0 A B x)) := by
  unfold policyMaximum
  rw [envelope_slack]
  congr 1
  funext x
  rw [cost_identity p0 n0]
  ring

theorem budget_sharp_iff [Fintype X] [Fintype Q]
    (p0 : P) (n0 : N) (A : P → X → ℝ) (B : N → X → ℝ)
    (q : X → Q) (rep : Q → X) (hq : ∀ z, q (rep z) = z) (x0 : X) :
    optimalBudget q rep hq x0 n0 (witnessCost p0 A B) =
        finiteMaximum x0 (completeRead p0 n0 A B) ↔
      ∀ z, ∃ n, ∀ x, q x = z → witnessLoss n0 B x n ≤
        finiteMaximum x0 (completeRead p0 n0 A B) - completeRead p0 n0 A B x := by
  have hlo := pointwise_le_budget q rep hq x0 n0 (witnessCost p0 A B)
  have he : pointwiseBudget x0 n0 (witnessCost p0 A B) = finiteMaximum x0 (completeRead p0 n0 A B) :=
    congrArg (finiteMaximum x0) (funext fun x => minimum_cost_eq_read p0 n0 A B x)
  rw [he] at hlo
  have hi := budget_le_iff_common_witness q rep hq x0 n0 (witnessCost p0 A B)
    (finiteMaximum x0 (completeRead p0 n0 A B))
  simp only [cost_le_iff_loss_budget p0 n0] at hi
  exact ⟨fun h => hi.mp h.le, fun h => le_antisymm (hi.mpr h) hlo⟩

/-- Proof witnesses may differ by rival; all source and native assignments remain shared.
The strict certificate neither identifies the native scores nor establishes a future. -/
theorem native_witness_all_rivals {R J : Type*}
    (p0 : P) (n0 : N) (A : R → P → X → ℝ) (B : R → N → X → ℝ)
    (q : X → Q) (policy : R → Q → N) (E : R → P → ℝ)
    (D : Set X) (x : X) (hx : x ∈ D) (winner : R) (score : R → ℝ)
    (s : Finset J) (row : R → J → ℝ) (error lo hi : J → ℝ)
    (contact : ∀ r, r ≠ winner → score r - score winner =
      completeRead p0 n0 (A r) (B r) x + ∑ j ∈ s, row r j * error j)
    (hE : ∀ y ∈ D, ∀ r, r ≠ winner → ∀ p, A r p y - B r (policy r (q y)) y ≤ E r p)
    (hlo : ∀ r, r ≠ winner → ∀ j ∈ s, row r j < 0 → lo j ≤ error j)
    (hhi : ∀ r, r ≠ winner → ∀ j ∈ s, 0 < row r j → error j ≤ hi j)
    (strict : ∀ r, r ≠ winner →
      finiteMaximum p0 (E r) - boxSupport s (fun j => -row r j) lo hi < 0) :
    ∀ r, r ≠ winner → score r < score winner :=
  ConsumerSupport.native_all_rivals p0
    (fun r p (_ : Unit) y => A r p y - B r (policy r (q y)) y -
      witnessLoss n0 (B r) y (policy r (q y))) E D x hx winner score s row error lo hi
    (fun r hr => by
      simp only [Fintype.sum_unique, exact_expansion p0 n0 (A r) (B r) q (policy r) x]
      exact contact r hr)
    (fun y hy r hr p => by
      simp only [Fintype.sum_unique]
      linarith [hE y hy r hr p, loss_nonneg n0 (B r) y (policy r (q y))])
    hlo hhi strict

/-- Close the connection from the attained finite policy budget to every native rival.
Existence of these proof policies does not supply an efficient acquisition procedure. -/
theorem native_optimal_all_rivals [Fintype X] [Fintype Q] {R J : Type*}
    (p0 : P) (n0 : N) (A : R → P → X → ℝ) (B : R → N → X → ℝ)
    (q : X → Q) (rep : Q → X) (hq : ∀ z, q (rep z) = z) (x0 x : X)
    (U : R → ℝ) (winner : R) (score : R → ℝ)
    (s : Finset J) (row : R → J → ℝ) (error lo hi : J → ℝ)
    (contact : ∀ r, r ≠ winner → score r - score winner =
      completeRead p0 n0 (A r) (B r) x + ∑ j ∈ s, row r j * error j)
    (hbudget : ∀ r, r ≠ winner →
      optimalBudget q rep hq x0 n0 (witnessCost p0 (A r) (B r)) ≤ U r)
    (hlo : ∀ r, r ≠ winner → ∀ j ∈ s, row r j < 0 → lo j ≤ error j)
    (hhi : ∀ r, r ≠ winner → ∀ j ∈ s, 0 < row r j → error j ≤ hi j)
    (strict : ∀ r, r ≠ winner → U r - boxSupport s (fun j => -row r j) lo hi < 0) :
    ∀ r, r ≠ winner → score r < score winner := by
  classical
  choose policy hp using fun r => budget_attained q rep hq x0 n0 (witnessCost p0 (A r) (B r))
  exact native_witness_all_rivals p0 n0 A B q policy (fun r _ => U r)
    Set.univ x (Set.mem_univ x) winner score s row error lo hi contact
    (fun y _ r hr p =>
      ((sub_le_sub_right (le_finiteMaximum p0 (fun k => A r k y) p) _).trans
        (le_finiteMaximum x0 (fun z => witnessCost p0 (A r) (B r) z (policy r (q z))) y)).trans
        ((hp r).le.trans (hbudget r hr)))
    hlo hhi (by simpa only [finiteMaximum_const] using strict)

end
end VerificationKernel.Mechanics.Recovered.SignedConsumerWitness

end

section

/-! Source-mixture defects are the OWNED grouping slack with branch choice as
the common assignment. Their signed difference, not either defect alone,
determines the complete consumer's change. Mixtures are not source witnesses. -/
namespace VerificationKernel.Mechanics.Recovered.SignedSourceMixture
open Finset DecidingComposition.SourceCeiling ConsumerSupport SignedConsumerWitness
noncomputable section
variable {V I P N : Type*} [AddCommGroup V] [Module ℝ V]
  [Fintype I] [Fintype P] [Fintype N]

theorem maximum_nonneg_mul (p0 : P) (f : P → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    finiteMaximum p0 (fun p => c * f p) = c * finiteMaximum p0 f := by
  apply le_antisymm
  · apply (finiteMaximum_le_iff p0 _ _).mpr
    intro p
    exact mul_le_mul_of_nonneg_left (le_finiteMaximum p0 f p) hc
  · obtain ⟨p, hp⟩ := finiteMaximum_attained p0 f
    rw [hp]
    exact le_finiteMaximum p0 (fun p => c * f p) p

theorem affine_weighted_sum (A : V →ᵃ[ℝ] ℝ) (weight : I → ℝ) (v : I → V)
    (hsum : ∑ i, weight i = 1) :
    A (∑ i, weight i • v i) = ∑ i, weight i * A (v i) := by
  have h := Finset.map_affineCombination (s := (univ : Finset I)) v weight hsum A
  simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    Function.comp_apply, smul_eq_mul] using h

def defect (p0 : P) (A : P → V →ᵃ[ℝ] ℝ) (weight : I → ℝ) (v : I → V) : ℝ :=
  (∑ i, weight i * envelope p0 (fun p => A p) (v i)) -
    envelope p0 (fun p => A p) (∑ i, weight i • v i)

theorem defect_eq_groupingSlack (p0 : P) (A : P → V →ᵃ[ℝ] ℝ)
    (weight : I → ℝ) (v : I → V) (hnonneg : ∀ i, 0 ≤ weight i)
    (hsum : ∑ i, weight i = 1) :
    defect p0 A weight v = groupingSlack (fun i p => weight i * A p (v i)) p0 := by
  unfold defect groupingSlack envelope
  congr 1
  · apply sum_congr rfl
    intro i _
    exact (maximum_nonneg_mul p0 (fun p => A p (v i)) (weight i) (hnonneg i)).symm
  · apply congrArg (finiteMaximum p0)
    funext p
    exact affine_weighted_sum (A p) weight v hsum

theorem defect_nonneg (p0 : P) (A : P → V →ᵃ[ℝ] ℝ)
    (weight : I → ℝ) (v : I → V) (hnonneg : ∀ i, 0 ≤ weight i)
    (hsum : ∑ i, weight i = 1) : 0 ≤ defect p0 A weight v := by
  rw [defect_eq_groupingSlack p0 A weight v hnonneg hsum]
  exact groupingSlack_nonneg _ _

theorem defect_zero_iff_common (p0 : P) (A : P → V →ᵃ[ℝ] ℝ)
    (weight : I → ℝ) (v : I → V) (hnonneg : ∀ i, 0 ≤ weight i)
    (hsum : ∑ i, weight i = 1) :
    defect p0 A weight v = 0 ↔
      ∃ p, ∀ i, 0 < weight i → A p (v i) = envelope p0 (fun p => A p) (v i) := by
  rw [defect_eq_groupingSlack p0 A weight v hnonneg hsum, common_maximizer_iff]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, fun i hi => ?_⟩
    have he := hp i
    rw [maximum_nonneg_mul p0 (fun p => A p (v i)) (weight i) (hnonneg i)] at he
    exact mul_left_cancel₀ (ne_of_gt hi) he
  · rintro ⟨p, hp⟩
    refine ⟨p, fun i => ?_⟩
    rw [maximum_nonneg_mul p0 (fun p => A p (v i)) (weight i) (hnonneg i)]
    by_cases hz : weight i = 0
    · simp [hz]
    · have hi : 0 < weight i := lt_of_le_of_ne (hnonneg i) (Ne.symm hz)
      exact congrArg (fun t => weight i * t) (hp i hi)

theorem mixture_identity (p0 : P) (n0 : N) (A : P → V →ᵃ[ℝ] ℝ) (B : N → V →ᵃ[ℝ] ℝ)
    (weight : I → ℝ) (v : I → V) :
    completeRead p0 n0 (fun p => A p) (fun n => B n) (∑ i, weight i • v i) =
      (∑ i, weight i * completeRead p0 n0 (fun p => A p) (fun n => B n) (v i)) +
        defect n0 B weight v - defect p0 A weight v := by
  simp only [completeRead, defect, mul_sub, sum_sub_distrib]
  ring

theorem mixture_headroom_identity (p0 : P) (n0 : N) (A : P → V →ᵃ[ℝ] ℝ)
    (B : N → V →ᵃ[ℝ] ℝ) (weight : I → ℝ) (v : I → V)
    (hsum : ∑ i, weight i = 1) (M : ℝ) :
    completeRead p0 n0 (fun p => A p) (fun n => B n) (∑ i, weight i • v i) - M =
      defect n0 B weight v - defect p0 A weight v -
        ∑ i, weight i * (M - completeRead p0 n0 (fun p => A p) (fun n => B n) (v i)) := by
  have hM : (∑ i, weight i * M) = M := by rw [← sum_mul, hsum, one_mul]
  rw [mixture_identity]
  simp only [mul_sub, sum_sub_distrib, hM]
  ring

end
end VerificationKernel.Mechanics.Recovered.SignedSourceMixture

end

section

/-! Condition actual sources by a negative support face BEFORE convexifying.
This preserves complete upper bounds while allowing all positive branches.
The relaxed points are not thereby original, native or future-state witnesses. -/
namespace VerificationKernel.Mechanics.Recovered.SignedSourceHull
open Finset DecidingComposition.SourceCeiling ConsumerSupport SignedConsumerWitness ConditionedSupport
noncomputable section
variable {X Y V P N : Type*} [AddCommGroup V] [Module ℝ V] [Fintype P] [Fintype N]

def cell (B : N → V →ᵃ[ℝ] ℝ) (n : N) : Set V := {v | ∀ m, B m v ≤ B n v}

def sourceCell (D : Set X) (phi : X → V) (B : N → V →ᵃ[ℝ] ℝ) (n : N) : Set X :=
  {x | x ∈ D ∧ phi x ∈ cell B n}

def sourceHull (D : Set X) (phi : X → V) (B : N → V →ᵃ[ℝ] ℝ) (n : N) : Set V :=
  convexHull ℝ (phi '' sourceCell D phi B n)

def shadow (D : Set X) (phi : X → V) (B : N → V →ᵃ[ℝ] ℝ) : Set V :=
  {v | ∃ n, v ∈ sourceHull D phi B n}

omit [Fintype N] in
theorem cell_convex (B : N → V →ᵃ[ℝ] ℝ) (n : N) : Convex ℝ (cell B n) := by
  have he : cell B n = ⋂ m, (B m - B n) ⁻¹' Set.Iic (0 : ℝ) := by
    ext v
    simp [cell]
  rw [he]
  exact convex_iInter (fun m => (convex_Iic (0 : ℝ)).affine_preimage (B m - B n))

theorem envelope_eq_on_cell (n0 : N) (B : N → V →ᵃ[ℝ] ℝ) (n : N)
    (v : V) (hv : v ∈ cell B n) : envelope n0 (fun m => B m) v = B n v :=
  le_antisymm ((finiteMaximum_le_iff n0 _ _).mpr hv) (le_finiteMaximum n0 (fun m => B m v) n)

omit [Fintype N] in
theorem sourceHull_subset_cell (D : Set X) (phi : X → V) (B : N → V →ᵃ[ℝ] ℝ) (n : N) :
    sourceHull D phi B n ⊆ cell B n := by
  apply convexHull_min
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · exact cell_convex B n

theorem original_mem_shadow (D : Set X) (phi : X → V) (n0 : N) (B : N → V →ᵃ[ℝ] ℝ)
    (x : X) (hx : x ∈ D) : phi x ∈ shadow D phi B := by
  obtain ⟨n, hn⟩ := finiteMaximum_attained n0 (fun m => B m (phi x))
  refine ⟨n, subset_convexHull ℝ _ ⟨x, ⟨hx, ?_⟩, rfl⟩⟩
  intro m
  rw [← hn]
  exact le_finiteMaximum n0 (fun m => B m (phi x)) m

omit [Fintype N] in
theorem shadow_subset_convexHull (D : Set X) (phi : X → V) (B : N → V →ᵃ[ℝ] ℝ) :
    shadow D phi B ⊆ convexHull ℝ (phi '' D) := by
  rintro v ⟨n, hn⟩
  exact convexHull_mono (Set.image_mono (fun _ hx => hx.1)) hn

theorem complete_eq_on_cell (p0 : P) (n0 : N) (A : P → V →ᵃ[ℝ] ℝ)
    (B : N → V →ᵃ[ℝ] ℝ) (n : N) (v : V) (hv : v ∈ cell B n) :
    completeRead p0 n0 (fun p => A p) (fun m => B m) v =
      envelope p0 (fun p z => A p z - B n z) v := by
  unfold completeRead
  rw [envelope_eq_on_cell n0 B n v hv]
  exact (finiteMaximum_sub_const p0 (fun p => A p v) (B n v)).symm

theorem upper_on_sourceHull (D : Set X) (phi : X → V) (p0 : P) (n0 : N)
    (A : P → V →ᵃ[ℝ] ℝ) (B : N → V →ᵃ[ℝ] ℝ) (n : N) (M : ℝ)
    (hbound : ∀ x ∈ sourceCell D phi B n,
      completeRead p0 n0 (fun p => A p) (fun m => B m) (phi x) ≤ M)
    (v : V) (hv : v ∈ sourceHull D phi B n) :
    completeRead p0 n0 (fun p => A p) (fun m => B m) v ≤ M := by
  rw [complete_eq_on_cell p0 n0 A B n v (sourceHull_subset_cell D phi B n hv)]
  apply (finiteMaximum_le_iff p0 _ _).mpr
  intro p
  have hC : sourceHull D phi B n ⊆ (A p - B n) ⁻¹' Set.Iic M := by
    apply convexHull_min
    · rintro _ ⟨x, hx, rfl⟩
      have hb := hbound x hx
      rw [complete_eq_on_cell p0 n0 A B n (phi x) hx.2] at hb
      exact (le_finiteMaximum p0 (fun p => A p (phi x) - B n (phi x)) p).trans hb
    · exact (convex_Iic M).affine_preimage (A p - B n)
  exact hC hv

theorem uniform_upper_iff (D : Set X) (phi : X → V) (p0 : P) (n0 : N)
    (A : P → V →ᵃ[ℝ] ℝ) (B : N → V →ᵃ[ℝ] ℝ) (M : ℝ) :
    (∀ x ∈ D, completeRead p0 n0 (fun p => A p) (fun n => B n) (phi x) ≤ M) ↔
      ∀ v ∈ shadow D phi B, completeRead p0 n0 (fun p => A p) (fun n => B n) v ≤ M := by
  constructor
  · intro h v hv
    obtain ⟨n, hn⟩ := hv
    exact upper_on_sourceHull D phi p0 n0 A B n M (fun x hx => h x hx.1) v hn
  · intro h x hx
    exact h (phi x) (original_mem_shadow D phi n0 B x hx)

theorem maximum_attained_original [Fintype X] (D : Set X) (base : D)
    (phi : X → V) (p0 : P) (n0 : N) (A : P → V →ᵃ[ℝ] ℝ) (B : N → V →ᵃ[ℝ] ℝ) :
    ∃ x ∈ D, IsGreatest
      ((fun v => completeRead p0 n0 (fun p => A p) (fun n => B n) v) '' shadow D phi B)
      (completeRead p0 n0 (fun p => A p) (fun n => B n) (phi x)) := by
  obtain ⟨x, hx, he⟩ := regionMaximum_attained D base
    (fun x => completeRead p0 n0 (fun p => A p) (fun n => B n) (phi x))
  refine ⟨x, hx, ⟨⟨phi x, original_mem_shadow D phi n0 B x hx, rfl⟩, ?_⟩⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [← he]
  exact (uniform_upper_iff D phi p0 n0 A B _).mp
    (fun y hy => le_regionMaximum D base
      (fun z => completeRead p0 n0 (fun p => A p) (fun n => B n) (phi z)) y hy) v hv

theorem profiles_preserve_uniform_bounds (D : Set X) (E : Set Y)
    (phi : X → V) (psi : Y → V) (p0 : P) (n0 : N)
    (A : P → V →ᵃ[ℝ] ℝ) (B : N → V →ᵃ[ℝ] ℝ)
    (same : ∀ n, sourceHull D phi B n = sourceHull E psi B n) (M : ℝ) :
    (∀ x ∈ D, completeRead p0 n0 (fun p => A p) (fun n => B n) (phi x) ≤ M) ↔
      ∀ y ∈ E, completeRead p0 n0 (fun p => A p) (fun n => B n) (psi y) ≤ M := by
  rw [uniform_upper_iff D phi p0 n0 A B M, uniform_upper_iff E psi p0 n0 A B M]
  exact ⟨fun h v ⟨n, hn⟩ => h v ⟨n, by rwa [same n]⟩,
         fun h v ⟨n, hn⟩ => h v ⟨n, by rwa [← same n]⟩⟩

end
end VerificationKernel.Mechanics.Recovered.SignedSourceHull

end
