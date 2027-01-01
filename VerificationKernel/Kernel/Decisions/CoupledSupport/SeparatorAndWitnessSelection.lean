import VerificationKernel.Kernel.Decisions.CoupledSupport.ConsumerSupportAndGate

/-! Disjoint separator-hierarchy leaf supports and optimal certificate witness selection. -/

section

/-! Exact leaf-support composition on the owned disjoint hierarchy. Internal
interfaces retain complete block views, and every maximum has an original witness. -/
namespace VerificationKernel.Mechanics.Recovered.SeparatorHierarchy
open Finset Deciding DecidingComposition.SourceCeiling ConditionedSupport SourceJoin CouplingHierarchy
noncomputable section
variable {I X : Type*} [DecidableEq I] {A : I → Type*}

/-- The owned joint-state constructor on the restricted component index. -/
def blockView (q : ∀ i, X → A i) (S : Finset I) : X → ∀ i : S, A i.val :=
  JointClosure.joint (fun i : S => q i.val)

def Admitted (D : Set X) (q : ∀ i, X → A i) {S : Finset I} : Tree I S → Prop
  | .leaf _ => True
  | @Tree.join _ _ L R _ left right =>
      Admitted D q left ∧ Admitted D q right ∧ Recombinable D (blockView q L) (blockView q R)

theorem product_recombines (L R : Finset I) (hd : Disjoint L R) :
    Recombinable Set.univ (blockView (fun i (x : ∀ i, A i) => x i) L)
      (blockView (fun i (x : ∀ i, A i) => x i) R) := by
  intro x _ y _
  refine ⟨hybrid L x y, Set.mem_univ _, ?_, ?_⟩
  · funext i
    simp [blockView, JointClosure.joint, hybrid, i.property]
  · funext i
    have hn : i.val ∉ L := fun h => disjoint_left.mp hd h i.property
    simp [blockView, JointClosure.joint, hybrid, hn]

theorem product_admitted {S : Finset I} (t : Tree I S) :
    Admitted Set.univ (fun i (x : ∀ i, A i) => x i) t := by
  induction t with
  | leaf _ => trivial
  | join hd left right ihL ihR => exact ⟨ihL, ihR, product_recombines _ _ hd⟩

variable [Fintype X]

def support (D : Set X) (base : D) (q : ∀ i, X → A i) (read : ∀ i, A i → ℝ)
    {S : Finset I} : Tree I S → ℝ
  | .leaf S => regionMaximum D base (fun x => ∑ i ∈ S, read i (q i x))
  | .join _ left right => support D base q read left + support D base q read right

theorem support_exact (D : Set X) (base : D) (q : ∀ i, X → A i) (read : ∀ i, A i → ℝ)
    {S : Finset I} (t : Tree I S) (admitted : Admitted D q t) :
    support D base q read t = regionMaximum D base (fun x => ∑ i ∈ S, read i (q i x)) := by
  induction t with
  | leaf _ => rfl
  | @join L R hd left right ihL ihR =>
    change support D base q read left + support D base q read right = _
    rw [ihL admitted.1, ihR admitted.2.1]
    let F : (∀ i : L, A i.val) → ℝ := fun z => ∑ i : L, read i.val (z i)
    let G : (∀ i : R, A i.val) → ℝ := fun z => ∑ i : R, read i.val (z i)
    have hl : (fun x => F (blockView q L x)) = (fun x => ∑ i ∈ L, read i (q i x)) := by
      funext x
      exact sum_coe_sort L (fun i => read i (q i x))
    have hr : (fun x => G (blockView q R x)) = (fun x => ∑ i ∈ R, read i (q i x)) := by
      funext x
      exact sum_coe_sort R (fun i => read i (q i x))
    have ht : (fun x => F (blockView q L x) + G (blockView q R x)) =
        (fun x => ∑ i ∈ L ∪ R, read i (q i x)) := by
      funext x
      rw [congrFun hl x, congrFun hr x, sum_union hd]
    have h := maximum_add D base (blockView q L) (blockView q R) admitted.2.2 F G
    rw [ht, hl, hr] at h
    exact h.symm

theorem support_attained (D : Set X) (base : D) (q : ∀ i, X → A i) (read : ∀ i, A i → ℝ)
    {S : Finset I} (t : Tree I S) (admitted : Admitted D q t) :
    ∃ x ∈ D, support D base q read t = ∑ i ∈ S, read i (q i x) := by
  rw [support_exact D base q read t admitted]
  exact regionMaximum_attained D base _

/-- Source incidence is reused across all signed readouts and every rival.
Native arithmetic contacts and strictness remain separate premises. -/
theorem native_all_rivals [Fintype I] {B R J : Type*} [Fintype B]
    (D : Set X) (base : D) (q : ∀ i, X → A i) (t : Tree I univ)
    (admitted : Admitted D q t) (b0 : B) (read : R → B → ∀ i, A i → ℝ)
    (x : X) (hx : x ∈ D) (winner : R) (score : R → ℝ)
    (s : Finset J) (row : R → J → ℝ) (error lo hi : J → ℝ)
    (contact : ∀ r, r ≠ winner → score r - score winner =
      ConsumerSupport.envelope b0 (fun b y => ∑ i, read r b i (q i y)) x +
        ∑ j ∈ s, row r j * error j)
    (hlo : ∀ r, r ≠ winner → ∀ j ∈ s, row r j < 0 → lo j ≤ error j)
    (hhi : ∀ r, r ≠ winner → ∀ j ∈ s, 0 < row r j → error j ≤ hi j)
    (strict : ∀ r, r ≠ winner →
      finiteMaximum b0 (fun b => support D base q (read r b) t) -
        boxSupport s (fun j => -row r j) lo hi < 0) :
    ∀ r, r ≠ winner → score r < score winner :=
  ConsumerSupport.native_all_rivals b0 (fun r b i y => read r b i (q i y))
    (fun r b => support D base q (read r b) t) D x hx winner score s row error lo hi contact
    (fun y hy r _ b => by
      rw [support_exact D base q (read r b) t admitted]
      exact le_regionMaximum D base (fun z => ∑ i, read r b i (q i z)) y hy)
    hlo hhi strict

end
end VerificationKernel.Mechanics.Recovered.SeparatorHierarchy

end

section

/-! Optimal certificates through a declared source summary. These policies
choose proof witnesses, not physical actions or replacement program states. -/
namespace VerificationKernel.Mechanics.Recovered.WitnessSelection
open DecidingComposition.SourceCeiling ConditionedSupport
noncomputable section
variable {X Q N : Type*} [Fintype X]

def fiberMaximum (q : X → Q) (rep : Q → X) (hq : ∀ z, q (rep z) = z)
    (cost : X → N → ℝ) (z : Q) (n : N) : ℝ :=
  regionMaximum {x | q x = z} ⟨rep z, hq z⟩ (fun x => cost x n)

def policyMaximum (q : X → Q) (x0 : X) (cost : X → N → ℝ) (policy : Q → N) : ℝ :=
  finiteMaximum x0 (fun x => cost x (policy (q x)))

def optimalBudget [Fintype Q] [Fintype N] (q : X → Q) (rep : Q → X)
    (hq : ∀ z, q (rep z) = z) (x0 : X) (n0 : N) (cost : X → N → ℝ) : ℝ :=
  finiteMaximum (q x0) (fun z => finiteMinimum n0 (fiberMaximum q rep hq cost z))

def pointwiseBudget [Fintype N] (x0 : X) (n0 : N) (cost : X → N → ℝ) : ℝ :=
  finiteMaximum x0 (fun x => finiteMinimum n0 (cost x))

theorem le_fiberMaximum (q : X → Q) (rep : Q → X) (hq : ∀ z, q (rep z) = z)
    (cost : X → N → ℝ) (z : Q) (n : N) (x : X) (hx : q x = z) :
    cost x n ≤ fiberMaximum q rep hq cost z n :=
  le_regionMaximum {y | q y = z} ⟨rep z, hq z⟩ (fun y => cost y n) x hx

variable [Fintype Q] [Fintype N]

theorem budget_le_policy (q : X → Q) (rep : Q → X) (hq : ∀ z, q (rep z) = z)
    (x0 : X) (n0 : N) (cost : X → N → ℝ) (policy : Q → N) :
    optimalBudget q rep hq x0 n0 cost ≤ policyMaximum q x0 cost policy := by
  apply (finiteMaximum_le_iff (q x0) _ _).mpr
  intro z
  apply (finiteMinimum_le n0 _ (policy z)).trans
  apply (regionMaximum_le_iff _ _ _ _).mpr
  intro x hx
  change q x = z at hx
  have h := le_finiteMaximum x0 (fun y => cost y (policy (q y))) x
  simpa only [hx, policyMaximum] using h

theorem budget_attained (q : X → Q) (rep : Q → X) (hq : ∀ z, q (rep z) = z)
    (x0 : X) (n0 : N) (cost : X → N → ℝ) :
    ∃ policy, policyMaximum q x0 cost policy = optimalBudget q rep hq x0 n0 cost := by
  classical
  choose policy hpolicy using fun z => finiteMinimum_attained n0 (fiberMaximum q rep hq cost z)
  refine ⟨policy, le_antisymm ?_ (budget_le_policy q rep hq x0 n0 cost policy)⟩
  apply (finiteMaximum_le_iff x0 _ _).mpr
  intro x
  calc
    cost x (policy (q x)) ≤ fiberMaximum q rep hq cost (q x) (policy (q x)) :=
      le_fiberMaximum q rep hq cost (q x) _ x rfl
    _ = finiteMinimum n0 (fiberMaximum q rep hq cost (q x)) := (hpolicy (q x)).symm
    _ ≤ _ := le_finiteMaximum (q x0)
      (fun z => finiteMinimum n0 (fiberMaximum q rep hq cost z)) (q x)

theorem budget_eq_minimum_policies [DecidableEq Q] (q : X → Q) (rep : Q → X)
    (hq : ∀ z, q (rep z) = z) (x0 : X) (n0 : N) (cost : X → N → ℝ) :
    optimalBudget q rep hq x0 n0 cost =
      finiteMinimum (fun _ : Q => n0) (policyMaximum q x0 cost) := by
  classical
  apply le_antisymm
  · exact (le_finiteMinimum_iff _ _ _).mpr (budget_le_policy q rep hq x0 n0 cost)
  · obtain ⟨policy, hp⟩ := budget_attained q rep hq x0 n0 cost
    have h := finiteMinimum_le (fun _ : Q => n0) (policyMaximum q x0 cost) policy
    rwa [hp] at h

theorem budget_le_iff_policy (q : X → Q) (rep : Q → X)
    (hq : ∀ z, q (rep z) = z) (x0 : X) (n0 : N) (cost : X → N → ℝ) (t : ℝ) :
    optimalBudget q rep hq x0 n0 cost ≤ t ↔
      ∃ policy : Q → N, ∀ x, cost x (policy (q x)) ≤ t := by
  constructor
  · intro h
    obtain ⟨policy, hp⟩ := budget_attained q rep hq x0 n0 cost
    refine ⟨policy, fun x => ?_⟩
    have hcost := le_finiteMaximum x0 (fun y => cost y (policy (q y))) x
    change cost x (policy (q x)) ≤ policyMaximum q x0 cost policy at hcost
    rw [hp] at hcost
    exact hcost.trans h
  · rintro ⟨policy, hp⟩
    exact (budget_le_policy q rep hq x0 n0 cost policy).trans
      ((finiteMaximum_le_iff x0 _ t).mpr hp)

theorem budget_le_iff_common_witness (q : X → Q) (rep : Q → X)
    (hq : ∀ z, q (rep z) = z) (x0 : X) (n0 : N) (cost : X → N → ℝ) (t : ℝ) :
    optimalBudget q rep hq x0 n0 cost ≤ t ↔
      ∀ z, ∃ n, ∀ x, q x = z → cost x n ≤ t := by
  constructor
  · intro h z
    obtain ⟨policy, hp⟩ := (budget_le_iff_policy q rep hq x0 n0 cost t).mp h
    refine ⟨policy z, fun x hx => ?_⟩
    simpa only [hx] using hp x
  · intro h
    choose policy hp using h
    exact (budget_le_iff_policy q rep hq x0 n0 cost t).mpr
      ⟨policy, fun x => hp (q x) x rfl⟩

omit [Fintype Q] in
theorem pointwise_le_policy (q : X → Q) (x0 : X) (n0 : N)
    (cost : X → N → ℝ) (policy : Q → N) :
    pointwiseBudget x0 n0 cost ≤ policyMaximum q x0 cost policy :=
  (finiteMaximum_le_iff x0 _ _).mpr (fun x =>
    (finiteMinimum_le n0 (cost x) (policy (q x))).trans
      (le_finiteMaximum x0 (fun y => cost y (policy (q y))) x))

theorem pointwise_le_budget (q : X → Q) (rep : Q → X)
    (hq : ∀ z, q (rep z) = z) (x0 : X) (n0 : N) (cost : X → N → ℝ) :
    pointwiseBudget x0 n0 cost ≤ optimalBudget q rep hq x0 n0 cost := by
  obtain ⟨policy, hp⟩ := budget_attained q rep hq x0 n0 cost
  rw [← hp]
  exact pointwise_le_policy q x0 n0 cost policy

theorem refinement_mono {R : Type*} [Fintype R]
    (fine : X → Q) (rf : Q → X) (hf : ∀ z, fine (rf z) = z)
    (coarse : X → R) (rc : R → X) (hc : ∀ z, coarse (rc z) = z)
    (forget : Q → R) (hforget : ∀ x, coarse x = forget (fine x))
    (x0 : X) (n0 : N) (cost : X → N → ℝ) :
    optimalBudget fine rf hf x0 n0 cost ≤ optimalBudget coarse rc hc x0 n0 cost := by
  obtain ⟨policy, hp⟩ := budget_attained coarse rc hc x0 n0 cost
  calc
    _ ≤ policyMaximum fine x0 cost (policy ∘ forget) :=
      budget_le_policy fine rf hf x0 n0 cost (policy ∘ forget)
    _ = policyMaximum coarse x0 cost policy := by
      unfold policyMaximum
      congr 1
      funext x
      simp only [Function.comp_apply, hforget x]
    _ = _ := hp

theorem identity_budget (x0 : X) (n0 : N) (cost : X → N → ℝ) :
    optimalBudget id id (fun _ => rfl) x0 n0 cost = pointwiseBudget x0 n0 cost := by
  classical
  apply le_antisymm
  · choose policy hp using fun x => finiteMinimum_attained n0 (cost x)
    apply (budget_le_policy id id (fun _ => rfl) x0 n0 cost policy).trans
    apply (finiteMaximum_le_iff x0 _ _).mpr
    intro x
    change cost x (policy x) ≤ pointwiseBudget x0 n0 cost
    rw [← hp x]
    exact le_finiteMaximum x0 (fun y => finiteMinimum n0 (cost y)) x
  · exact pointwise_le_budget id id (fun _ => rfl) x0 n0 cost

theorem constant_budget (x0 : X) (n0 : N) (cost : X → N → ℝ) :
    optimalBudget (fun _ : X => ()) (fun _ => x0) (fun z => by cases z; rfl)
        x0 n0 cost = finiteMinimum n0 (fun n => finiteMaximum x0 (fun x => cost x n)) := by
  have hf : fiberMaximum (fun _ : X => ()) (fun _ => x0) (fun z => by cases z; rfl) cost =
      fun (_ : Unit) n => finiteMaximum x0 (fun x => cost x n) :=
    funext fun z => funext fun n => by
      cases z
      exact le_antisymm (regionMaximum_le_global _ _ x0 _)
        ((finiteMaximum_le_iff x0 _ _).mpr fun x => le_fiberMaximum _ _ _ cost () n x rfl)
  simp only [optimalBudget, hf, finiteMaximum_const]

end
end VerificationKernel.Mechanics.Recovered.WitnessSelection

end
