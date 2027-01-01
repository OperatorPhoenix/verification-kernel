import VerificationKernel.Kernel.Algebra.Interaction
import VerificationKernel.Kernel.Composition.CausalWiring
import VerificationKernel.Kernel.Composition.JointRealization
import VerificationKernel.Kernel.Composition.ParentRegions
import VerificationKernel.Kernel.Composition.Progress
import VerificationKernel.Kernel.Semantics.Simulation

/-!
# Joint Preparation

Compose the actual input and state dependencies of an open component.
-/

section

/-! Consumer-relative obstruction to dropping a common source assignment.
The no-factor principle and shared-drive algebra are owned dependencies. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentDependency
noncomputable section
open NormalizedRegionLift NormalizedSetDecision

variable {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem marginal_neg (A : U →ₗ[ℝ] E) :
    FactorRegion (0:E) (-A) = FactorRegion 0 A := by
  ext x
  constructor
  · rintro ⟨u,hu,hx⟩
    exact ⟨-u,by simpa using hu,by simpa using hx⟩
  · rintro ⟨u,hu,hx⟩
    exact ⟨-u,by simpa using hu,by simpa using hx⟩

theorem gram_neg {M N : Type*} [Fintype N] (A : Matrix M N ℝ) :
    (-A)*(-A).transpose = A*A.transpose := by
  ext i j
  simp [Matrix.mul_apply]

def second (opposed : Bool) : ℝ →ₗ[ℝ] ℝ :=
  if opposed then -LinearMap.id else LinearMap.id

def marginals (opposed : Bool) : Set ℝ × Set ℝ :=
  (FactorRegion 0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ), FactorRegion 0 (second opposed))

def assembly (opposed : Bool) : Set ℝ :=
  FactorRegion 0 ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) + second opposed)

theorem identical_marginals : marginals false = marginals true := by
  simp [marginals,second,marginal_neg]

theorem reinforcing_reaches_two : (2:ℝ) ∈ assembly false := by
  refine ⟨1,by norm_num,?_⟩
  norm_num [second]

theorem opposed_excludes_two : (2:ℝ) ∉ assembly true := by
  have h := SharedDrive.cancellation (0:ℝ) 0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  simp only [zero_add] at h
  change (2:ℝ) ∉ FactorRegion 0 (LinearMap.id + -LinearMap.id)
  rw [h]
  norm_num

theorem different_assemblies : assembly false ≠ assembly true := by
  intro h
  exact opposed_excludes_two (h ▸ reinforcing_reaches_two)

/-- Even the exact ordered pair of marginal images cannot recover composition. -/
theorem no_marginal_composer :
    ¬ ∃ compose : (Set ℝ × Set ℝ) → Set ℝ,
      ∀ b, assembly b = compose (marginals b) :=
  no_factor_of_witness marginals assembly identical_marginals different_assemblies

def acceptable (opposed : Bool) : Prop :=
  ∀ x ∈ assembly opposed, AllSafe (fun j : Bool => if j then x else 1) {false}

theorem opposed_acceptable : acceptable true := by
  simpa [acceptable,assembly,second] using SharedDrive.shared_choice_control.1

theorem reinforcing_not_acceptable : ¬ acceptable false := by
  intro h
  exact SharedDrive.shared_choice_control.2.2 (h 2 reinforcing_reaches_two)

theorem different_decision_contracts : acceptable false ≠ acceptable true := by
  intro h
  exact reinforcing_not_acceptable (h ▸ opposed_acceptable)

/-- This is an obstruction to exact reporting, not to sound outer bounds. -/
theorem no_marginal_decider :
    ¬ ∃ decide : (Set ℝ × Set ℝ) → Prop,
      ∀ b, acceptable b = decide (marginals b) :=
  no_factor_of_witness marginals acceptable identical_marginals different_decision_contracts

/-- A direction absent from the direct projection still has a denominator path. -/
theorem projection_null_change (D eps beta : ℝ) (d x v : E)
    (hv : inner ℝ d v = 0) :
    read D eps d beta (x+v) - read D eps d beta x =
      inner ℝ d x * (1/scale D eps (x+v) - 1/scale D eps x) := by
  simp only [NormalizedRegionLift.read, inner_add_right, hv, add_zero]
  ring

/-- With zero bias and positive normalization, the positive decision is unchanged. -/
theorem projection_null_unbiased_positive (D eps : ℝ) (d x v : E)
    (hD : 0<D) (heps : 0<eps) (hv : inner ℝ d v = 0) :
    (0 < read D eps d 0 (x+v)) ↔ (0 < read D eps d 0 x) := by
  simp only [NormalizedRegionLift.read,zero_add,inner_add_right,hv,add_zero]
  rw [div_pos_iff_of_pos_right (scale_pos D eps (x+v) hD heps),
    div_pos_iff_of_pos_right (scale_pos D eps x hD heps)]

end
end VerificationKernel.Mechanics.Recovered.ComponentDependency

end

section

/-! Source-prepared loaded work: interval/tie certificate, collective switching,
actual rebind, and promotion. All native interval, shared-input, carrier and
successor premises remain explicit; none is inferred from sample agreement. -/
namespace VerificationKernel.Mechanics.Recovered.JointPreparation
open scoped BigOperators
noncomputable section

theorem monotone_round_interval (round : ℝ → ℝ) (hr : Monotone round)
    (lo x hi : ℝ) (hl : lo≤x) (hh : x≤hi) :
    round lo≤round x ∧ round x≤round hi := ⟨hr hl,hr hh⟩

/-- Complete native first-minimum certificate. An exact same-expression tie
can close an overlapping interval; unrelated overlap cannot. -/
theorem enclosed_prefix (f lo hi : ℕ → ℝ) (eligible : ℕ → Prop) (n a : ℕ)
    (ha : a<n) (he : eligible a)
    (bound : ∀ b<n, eligible b → lo b≤f b ∧ f b≤hi b)
    (earlier : ∀ b<n, eligible b → b<a → hi a<lo b)
    (later : ∀ b<n, eligible b → a≤b → hi a≤lo b ∨ f a=f b) :
    ComponentChoiceFold.Prefix f eligible n (some a) := by
  refine (ComponentChoiceFold.prefix_some_iff f eligible n a).mpr ⟨ha, he, ?_, ?_⟩
  · intro b hb eb before
    exact (bound a ha he).2.trans_lt ((earlier b hb eb before).trans_le (bound b hb eb).1)
  · intro b hb eb after
    exact (later b hb eb after).elim
      (fun sep => (bound a ha he).2.trans (sep.trans (bound b hb eb).1)) Eq.le

theorem prefix_unique (f : ℕ → ℝ) (eligible : ℕ → Prop) (n a b : ℕ)
    (ha : ComponentChoiceFold.Prefix f eligible n (some a))
    (hb : ComponentChoiceFold.Prefix f eligible n (some b)) : a=b := by
  have hab := ha.2.2.1 b hb.1 hb.2.1
  have hba := hb.2.2.1 a ha.1 ha.2.1
  have eq := le_antisymm hab hba
  exact Nat.le_antisymm (ha.2.2.2 b hb.1 hb.2.1 eq)
    (hb.2.2.2 a ha.1 ha.2.1 eq.symm)

theorem prefix_is_run (f : ℕ → ℝ) (eligible : ℕ → Prop) [DecidablePred eligible]
    (n a : ℕ) (h : ComponentChoiceFold.Prefix f eligible n (some a)) :
    ComponentChoiceFold.run f eligible n=some a := by
  obtain ⟨b,hb⟩ := ComponentChoiceFold.attained_when_eligible f eligible n ⟨a,h.1,h.2.1⟩
  have hp := ComponentChoiceFold.complete_first_minimum f eligible n
  rw [hb] at hp
  have e := prefix_unique f eligible n a b h hp
  simpa [← e] using hb

def rebound (round : ℝ → ℝ) (x : ℝ) (count : ℕ) : ℝ :=
  round (x+round (((count : ℝ)/4)*round (1-x)))

theorem equal_count_rebind (round : ℝ → ℝ) (x : ℝ) (p q : Fin 3 → ℕ)
    (same : (∑ i,p i)=(∑ i,q i)) :
    rebound round x (∑ i,p i)=rebound round x (∑ i,q i) := congrArg _ same

theorem count_admission_closes (round : ℝ → ℝ) (x : ℝ) (Admit : ℝ → Prop)
    (allCounts : ∀ k≤3, Admit (rebound round x k))
    (p : Fin 3 → ℕ) (bits : ∀ i,p i≤1) : Admit (rebound round x (∑ i,p i)) := by
  apply allCounts
  have h := Finset.sum_le_sum (s:=Finset.univ) (f:=p) (g:=fun _ => 1) (fun i _ => bits i)
  simpa using h

def initialScore (count : ℝ) (load drive : ℝ) : ℝ :=
  -2*count+4*(max (load+drive-2) 0)^2

theorem three_two_switch (s drive : ℝ) (pairLoad : ℝ)
    (pairZero : pairLoad+drive≤2) :
    initialScore 3 s drive-initialScore 2 pairLoad drive =
      4*(max (s+drive-2) 0)^2-2 := by
  have h : max (pairLoad+drive-2) 0=0 := max_eq_right (by linarith)
  simp only [initialScore,h]
  ring

theorem collective_beats_pair (s drive pairLoad : ℝ)
    (pairZero : pairLoad+drive≤2) (cost : 4*(max (s+drive-2) 0)^2<2) :
    initialScore 3 s drive < initialScore 2 pairLoad drive := by
  have h := three_two_switch s drive pairLoad pairZero
  linarith

theorem pair_beats_collective (s drive pairLoad : ℝ)
    (pairZero : pairLoad+drive≤2) (cost : 2<4*(max (s+drive-2) 0)^2) :
    initialScore 2 pairLoad drive < initialScore 3 s drive := by
  have h := three_two_switch s drive pairLoad pairZero
  linarith

/-- Source application of the owned Moebius definition: on a region where
all proper installed subsets have zero response, the full response is the
entire higher-order dividend. Native response fields may instantiate F. -/
theorem only_collective_dividend {I : Type*} [DecidableEq I]
    (F : Finset I → ℝ) (S : Finset I)
    (proper : ∀ T⊆S, T≠S → F T=0) : Deciding.interaction F S=F S := by
  unfold Deciding.interaction
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hne
    rw [proper T (Finset.mem_powerset.mp hT) hne,mul_zero]
  · simp

/-- Promotion uses the existing recursive theorem after the selected-action
and actual-update contract has been paid. It grants no new loading domain. -/
theorem promoted_actual_history {Q I B O : Type}
    (left right : Q → I → B) (update : Q → I → B → Q) (observe : Q → I → B → O)
    (same : ∀ q i,left q i=right q i) (q : Q) (events : List I) :
    ((ComponentWiring.transducer (ComponentRealization.actionProcess left update observe)).trace q events).map
      (fun p => (p.1,id p.2)) =
      (ComponentWiring.transducer (ComponentRealization.actionProcess right update observe)).trace q events := by
  exact ComponentHierarchy.actual_histories
    (ComponentHierarchy.Builds.promote (ComponentHierarchy.Builds.source
      (ComponentRealization.selected_action_realizes left right update observe same))) q events

end
end VerificationKernel.Mechanics.Recovered.JointPreparation

end

section

/-! Higher-grain construction consumes both complete fields at ONE boundary.
Private winners are deliberately absent from the hypotheses. Source/native
enclosures, common feasibility and actual update maps remain explicit. -/
namespace VerificationKernel.Mechanics.Recovered.JoinedOpenComponents
noncomputable section

theorem rounded_joint_interval (round : ℝ → ℝ) (hr : Monotone round)
    (f g lf uf lg ug : ℝ) (hf : lf ≤ f ∧ f ≤ uf) (hg : lg ≤ g ∧ g ≤ ug) :
    round (lf+lg) ≤ round (f+g) ∧ round (f+g) ≤ round (uf+ug) :=
  ⟨hr (add_le_add hf.1 hg.1),hr (add_le_add hf.2 hg.2)⟩

theorem joint_difference (f g f' g' ef eg load a b : ℝ)
    (hf : f'=f+ef) (hg : g'=g+eg) :
    (f'+g'+load)-(a+b+load)=(f+g)-(a+b)+ef+eg := by
  rw [hf,hg]
  ring

theorem complete_parent_prefix (round : ℝ → ℝ) (hr : Monotone round)
    (f g lf uf lg ug : ℕ → ℝ) (eligible : ℕ → Prop) (n a : ℕ)
    (ha : a<n) (he : eligible a)
    (left : ∀ b<n, eligible b → lf b ≤ f b ∧ f b ≤ uf b)
    (right : ∀ b<n, eligible b → lg b ≤ g b ∧ g b ≤ ug b)
    (earlier : ∀ b<n, eligible b → b<a → round (uf a+ug a) < round (lf b+lg b))
    (later : ∀ b<n, eligible b → a≤b →
      round (uf a+ug a) ≤ round (lf b+lg b) ∨ round (f a+g a)=round (f b+g b)) :
    ComponentChoiceFold.Prefix (fun b => round (f b+g b)) eligible n (some a) := by
  apply JointPreparation.enclosed_prefix _ (fun b => round (lf b+lg b))
    (fun b => round (uf b+ug b)) eligible n a ha he
  · intro b hb eb
    exact rounded_joint_interval round hr _ _ _ _ _ _ (left b hb eb) (right b hb eb)
  · exact earlier
  · exact later

theorem selected_nonidle (f : ℕ → ℝ) (eligible : ℕ → Prop) (n a j : ℕ)
    (hp : ComponentChoiceFold.Prefix f eligible n (some a))
    (hj : j<n) (ej : eligible j) (better : f j < f 0) : a≠0 := by
  intro h
  have hm := hp.2.2.1 j hj ej
  rw [h] at hm
  linarith

/-- Both states are updated with the SAME selected boundary. Nothing requires
that boundary to be either child's isolated minimum. -/
def jointUpdate {Q R I B : Type} (u : Q → I → B → Q) (v : R → I → B → R)
    (q : Q × R) (i : I) (b : B) : Q × R := (u q.1 i b,v q.2 i b)

theorem selected_joint_realizes {Q R I B O : Type}
    (left right : (Q × R) → I → B) (u : Q → I → B → Q) (v : R → I → B → R)
    (observe : (Q × R) → I → B → O) (same : ∀ q i,left q i=right q i) :
    ComponentWiring.Realizes
      (ComponentRealization.actionProcess left (jointUpdate u v) observe)
      (ComponentRealization.actionProcess right (jointUpdate u v) observe) id :=
  ComponentRealization.selected_action_realizes left right (jointUpdate u v) observe same

theorem joint_work_account (p q p' q' w v c d : ℕ)
    (left : p=p'+w+c) (right : q=q'+v+d) :
    p+q=(p'+q')+(w+v)+(c+d) := by omega

theorem joint_descent (p q p' q' : ℕ) (left : p'<p) (right : q'≤q) :
    p'+q'<p+q := by omega

/-- Several alternative physical routes write the same preparation bit. With
all-one results their ordered selected writes have this complete Boolean law. -/
theorem all_one_updates (guards : List Bool) (m : Bool) :
    guards.foldl (fun old selected => old || selected) m = (m || guards.any id) := by
  induction guards generalizing m with
  | nil => simp
  | cons g gs ih => simpa [Bool.or_assoc] using ih (m || g)

theorem complemented_write (g m v : Bool) :
    (if g then v else m) = (if !g then m else v) := by cases g <;> rfl

/-- The second promotion is an application of the already-owned recursive
history law, with its actual joint update and observation premises. -/
theorem promoted_joint_histories {Q R I B O : Type}
    (left right : (Q × R) → I → B) (u : Q → I → B → Q) (v : R → I → B → R)
    (observe : (Q × R) → I → B → O) (same : ∀ q i,left q i=right q i)
    (q : Q × R) (events : List I) :
    ((ComponentWiring.transducer (ComponentRealization.actionProcess left (jointUpdate u v) observe)).trace q events).map
      (fun p => (p.1,id p.2)) =
    (ComponentWiring.transducer (ComponentRealization.actionProcess right (jointUpdate u v) observe)).trace q events :=
  JointPreparation.promoted_actual_history left right (jointUpdate u v) observe same q events

end
end VerificationKernel.Mechanics.Recovered.JoinedOpenComponents

end
