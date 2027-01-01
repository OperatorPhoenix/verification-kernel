import VerificationKernel.Kernel.Source.CompleteRecords

/-!
# Boundary Equivalence

Distinguish equality of realized record relations from equality of their support.
-/

section

/-! Eliminate a seam only after matching its shared boundary. Exact support
substitution retains feasible endpoints but need not retain score ranges. -/
namespace VerificationKernel.Mechanics.Recovered.BoundarySupport
open Finset
noncomputable section
variable {Q R : Type*}

theorem realizes_append {P S : List (Stage Q R)} {a b c : Q} {u v : ℝ}
    (hp : Realizes P a b u) (hs : Realizes S b c v) :
    Realizes (P ++ S) a c (u + v) := by
  induction hp with
  | nil a => simpa only [List.nil_append, zero_add] using hs
  | @cons s ss a b r t hr hl tail ih =>
    simpa only [List.cons_append, add_assoc] using Realizes.cons hr hl (ih hs)

theorem realizes_split (P S : List (Stage Q R)) {a c : Q} {v : ℝ}
    (h : Realizes (P ++ S) a c v) :
    ∃ b u w, Realizes P a b u ∧ Realizes S b c w ∧ v = u + w := by
  induction P generalizing a c v with
  | nil => exact ⟨a, 0, v, .nil a, h, (zero_add v).symm⟩
  | cons s ss ih =>
    cases h with
    | @cons _ _ _ _ r t hr hl tail =>
      obtain ⟨b, u, w, hp, hs, he⟩ := ih tail
      exact ⟨b, s.read r + u, w, .cons hr hl hp, hs, by rw [he, add_assoc]⟩

theorem realizes_append_iff (P S : List (Stage Q R)) (a c : Q) (v : ℝ) :
    Realizes (P ++ S) a c v ↔
      ∃ b u w, Realizes P a b u ∧ Realizes S b c w ∧ v = u + w := by
  constructor
  · exact realizes_split P S
  · rintro ⟨b, u, w, hp, hs, rfl⟩
    exact realizes_append hp hs

variable [Fintype Q]

theorem evaluate_append (P S : List (Stage Q R)) (a c : Q) :
    evaluate (P ++ S) a c = join (evaluate P) (evaluate S) a c := by
  apply le_antisymm
  · by_cases h : evaluate (P ++ S) a c = ⊥
    · simp [h]
    · obtain ⟨v, hv, he⟩ := evaluate_attained (P ++ S) a c h
      obtain ⟨b, u, w, hp, hs, ht⟩ := realizes_split P S hv
      rw [he, ht, WithBot.coe_add]
      exact (add_le_add (realizes_le hp) (realizes_le hs)).trans
        (Finset.le_sup (f := fun b => evaluate P a b + evaluate S b c) (mem_univ _))
  · apply Finset.sup_le
    intro b _
    by_cases hp : evaluate P a b = ⊥
    · simp [hp]
    by_cases hs : evaluate S b c = ⊥
    · simp [hs]
    obtain ⟨u, hu, he⟩ := evaluate_attained P a b hp
    obtain ⟨v, hv, hf⟩ := evaluate_attained S b c hs
    rw [he, hf, ← WithBot.coe_add]
    exact realizes_le (realizes_append hu hv)

theorem evaluate_append_function (P S : List (Stage Q R)) :
    evaluate (P ++ S) = join (evaluate P) (evaluate S) := by
  funext a b
  exact evaluate_append P S a b

/-- This is a proof-profile substitution, not current execution equivalence. -/
theorem contextual_support_substitution (P S U V : List (Stage Q R))
    (h : evaluate U = evaluate V) :
    evaluate (P ++ U ++ S) = evaluate (P ++ V ++ S) := by
  simp only [evaluate_append_function, h]

theorem contextual_feasibility_substitution (P S U V : List (Stage Q R))
    (h : evaluate U = evaluate V) (a b : Q) :
    (∃ u, Realizes (P ++ U ++ S) a b u) ↔ ∃ v, Realizes (P ++ V ++ S) a b v := by
  have he := congrFun (congrFun (contextual_support_substitution P S U V h) a) b
  have hp := evaluate_eq_bot_iff (P ++ U ++ S) a b
  have hq := evaluate_eq_bot_iff (P ++ V ++ S) a b
  rw [he] at hp
  exact not_iff_not.mp (hp.symm.trans hq)

end
end VerificationKernel.Mechanics.Recovered.BoundarySupport

end

section

/-! A complete stateful source family, uniform in length and real weights.
The boundary retains whether the single selection has already been used. -/
namespace VerificationKernel.Mechanics.Recovered.OneUseSupport
open Finset BoundarySupport
noncomputable section

def stage (w : ℝ) : Stage Bool (Bool × Bool) where
  rows := {(false, false), (false, true), (true, true)}
  left := Prod.fst
  right := Prod.snd
  read := fun r => if r.1 = false ∧ r.2 = true then w else 0

def best : List ℝ → WithBot ℝ
  | [] => ⊥
  | w :: ws => max ↑w (best ws)

theorem profile_stage (w : ℝ) (a b : Bool) :
    profile (stage w) a b =
      if a then (if b then 0 else ⊥) else (if b then ↑w else 0) := by
  cases a <;> cases b <;> simp [profile, stage]

theorem evaluate_stages (ws : List ℝ) (a b : Bool) :
    evaluate (ws.map stage) a b =
      if a then (if b then 0 else ⊥) else (if b then best ws else 0) := by
  induction ws generalizing a b with
  | nil => cases a <;> cases b <;> simp [evaluate, best]
  | cons w ws ih =>
    cases a <;> cases b <;>
      simp [List.map_cons, evaluate, join, Fintype.univ_bool, profile_stage, ih, best]

theorem unused_exact (ws : List ℝ) : evaluate (ws.map stage) false false = 0 := by
  simp [evaluate_stages]

theorem spent_exact (ws : List ℝ) : evaluate (ws.map stage) true true = 0 := by
  simp [evaluate_stages]

theorem cannot_unspend (ws : List ℝ) : ¬ ∃ v, Realizes (ws.map stage) true false v := by
  apply (evaluate_eq_bot_iff _ _ _).mp
  simp [evaluate_stages]

theorem selected_exact (ws : List ℝ) : evaluate (ws.map stage) false true = best ws := by
  simp [evaluate_stages]

theorem optional_exact (ws : List ℝ) :
    max (evaluate (ws.map stage) false false) (evaluate (ws.map stage) false true) =
      max 0 (best ws) := by
  rw [unused_exact, selected_exact]

theorem bound_iff (ws : List ℝ) (M : ℝ) :
    max 0 (best ws) ≤ ↑M ↔ ∀ b v, Realizes (ws.map stage) false b v → v ≤ M := by
  rw [← optional_exact, max_le_iff, evaluate_le_iff, evaluate_le_iff]
  constructor
  · rintro ⟨hf, ht⟩ b v hv
    cases b
    · exact hf v hv
    · exact ht v hv
  · intro h
    exact ⟨h false, h true⟩

end
end VerificationKernel.Mechanics.Recovered.OneUseSupport

end

section

/-! Reuse complete realization relations at component grain. Upper support,
current decisions and literal record identity remain distinct contracts. -/
namespace VerificationKernel.Mechanics.Recovered.BoundarySupport
noncomputable section
variable {Q R X : Type*}

def RealizationRefines (U V : List (Stage Q R)) : Prop :=
  ∀ a b v, Realizes U a b v → Realizes V a b v

def RealizationEquiv (U V : List (Stage Q R)) : Prop :=
  ∀ a b v, Realizes U a b v ↔ Realizes V a b v

theorem realizationEquiv_iff (U V : List (Stage Q R)) :
    RealizationEquiv U V ↔ RealizationRefines U V ∧ RealizationRefines V U := by
  constructor
  · intro h
    exact ⟨fun a b v => (h a b v).mp, fun a b v => (h a b v).mpr⟩
  · rintro ⟨h, k⟩ a b v
    exact ⟨h a b v, k a b v⟩

theorem realization_refines_refl (U : List (Stage Q R)) : RealizationRefines U U :=
  fun _ _ _ h => h

theorem realization_refines_trans {U V W : List (Stage Q R)}
    (h : RealizationRefines U V) (k : RealizationRefines V W) : RealizationRefines U W :=
  fun a b v hv => k a b v (h a b v hv)

theorem contextual_realization_refines (P S U V : List (Stage Q R))
    (h : RealizationRefines U V) : RealizationRefines (P ++ U ++ S) (P ++ V ++ S) := by
  intro a c value hv
  obtain ⟨j, mid, last, hp, hs, rfl⟩ := realizes_split (P ++ U) S hv
  obtain ⟨i, first, middle, hpre, hu, rfl⟩ := realizes_split P U hp
  exact realizes_append (realizes_append hpre (h i j middle hu)) hs

theorem contextual_realization_equiv (P S U V : List (Stage Q R))
    (h : RealizationEquiv U V) : RealizationEquiv (P ++ U ++ S) (P ++ V ++ S) := by
  obtain ⟨h, k⟩ := (realizationEquiv_iff U V).mp h
  exact (realizationEquiv_iff _ _).mpr
    ⟨contextual_realization_refines P S U V h, contextual_realization_refines P S V U k⟩

/-- A local warranty must cover the middle records actually usable by its caller. -/
def ContextAdmits (P U S : List (Stage Q R)) (guard : Q → Q → ℝ → Prop) : Prop :=
  ∀ a c i j p u s, Realizes P a i p → Realizes U i j u → Realizes S j c s → guard i j u

theorem contextual_guarded_refines (P S U V : List (Stage Q R))
    (guard : Q → Q → ℝ → Prop)
    (caller : ContextAdmits P U S guard)
    (step_rule : ∀ a b v, guard a b v → Realizes U a b v → Realizes V a b v) :
    RealizationRefines (P ++ U ++ S) (P ++ V ++ S) := by
  intro a c value hv
  obtain ⟨j, mid, last, hp, hs, rfl⟩ := realizes_split (P ++ U) S hv
  obtain ⟨i, first, middle, hpre, hu, rfl⟩ := realizes_split P U hp
  exact realizes_append
    (realizes_append hpre (step_rule i j middle (caller a c i j first middle last hpre hu hs) hu)) hs

theorem contextual_guarded_equiv (P S U V : List (Stage Q R))
    (guard : Q → Q → ℝ → Prop)
    (left : ContextAdmits P U S guard) (right : ContextAdmits P V S guard)
    (step_rule : ∀ a b v, guard a b v → (Realizes U a b v ↔ Realizes V a b v)) :
    RealizationEquiv (P ++ U ++ S) (P ++ V ++ S) := by
  apply (realizationEquiv_iff _ _).mpr
  exact ⟨contextual_guarded_refines P S U V guard left (fun a b v hg => (step_rule a b v hg).mp),
    contextual_guarded_refines P S V U guard right (fun a b v hg => (step_rule a b v hg).mpr)⟩

theorem record_witness_transport {U V : List (Stage Q R)} (h : RealizationRefines U V)
    {rs : List R} {a b : Q} {v : ℝ} (hr : RecordTrace U rs a b v) :
    ∃ ss, RecordTrace V ss a b v :=
  (realizes_iff_trace V a b v).mp (h a b v ((realizes_iff_trace U a b v).mpr ⟨rs, hr⟩))

/-- The witness representation can change; no record bijection is required. -/
theorem refinement_of_record_expansion (U V : List (Stage Q R))
    (expand : ∀ rs a b v, RecordTrace U rs a b v → ∃ ss, RecordTrace V ss a b v) :
    RealizationRefines U V := by
  intro a b v h
  obtain ⟨rs, hr⟩ := (realizes_iff_trace U a b v).mp h
  exact (realizes_iff_trace V a b v).mpr (expand rs a b v hr)

theorem equivalence_of_record_expansions (U V : List (Stage Q R))
    (expand : ∀ rs a b v, RecordTrace U rs a b v → ∃ ss, RecordTrace V ss a b v)
    (represent : ∀ ss a b v, RecordTrace V ss a b v → ∃ rs, RecordTrace U rs a b v) :
    RealizationEquiv U V :=
  (realizationEquiv_iff U V).mpr
    ⟨refinement_of_record_expansion U V expand, refinement_of_record_expansion V U represent⟩

def originalRegion (D : Set X) (inlet : X → Q) (P : List (Stage Q R))
    (observe : X → Q → ℝ → Prop) : Set X :=
  {x | x ∈ D ∧ ∃ b v, Realizes P (inlet x) b v ∧ observe x b v}

theorem original_region_mono (D : Set X) (inlet : X → Q) (U V : List (Stage Q R))
    (observe : X → Q → ℝ → Prop) (h : RealizationRefines U V) :
    originalRegion D inlet U observe ⊆ originalRegion D inlet V observe := by
  rintro x ⟨hx, b, v, hr, ho⟩
  exact ⟨hx, b, v, h (inlet x) b v hr, ho⟩

theorem original_region_eq (D : Set X) (inlet : X → Q) (U V : List (Stage Q R))
    (observe : X → Q → ℝ → Prop) (h : RealizationEquiv U V) :
    originalRegion D inlet U observe = originalRegion D inlet V observe := by
  obtain ⟨h, k⟩ := (realizationEquiv_iff U V).mp h
  exact Set.Subset.antisymm (original_region_mono D inlet U V observe h)
    (original_region_mono D inlet V U observe k)

theorem contextual_original_region_eq (D : Set X) (inlet : X → Q)
    (P S U V : List (Stage Q R)) (observe : X → Q → ℝ → Prop)
    (h : RealizationEquiv U V) :
    originalRegion D inlet (P ++ U ++ S) observe =
      originalRegion D inlet (P ++ V ++ S) observe :=
  original_region_eq D inlet _ _ observe (contextual_realization_equiv P S U V h)

theorem complete_observation_iff {U V : List (Stage Q R)} (h : RealizationEquiv U V)
    (a : Q) (observe : Q → ℝ → Prop) :
    (∀ b v, Realizes U a b v → observe b v) ↔
      (∀ b v, Realizes V a b v → observe b v) := by
  constructor
  · intro hu b v hv
    exact hu b v ((h a b v).mpr hv)
  · intro hv b v hu
    exact hv b v ((h a b v).mp hu)

theorem singleton_realization_iff (s : Stage Q R) (a b : Q) (v : ℝ) :
    Realizes [s] a b v ↔ ∃ r ∈ s.rows, s.left r = a ∧ s.right r = b ∧ s.read r = v := by
  constructor
  · intro h
    cases h with
    | @cons _ _ _ _ r t hr hl tail =>
      cases tail
      exact ⟨r, hr, hl, rfl, (add_zero _).symm⟩
  · rintro ⟨r, hr, hl, hb, rfl⟩
    have h : Realizes [s] a b (s.read r + 0) := .cons hr hl (hb.symm ▸ .nil b)
    simpa only [add_zero] using h

end
end VerificationKernel.Mechanics.Recovered.BoundarySupport

end
