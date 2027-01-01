import VerificationKernel.Kernel.Composition.ParentRegions
import VerificationKernel.Kernel.Numerics.SoftmaxBound

/-!
# Decision Witnesses

Checked examples for parent uncertainty, score envelopes and the softmax remainder.
-/

section

/-! Symbolic premise controls for RX1. No floating point or source evaluation. -/
namespace VerificationKernel.Mechanics.Recovered.SoftmaxRemainderControls
open Finset SoftmaxRemainder
noncomputable section

/-- An arbitrary score shift need not leave denominator at least one. -/
theorem uncentered_denominator_below_one :
    1 + mass (fun (_ : Unit) => (1 : ℝ)) (fun _ => (-1 : ℝ)) < 1 := by
  have h : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  simpa [mass] using h

/-- One address has identically zero remainder, even at a nonzero deviation. -/
theorem singleton_remainder_zero :
    remainder (fun (_ : Unit) => (1 : ℝ)) (fun _ => (1 : ℝ)) () = 0 := by
  have hz : 1 + mass (fun (_ : Unit) => (1 : ℝ)) (fun _ => (1 : ℝ)) ≠ 0 :=
    (denominator_pos _ _ (by simp) (by simp)).ne'
  simpa using remainder_sum (fun (_ : Unit) => (1 : ℝ)) (fun _ => (1 : ℝ))
    (by simp) hz

/-- Dropping kappa for a non-mean payload center contradicts that singleton. -/
theorem omitted_center_term_nonzero :
    (curvature 1 - (Real.exp 1 - 1) * 1) / (1 + (Real.exp 1 - 1)) ≠ 0 := by
  have he : (curvature 1 - (Real.exp 1 - 1) * 1) / (1 + (Real.exp 1 - 1)) =
      (-1 : ℝ) / Real.exp 1 := by
    unfold curvature
    congr 1 <;> ring
  rw [he]
  exact div_ne_zero (by norm_num) (Real.exp_ne_zero _)

def p2 : Fin 2 → ℝ := fun _ => 1 / 2
def u2 : Fin 2 → ℝ := ![1, -1]

theorem p2_sum : ∑ i, p2 i = 1 := by norm_num [p2, Fin.sum_univ_two]
theorem u2_centered : mean p2 u2 = 0 := by norm_num [mean, p2, u2, Fin.sum_univ_two]

theorem two_address_mass_pos : 0 < mass p2 u2 := by
  rw [centered_mass p2 u2 u2_centered]
  obtain ⟨t, _, ht⟩ := exp_lagrange (1 : ℝ)
  have hc : 0 < curvature 1 := by rw [ht]; positivity
  have hm := curvature_nonneg (-1 : ℝ)
  norm_num [p2, u2, Fin.sum_univ_two]
  linarith

/-- Even with both centers chosen correctly, the normalization cross term
cannot be dropped. The wrong formula differs by the strictly positive W/Z. -/
theorem omitted_cross_term_error :
    (∑ i, (p2 i * curvature (u2 i) / (1 + mass p2 u2)) * u2 i) -
      (∑ i, remainder p2 u2 i * u2 i) = mass p2 u2 / (1 + mass p2 u2) := by
  have hz : 1 + mass p2 u2 ≠ 0 := by have h := two_address_mass_pos; linarith
  have h := consumer_identity p2 u2 u2 (0 : ℝ) p2_sum hz
  have hc : (∑ i, p2 i • (u2 i - (0 : ℝ))) = 0 := by
    norm_num [p2, u2, Fin.sum_univ_two]
  rw [hc, smul_zero, add_zero] at h
  simp only [smul_eq_mul, sub_zero] at h
  rw [h]
  simp only [Fin.sum_univ_two, p2, u2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  field_simp
  ring

theorem omitted_cross_term_really_wrong :
    (∑ i, (p2 i * curvature (u2 i) / (1 + mass p2 u2)) * u2 i) ≠
      ∑ i, remainder p2 u2 i * u2 i := by
  have hpos : 0 < mass p2 u2 / (1 + mass p2 u2) :=
    div_pos two_address_mass_pos (by have h := two_address_mass_pos; linarith)
  have h := omitted_cross_term_error
  intro he
  rw [he, sub_self] at h
  linarith

/-- A constant payload is an exact null direction, for arbitrary row size. -/
theorem common_payload_zero {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p u : I → ℝ) (v : E) (hp : ∑ i, p i = 1) (hz : 1 + mass p u ≠ 0) :
    ∑ i, remainder p u i • v = 0 := by
  rw [← sum_smul, remainder_sum p u hp hz, zero_smul]

end
end VerificationKernel.Mechanics.Recovered.SoftmaxRemainderControls

end

section

/-! Exact constructed controls for the numerical-contact interface. These are
not hardware observations or learned-source admissions. Every finite future
is covered by the owned simulation, not by testing a finite path roster. -/
namespace VerificationKernel.Mechanics.Recovered.ParentUncertaintyControls
noncomputable section
open NormalizedSetDecision ParentUncertainty

abbrev State := ℕ × Fin 3

def allowed (_ : State) (_ : Unit) : Set (Fin 3) := {j | j ≠ 2}
def invariant (q : State) : Prop := q.2 ≠ 2
def choice (variant : Bool) : Fin 3 := if variant then 1 else 0

def update (q : State) (_ : Unit) (j : Fin 3) : State :=
  (if j=2 then q.1 else q.1+1, j)

def source (variant : Bool) : Transducer State Unit (Fin 3) ℕ where
  out _ _ := choice variant
  step q e := update q e (choice variant)
  obs := Prod.fst

def reference (n : ℕ) (_ : Unit) : Unit × ℕ := ((),n+1)
def realScore (j : Fin 3) : ℝ := if j=2 then 0 else 2
def nativeScore (variant : Bool) (j : Fin 3) : ℝ :=
  if j=2 then 0 else if j=choice variant then 3 else 2

theorem actual_maximizer (b : Bool) : Maximizes (nativeScore b) (choice b) := by
  intro j
  cases b <;> fin_cases j <;> norm_num [nativeScore,choice,Fin.ext_iff]

theorem contacts (b : Bool) (q : State) (e : Unit) :
    ∀ s ∈ allowed q e, ∀ j, j ∉ allowed q e →
      realScore s-realScore j-1 ≤ nativeScore b s-nativeScore b j := by
  intro s hs j hj
  have hs' : s≠2 := hs
  have hj' : j=2 := by simpa [allowed] using hj
  subst j
  by_cases hc : s=choice b
  · subst s
    norm_num [realScore,nativeScore,hs']
  · norm_num [realScore,nativeScore,hs',hc]

theorem outside_gap (q : State) (e : Unit) :
    ∀ j, j ∉ allowed q e → ∃ s ∈ allowed q e, (1:ℝ) < realScore s-realScore j := by
  intro j hj
  have hj' : j=2 := by simpa [allowed] using hj
  subst j
  exact ⟨0,by change (0:Fin 3)≠2; decide,by norm_num [realScore,Fin.ext_iff]⟩

theorem parent_contract :
    Realizes invariant allowed Prod.fst update (fun _ => ()) reference := by
  intro q e j _ hj
  have hj' : j≠2 := hj
  simp [update,reference,hj']

theorem invariant_closed (q : State) (e : Unit) (j : Fin 3)
    (hj : j ∈ allowed q e) : invariant (update q e j) := hj

/-- The real safe scores tie. Their native winner may differ without affecting
the parent, while the outside row is excluded by a strict nonzero contact gap. -/
theorem complete_future (b : Bool) (q : State) (w : List Unit) (hq : invariant q) :
    (q.1, ((source b).trace q w).map (fun p => ((),p.2))) =
      (parent reference id).fullTrace q.1 w := by
  apply native_hidden_future (source b) invariant allowed Prod.fst update (fun _ => ()) id
    reference id (fun _ _ => realScore) (fun _ _ => nativeScore b) (fun _ _ _ _ => 1)
    _ _ _ _ _ parent_contract _ q w hq
  · intro s e _
    exact actual_maximizer b
  · intro s e _
    exact contacts b s e
  · intro s e _
    exact outside_gap s e
  · intro s e _
    rfl
  · intro s e j _ hj
    exact invariant_closed s e j hj
  · intro s _
    rfl

theorem different_winners_same_future (q : State) (w : List Unit) (hq : invariant q) :
    (source false).out q () ≠ (source true).out q () ∧
    (q.1, ((source false).trace q w).map (fun p => ((),p.2))) =
      (q.1, ((source true).trace q w).map (fun p => ((),p.2))) := by
  constructor
  · norm_num [source,choice]
  · exact (complete_future false q w hq).trans (complete_future true q w hq).symm

/-- Excluding the third row is consequential: it would break parent progress. -/
theorem outside_breaks_parent (q : State) :
    (update q () 2).1 ≠ (reference q.1 ()).2 := by
  simp [update,reference]

end
end VerificationKernel.Mechanics.Recovered.ParentUncertaintyControls

end

section

/-! Mathematical discriminators, not empirical model or native-runtime checks.
One continuous score family gives exact parent regions and hidden fine switches. -/
namespace VerificationKernel.Mechanics.Recovered.ScoreEnvelopeControls
noncomputable section
open NormalizedSetDecision ScoreEnvelope

def scores (x b : ℝ) (j : Fin 3) : ℝ := if j = 0 then x else if j = 1 then -x else b
def group (j : Fin 3) : Fin 2 := if j = 2 then 0 else 1

theorem group_onto : Function.Surjective group := by
  intro k
  fin_cases k
  · exact ⟨2,rfl⟩
  · exact ⟨0,rfl⟩

theorem outside_envelope (x b : ℝ) : envelope group group_onto (scores x b) 0 = b := by
  apply envelope_eq
  · intro j hj
    fin_cases j <;> simp_all [group,scores]
  · exact ⟨2,rfl,by norm_num [scores,Fin.ext_iff]⟩

theorem paired_envelope (x b : ℝ) :
    envelope group group_onto (scores x b) 1 = max x (-x) := by
  apply envelope_eq
  · intro j hj
    fin_cases j
    · simp [scores]
    · simp [scores]
    · norm_num [group,Fin.ext_iff] at hj
  · rcases le_total x (-x) with h | h
    · exact ⟨1,rfl,by simp [scores,max_eq_right h]⟩
    · exact ⟨0,rfl,by simp [scores,max_eq_left h]⟩

theorem paired_region (x b : ℝ) :
    (∀ j, Maximizes (scores x b) j → group j = 1) ↔ b < max x (-x) := by
  rw [all_one_iff group group_onto]
  constructor
  · intro h
    simpa only [outside_envelope,paired_envelope] using h 0 (by decide)
  · intro h k hk
    fin_cases k
    · change envelope group group_onto (scores x b) 0 < envelope group group_onto (scores x b) 1
      simpa only [outside_envelope,paired_envelope] using h
    · exact False.elim (hk rfl)

theorem outside_region (x b : ℝ) :
    (∀ j, Maximizes (scores x b) j → group j = 0) ↔ max x (-x) < b := by
  rw [all_one_iff group group_onto]
  constructor
  · intro h
    simpa only [outside_envelope,paired_envelope] using h 1 (by decide)
  · intro h k hk
    fin_cases k
    · exact False.elim (hk rfl)
    · change envelope group group_onto (scores x b) 1 < envelope group group_onto (scores x b) 0
      simpa only [outside_envelope,paired_envelope] using h

/-- Distinct fine winners can belong to one uninterrupted parent regime. -/
theorem internal_switch :
    FirstMax (scores (-1) (-2)) 1 ∧ FirstMax (scores 1 (-2)) 0 ∧ group 1 = group 0 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,rfl⟩
  · intro j
    fin_cases j <;> norm_num [scores]
  · intro j hj
    fin_cases j <;> norm_num [scores] at *
  · intro j
    fin_cases j <;> norm_num [scores]
  · intro j hj
    exact False.elim (not_lt_of_ge (Fin.zero_le j) hj)

/-- Class label zero wins a naive coarse tie, but the fine selector's class is one. -/
theorem naive_class_priority_wrong :
    FirstMax (scores 0 0) 0 ∧
    FirstMax (envelope group group_onto (scores 0 0)) 0 ∧
    EnvelopeFirst group group_onto (scores 0 0) 1 ∧ group 0 ≠ 0 := by
  have hf : FirstMax (scores 0 0) 0 := by
    constructor
    · intro j
      fin_cases j <;> norm_num [scores]
    · intro j hj
      exact False.elim (not_lt_of_ge (Fin.zero_le j) hj)
  refine ⟨hf,⟨?_,?_⟩,(envelope_first_iff group group_onto (scores 0 0) 1).2 ⟨0,rfl,hf⟩,by decide⟩
  · intro k
    fin_cases k
    · change envelope group group_onto (scores 0 0) 0 ≤ envelope group group_onto (scores 0 0) 0
      exact le_rfl
    · change envelope group group_onto (scores 0 0) 1 ≤ envelope group group_onto (scores 0 0) 0
      rw [paired_envelope,outside_envelope]
      norm_num
  · intro k hk
    exact False.elim (not_lt_of_ge (Fin.zero_le k) hk)

theorem boundary_is_not_all_one :
    envelope group group_onto (scores 1 1) 0 = envelope group group_onto (scores 1 1) 1 ∧
    ¬ (∀ j, Maximizes (scores 1 1) j → group j = 1) := by
  rw [outside_envelope,paired_envelope,paired_region]
  norm_num

theorem empty_label_not_admitted : ¬ Function.Surjective (fun _ : Fin 3 => (0 : Fin 2)) := by
  intro h
  obtain ⟨_,he⟩ := h 1
  norm_num at he

theorem behavior_descends : ∀ b : Bool, ∀ j,
    Maximizes (scores (if b then 2 else 1) 0) j → group j = 1 := by
  intro b
  apply (paired_region _ _).2
  cases b <;> norm_num

/-- Same parent decision does not imply numerical envelope factorization. -/
theorem envelope_does_not_descend :
    ¬ ∃ M : Unit → Fin 2 → ℝ, ∀ b : Bool, ∀ k,
      envelope group group_onto (scores (if b then 2 else 1) 0) k = M () k := by
  have hno := no_factor_of_witness (fun _ : Bool => ())
    (fun b : Bool => envelope group group_onto (scores (if b then 2 else 1) 0) 1)
    (s := false) (t := true) rfl (by rw [paired_envelope,paired_envelope]; norm_num)
  rintro ⟨M,hM⟩
  exact hno ⟨fun u => M u 1,fun b => hM b 1⟩

/-- The formerly hidden envelope difference is exposed by loading the outside class. -/
theorem decision_only_not_load_stable :
    (∀ j, Maximizes (scores 1 (3/2)) j → group j = 0) ∧
    (∀ j, Maximizes (scores 2 (3/2)) j → group j = 1) := by
  constructor
  · apply (outside_region _ _).2
    norm_num
  · apply (paired_region _ _).2
    norm_num

end
end VerificationKernel.Mechanics.Recovered.ScoreEnvelopeControls

end
