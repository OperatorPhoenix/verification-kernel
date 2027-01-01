import VerificationKernel.Kernel.Composition.CausalWiring
import VerificationKernel.Kernel.Composition.ResourceChoice
import VerificationKernel.Kernel.Composition.SharedResponse

/-!
# Joint Realization

Replace a functional component through joint port correspondence and complete native difference accounts.
-/

section

/-! Exact joint response and native difference accounts for replacing a
source-derived functional component. Native operands and contacts are explicit
premises. Source guard/range admission is not inferred from these identities.
Complete selection and protected histories remain the owned owners. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentRealization
open scoped BigOperators
noncomputable section

section Response
variable {I H O : Type*} [Fintype I] [Fintype H]

/-- One joint field; the same hidden contact supplies every output. -/
theorem joint_response_expansion (K : H → I → ℝ) (k eta : H → ℝ)
    (W : O → H → ℝ) (d : H → ℝ) (b xi : O → ℝ) (m : I → ℝ) (o : O) :
    (∑ j, (W o j*d j)*((∑ i, K j i*m i)+k j+eta j))+b o+xi o =
      (∑ i, (∑ j, W o j*d j*K j i)*m i)+
      (∑ j, W o j*d j*k j)+b o+(∑ j, W o j*d j*eta j)+xi o := by
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]
  ring

theorem active_response (z : H → ℝ) (active : H → Prop) [DecidablePred active]
    (positive : ∀ j, active j → 0 ≤ z j)
    (negative : ∀ j, ¬ active j → z j ≤ 0) :
    ∀ j, max (z j) 0 = (if active j then 1 else 0)*z j := by
  intro j
  by_cases h : active j
  · simp [h, max_eq_left (positive j h)]
  · simp [h, max_eq_right (negative j h)]

theorem coefficient_contact (A Ahat : I → ℝ) (m : I → ℝ)
    (c chat sourceContact targetContact : ℝ) :
    ((∑ i, Ahat i*m i)+chat+targetContact) -
      ((∑ i, A i*m i)+c+sourceContact) =
      (∑ i, (Ahat i-A i)*m i)+(chat-c)+targetContact-sourceContact := by
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  ring

theorem shared_contact_difference (left right : H → ℝ) (eta : H → ℝ) :
    (∑ j, right j*eta j)-(∑ j, left j*eta j) =
      ∑ j, (right j-left j)*eta j := by
  simp only [sub_mul, Finset.sum_sub_distrib]

theorem common_contact_cancels (weights eta : H → ℝ) :
    (∑ j, weights j*eta j)-(∑ j, weights j*eta j) = 0 := sub_self _

end Response

section NativePremises

/-- The one-operation enclosure recurrence. The rounding contract is a
premise; this is not an implementation proof of IEEE arithmetic. -/
theorem perturbed_round_bound (round : ℝ → ℝ) (y e u tiny M E : ℝ)
    (hu : 0 ≤ u) (hy : |y| ≤ M) (he : |e| ≤ E)
    (hr : |round (y+e)-(y+e)| ≤ u*|y+e|+tiny) :
    |round (y+e)-y| ≤ (1+u)*E+u*M+tiny := by
  have hs : |y+e| ≤ M+E := (abs_add_le y e).trans (add_le_add hy he)
  have ht : |round (y+e)-y| ≤ |round (y+e)-(y+e)|+|e| := by
    calc |round (y+e)-y| = |(round (y+e)-(y+e))+e| := by congr 1; ring
         _ ≤ _ := abs_add_le _ _
  have hm := mul_le_mul_of_nonneg_left hs hu
  linarith

theorem positive_native_guard (real native error : ℝ)
    (contact : |native-real| ≤ error) (guard : error < real) : 0 < native := by
  have h := (abs_le.mp contact).1
  linarith

theorem negative_native_guard (real native error : ℝ)
    (contact : |native-real| ≤ error) (guard : real < -error) : native < 0 := by
  have h := (abs_le.mp contact).2
  linarith

end NativePremises

section Choice

theorem complete_difference (f g : ℕ → ℝ) (a b : ℕ) :
    g b-g a = (f b-f a)+(g b-f b)-(g a-f a) := by ring

/-- The actual native differences preserve the original finite first minimum.
All source/loading contacts must already be included in f and g. -/
theorem ordered_replacement (f g : ℕ → ℝ) (eligible : ℕ → Prop)
    (n a : ℕ) (original : ComponentChoiceFold.Prefix f eligible n (some a))
    (earlier : ∀ b<n, eligible b → b<a →
      (g a-f a)-(g b-f b) < f b-f a)
    (later : ∀ b<n, eligible b → a≤b →
      (g a-f a)-(g b-f b) ≤ f b-f a) :
    ComponentChoiceFold.Prefix g eligible n (some a) := by
  refine (ComponentChoiceFold.prefix_some_iff g eligible n a).mpr ⟨original.1, original.2.1, ?_, ?_⟩
  · intro b hb eb before
    linarith only [earlier b hb eb before]
  · intro b hb eb after
    linarith only [later b hb eb after]

/-- A one-sided difference bound is sufficient; it need not be attained. -/
theorem bounded_ordered_replacement (f g bound : ℕ → ℝ)
    (eligible : ℕ → Prop) (n a : ℕ)
    (original : ComponentChoiceFold.Prefix f eligible n (some a))
    (contact : ∀ b<n, eligible b → (g a-f a)-(g b-f b) ≤ bound b)
    (earlier : ∀ b<n, eligible b → b<a → bound b < f b-f a)
    (later : ∀ b<n, eligible b → a≤b → bound b ≤ f b-f a) :
    ComponentChoiceFold.Prefix g eligible n (some a) := by
  apply ordered_replacement f g eligible n a original
  · intro b hb he hba
    exact lt_of_le_of_lt (contact b hb he) (earlier b hb he hba)
  · intro b hb he hab
    exact le_trans (contact b hb he) (later b hb he hab)

theorem loaded_difference (f g load nativeLeft nativeRight : ℕ → ℝ)
    (a b : ℕ) :
    ((g b+load b+nativeRight b)-(g a+load a+nativeRight a)) -
      ((f b+load b+nativeLeft b)-(f a+load a+nativeLeft a)) =
      (g b-f b)-(g a-f a)+
        (nativeRight b-nativeLeft b)-(nativeRight a-nativeLeft a) := by ring

end Choice

section Future
variable {Q I B O : Type}

def actionProcess (choose : Q → I → B) (update : Q → I → B → Q)
    (observe : Q → I → B → O) : ComponentWiring.Proc Q I (B × O) :=
  fun q i => ((choose q i,observe q i (choose q i)),update q i (choose q i))

/-- Equal complete selections justify the same actual consumer/update, even
when unobserved numerical response fields differ. Domains are admitted types;
the source-specific invariant and loading closure still have to be supplied. -/
theorem selected_action_realizes (left right : Q → I → B)
    (update : Q → I → B → Q) (observe : Q → I → B → O)
    (same : ∀ q i, left q i=right q i) :
    ComponentWiring.Realizes (actionProcess left update observe)
      (actionProcess right update observe) id := by
  intro q i
  simp [actionProcess,ComponentWiring.imagePair,same]

end Future
end
end VerificationKernel.Mechanics.Recovered.ComponentRealization

end
