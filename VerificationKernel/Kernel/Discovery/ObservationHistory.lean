import VerificationKernel.Kernel.Discovery.Memory
import Mathlib.Analysis.Fourier.ZMod

/-!
# Observation History

Account for reset history and the corresponding spectral distinction.
-/

section

namespace VerificationKernel.Mechanics.Recovered.ResetMemoryHistory
open Function
open scoped BigOperators
noncomputable section

/-- At a reset storage zero one knows a proposal score, including on an exposed zero. -/
theorem reset_zero_iff (i p : ℝ) : Real.sigmoid i * Real.tanh p = 0 ↔ p = 0 := by
  rw [mul_eq_zero]
  simp only [(ne_of_gt (Real.sigmoid_pos i)),false_or]
  simpa using (Real.tanh_injective.eq_iff (a := p) (b := 0))

theorem exposed_score_unique (a b c : ℝ) (nz : c ≠ 0)
    (h : Real.sigmoid a * Real.tanh c = Real.sigmoid b * Real.tanh c) : a = b := by
  apply Real.sigmoid_strictMono.injective
  apply mul_right_cancel₀ _ h
  intro hz
  exact nz (Real.tanh_injective (by simpa using hz : Real.tanh c = Real.tanh 0))

/-- Eliminating the common recurrent addend leaves the same original projection at all recovered rows. -/
theorem gate_pullback {A B : Type*} [AddRightCancelSemigroup B] (read : A → B)
    (injective : Injective read) (old : B) {x y : A} (same : read x+old=read y+old) : x=y :=
  injective (add_right_cancel same)

/-- A missing set of exposure columns is precisely replaced by the proposal observations
+on that set. Injectivity of the corresponding principal restriction closes the joint read. -/
theorem mixed_columns {I : Type*} [Fintype I] (Z : Finset I) (D : I → I → ℝ) (w : I → ℝ)
    (outside : ∀ i ∉ Z, w i = 0)
    (proposal : ∀ j ∈ Z, ∑ i, w i * D i j = 0)
    (minor : ∀ v : I → ℝ, (∀ j ∈ Z, ∑ i ∈ Z, v i * D i j = 0) → ∀ i ∈ Z, v i = 0) :
    ∀ i, w i = 0 := by
  classical
  have restricted : ∀ j ∈ Z, ∑ i ∈ Z, w i * D i j = 0 := by
    intro j hj
    rw [← proposal j hj]
    apply Finset.sum_subset (Finset.subset_univ Z)
    intro i _ hi
    rw [outside i hi,zero_mul]
  intro i
  by_cases hi : i ∈ Z
  · exact minor w restricted i hi
  · exact outside i hi

/-- Observing a common upper state and a receiving query identifies precisely the
independent original arm modulo its kernel. -/
theorem joined_original_fiber {U V X Y : Type*} [AddCommGroup V] [AddCommGroup Y]
    (f : U → X) (hf : Injective f) (A : V →+ Y) (masked : U → Y)
    (u u' : U) (v v' : V) :
    (f u, A v + masked u) = (f u', A v' + masked u') ↔ u=u' ∧ A (v-v')=0 := by
  constructor
  · intro h
    have he : u=u' := hf (congrArg Prod.fst h)
    subst u'
    have hq : A v + masked u = A v' + masked u := congrArg Prod.snd h
    exact ⟨rfl,by rw [map_sub,add_right_cancel hq,sub_self]⟩
  · rintro ⟨rfl,h⟩
    rw [map_sub,sub_eq_zero] at h
    rw [h]

theorem history_from_observed_edges {X S Y : Type*} (advance : S → X → S)
    (sourceRead : X → Y) (decode : S → S → Y) (rs : ℕ → S) (x : ℕ → X)
    (actual : ∀ t, rs (t+1)=advance (rs t) (x t))
    (edge : ∀ t, decode (rs t) (advance (rs t) (x t))=sourceRead (x t)) :
    ∀ t, decode (rs t) (rs (t+1))=sourceRead (x t) := by
  intro t; rw [actual,edge]

theorem bounded_companion (v error : ℝ) (h : |error| ≤ 1/4) (base : v=1/2) :
    1/4 ≤ v+error ∧ v+error ≤ 3/4 := by
  rw [abs_le] at h
  constructor <;> linarith [h.1,h.2]

end
end VerificationKernel.Mechanics.Recovered.ResetMemoryHistory

end

section

namespace VerificationKernel.Mechanics.Recovered.SeparatedSpectrum
open Finset
open scoped ComplexConjugate BigOperators
noncomputable section

variable {N : ℕ} [NeZero N]

def corr (x : ZMod N → ℂ) (l : ZMod N) := ∑ j, x j * x (l+j)

/-- Fourier transform of the actual cyclic pair account. No independent phase assignments. -/
theorem transform_corr (x : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (corr x) k = ZMod.dft x (-k) * ZMod.dft x k := by
  rw [mul_comm (ZMod.dft x (-k)) (ZMod.dft x k)]
  simp only [ZMod.dft_apply,corr,smul_eq_mul,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (Equiv.addRight i)
  intro l
  change ZMod.stdAddChar (-(l*k))*(x i*x (l+i)) =
    (ZMod.stdAddChar (-((l+i)*k))*x (l+i))*(ZMod.stdAddChar (-(i * -k))*x i)
  have h : -(l*k) = -(i * -k) + -((l+i)*k) := by ring
  rw [h, AddChar.map_add_eq_mul]; ring

theorem conjugate_input (x : ZMod N → ℝ) (k : ZMod N) :
    ZMod.dft (fun j => (x j : ℂ)) (-k) = conj (ZMod.dft (fun j => (x j : ℂ)) k) := by
  simp only [ZMod.dft_apply,smul_eq_mul,map_sum,map_mul,Complex.conj_ofReal,mul_neg,neg_neg]
  apply sum_congr rfl
  intro i _
  congr 1
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,← Circle.coe_inv_eq_conj]
  congr 1
  rw [AddChar.map_neg_eq_inv,inv_inv]

theorem inverse_power (x : ZMod N → ℝ) :
    ZMod.dft.symm (fun k => conj (ZMod.dft (fun j => (x j : ℂ)) k) *
                            ZMod.dft (fun j => (x j : ℂ)) k) = corr (fun j => (x j : ℂ)) := by
  have h : (fun k => conj (ZMod.dft (fun j => (x j : ℂ)) k) * ZMod.dft (fun j => (x j : ℂ)) k) =
      ZMod.dft (corr (fun j => (x j : ℂ))) := by
    funext k
    rw [transform_corr,conjugate_input]
  rw [h,LinearEquiv.symm_apply_apply]

/-- The Fourier inverse of the missing zero bin has a common contribution at every lag. -/
theorem empty_lag_eliminates_dc (dc knownEmpty knownRead lag : ℝ)
    (empty : dc+knownEmpty=0) (read : dc+knownRead=lag) : knownRead-knownEmpty=lag := by linarith

def weight (n l d : ℤ) : ℝ := if d=l ∨ d=l-n then 1 else 0

def crossAccount {m : ℕ} (x : Fin m → ℝ) (a : ℝ) (l : ℤ) : ℝ :=
    (∑ i, ∑ j, weight (4*(m:ℤ)) l ((j.val:ℤ)-i.val)*x i*x j)
  + weight (4*(m:ℤ)) l 0*a*a
  + ∑ i, (weight (4*(m:ℤ)) l (2*(m:ℤ)-i.val)+weight (4*(m:ℤ)) l ((i.val:ℤ)-2*m))*a*x i

theorem old_products_vanish {m : ℕ} (l : ℤ) (hl : (m:ℤ)≤l) (hu : l≤2*(m:ℤ)) (i j : Fin m) :
    weight (4*(m:ℤ)) l ((j.val:ℤ)-i.val)=0 := by
  have hi := i.isLt;have hj := j.isLt
  simp [weight,show ¬((j.val:ℤ)-i.val=l ∨ (j.val:ℤ)-i.val=l-4*m) by omega]

theorem empty_cross {m : ℕ} (hm : 0<m) (x : Fin m → ℝ) (a : ℝ) :
    crossAccount x a (m:ℤ)=0 := by
  have h0 : weight (4*(m:ℤ)) m 0=0 := by simp [weight,show ¬((0:ℤ)=m ∨ (0:ℤ)=m-4*m) by omega]
  have hp (i : Fin m) : weight (4*(m:ℤ)) m (2*m-i.val)=0 := by
    have := i.isLt
    simp [weight,show ¬(2*(m:ℤ)-i.val=m ∨ 2*(m:ℤ)-i.val=m-4*m) by omega]
  have hn (i : Fin m) : weight (4*(m:ℤ)) m ((i.val:ℤ)-2*m)=0 := by
    have := i.isLt
    simp [weight,show ¬((i.val:ℤ)-2*m=m ∨ (i.val:ℤ)-2*m=m-4*m) by omega]
  simp [crossAccount,old_products_vanish (m:ℤ) le_rfl (by omega),h0,hp,hn]

theorem separated_read {m : ℕ} (x : Fin m → ℝ) (a : ℝ) (j : Fin m) :
    crossAccount x a (2*(m:ℤ)-j.val) = (if j.val=0 then 2 else 1)*a*x j := by
  let l := 2*(m:ℤ)-j.val
  have hj := j.isLt
  have h0 : weight (4*(m:ℤ)) l 0=0 := by
    simp [weight,l,show ¬((0:ℤ)=2*m-j.val ∨ (0:ℤ)=2*m-j.val-4*m) by omega]
  have one (i : Fin m) : weight (4*(m:ℤ)) l (2*m-i.val)+weight (4*(m:ℤ)) l ((i.val:ℤ)-2*m) =
      if i=j then (if j.val=0 then 2 else 1) else 0 := by
    have hi := i.isLt
    by_cases eq : i=j
    · subst i
      simp only [weight,if_pos rfl, l, true_or,eq_self_iff_true,ite_true]
      by_cases zero : j.val=0
      · rw [if_pos zero,if_pos (Or.inr (by omega))]; norm_num
      · rw [if_neg zero,if_neg (by omega)]; norm_num
    · have ne : i.val ≠ j.val := fun e => eq (Fin.ext e)
      simp only [eq,if_false,weight,l,if_neg (show ¬(2*(m:ℤ)-i.val=2*m-j.val ∨ 2*(m:ℤ)-i.val=2*m-j.val-4*m) by omega),
        if_neg (show ¬((i.val:ℤ)-2*m=2*m-j.val ∨ (i.val:ℤ)-2*m=2*m-j.val-4*m) by omega),add_zero]
  change crossAccount x a l = _
  simp only [crossAccount,old_products_vanish (m:=m) l (by dsimp [l]; omega) (by dsimp [l]; omega),
             h0,zero_mul,sum_const_zero,zero_add,one]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · simp

theorem recovered_all {m : ℕ} (x y : Fin m → ℝ) (a : ℝ) (ha : a≠0)
    (observed : ∀ j : Fin m, crossAccount x a (2*(m:ℤ)-j.val)=crossAccount y a (2*(m:ℤ)-j.val)) : x=y := by
  funext j
  have h:=observed j
  rw [separated_read,separated_read] at h
  exact mul_left_cancel₀ (mul_ne_zero (by split_ifs <;> norm_num) ha) h

theorem common_scale_cancels (g a w x ref : ℝ) (hg : g≠0) (ha : a≠0) (hw : w≠0) (hr : ref≠0) :
    ((g^2*a*w*x)/(g^2*ref^2))*(ref^2/(a*w))=x := by field_simp

end
end VerificationKernel.Mechanics.Recovered.SeparatedSpectrum

end
