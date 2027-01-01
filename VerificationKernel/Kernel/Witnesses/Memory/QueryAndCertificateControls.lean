import VerificationKernel.Kernel.Discovery.QueriedMemory
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Memory — QueryAndCertificateControls

Exact controls for queried memory state interfaces and finite exponential query certificates.
-/

section

namespace VerificationKernel.Mechanics.Calibration.QueryMemoryStateControls
open VerificationKernel.Mechanics.Recovered QueryMemory QueryMemoryFeatures
noncomputable section

def phi (q : ℝ) (j : Fin 2) : ℝ := if j = 0 then q^2 else 1

def coeff (r : Fin 4) (j : Fin 2) : ℝ :=
  if j = 0 then (if r = 2 then 2 else if r = 3 then 0 else 1)
  else (if r = 2 then 2 else 1)

def payload (r : Fin 4) (_ : Unit) : ℝ :=
  if r = 0 then -1 else if r = 1 then 3 else if r = 2 then 1 else 0

def weight (q : ℝ) (r : Fin 4) : ℝ := coeff r 0 * q^2 + coeff r 1

theorem binding (q : ℝ) (r : Fin 4) : weight q r = ∑ j, phi q j * coeff r j := by
  simp [weight, phi, Fin.sum_univ_two]; ring

theorem positive (q : ℝ) (r : Fin 4) : 0 < weight q r := by
  fin_cases r <;> norm_num [weight, coeff, Fin.ext_iff] <;> nlinarith [sq_nonneg q]

theorem faithful : Faithful phi := fun a b h => by
  have h0 := congrFun h (0 : ℝ); have h1 := congrFun h (1 : ℝ)
  simp [phi, Fin.sum_univ_two] at h0 h1
  funext j
  fin_cases j
  · change a 0 = b 0; linarith
  · exact h0

theorem distinct_payload : payload 0 () ≠ payload 1 () := by norm_num [payload]

theorem exact_interface (xs ys : List (Fin 4)) (hx : xs ≠ []) (hy : ys ≠ []) :
    (∀ w, (source weight payload).fullTrace xs w = (source weight payload).fullTrace ys w) ↔
      build (fun j r => coeff r j) payload xs = build (fun j r => coeff r j) payload ys :=
  future_iff_coefficients weight phi coeff payload binding faithful positive
    0 1 () distinct_payload xs ys hx hy

theorem coeff_left (j : Fin 2) : coeff 0 j = 1 := by
  simp [coeff, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide]

theorem coeff_right (j : Fin 2) : coeff 1 j = 1 := by
  simp [coeff, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide]

theorem coeff_merged (j : Fin 2) : coeff 2 j = 2 := by simp [coeff]

theorem merged_coefficients :
    build (fun j r => coeff r j) payload [0,1] = build (fun j r => coeff r j) payload [2] := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  apply Prod.ext <;> funext j
  · norm_num [build, add, zero, coeff_left, coeff_right, coeff_merged]
  · funext _; norm_num [build, add, zero, coeff_left, coeff_right, coeff_merged, payload, h10, h20, h21]

theorem merged_field : build weight payload [0,1] = build weight payload [2] := by
  rw [← source_field weight phi coeff payload binding, ← source_field weight phi coeff payload binding,
    merged_coefficients]

theorem merged_future (w : List (ℝ ⊕ Fin 4)) :
    (source weight payload).fullTrace [0,1] w = (source weight payload).fullTrace [2] w := by
  rw [source_trace, source_trace, merged_field]

theorem independent_program (rs : List (Fin 4)) (w : List (ℝ ⊕ Fin 4)) :
    (source weight payload).fullTrace rs w =
      (compiled phi coeff payload).fullTrace (build (fun j r => coeff r j) payload rs) w :=
  source_compiled_trace weight phi coeff payload binding rs w

theorem after_probe (q : ℝ) :
    response (build weight payload ([0,1] ++ [3])) q = fun _ => 2*(q^2+1)/(2*(q^2+1)+1) := by
  rw [build_snoc, merged_field]; funext _
  norm_num [response, build, add, zero, weight, coeff, payload, Fin.ext_iff]
  congr 1 <;> ring

theorem probe_values :
    response (build weight payload ([0,1] ++ [3])) 0 () = (2 : ℝ)/3 ∧
    response (build weight payload ([0,1] ++ [3])) 1 () = (4 : ℝ)/5 := by
  rw [after_probe, after_probe]; norm_num

theorem merged_one (q : ℝ) : response (build weight payload [2]) q = fun _ => 1 := funext fun i => by
  have h : (build weight payload [2]).1 q ≠ 0 := ne_of_gt (mass_pos weight payload positive [2] (by simp) q)
  have hm : (build weight payload [2]).2 q i = (build weight payload [2]).1 q := by
    norm_num [build, add, zero, weight, coeff, payload, Fin.ext_iff]
  change (build weight payload [2]).2 q i / (build weight payload [2]).1 q = 1
  rw [hm, div_self h]

theorem double_one (q : ℝ) : response (build weight payload [2,2]) q = fun _ => 1 := funext fun i => by
  have h : (build weight payload [2,2]).1 q ≠ 0 := ne_of_gt (mass_pos weight payload positive [2,2] (by simp) q)
  have hm : (build weight payload [2,2]).2 q i = (build weight payload [2,2]).1 q := by
    norm_num [build, add, zero, weight, coeff, payload, Fin.ext_iff]
  change (build weight payload [2,2]).2 q i / (build weight payload [2,2]).1 q = 1
  rw [hm, div_self h]

theorem current_agrees (q : ℝ) : query (build weight payload [2]) q = query (build weight payload [2,2]) q :=
  (query_eq_iff _ _ q (mass_pos weight payload positive [2] (by simp) q)
    (mass_pos weight payload positive [2,2] (by simp) q)).mpr (by rw [merged_one, double_one])

theorem one_probe_separates : query (build weight payload [2,3]) 0 ≠ query (build weight payload [2,2,3]) 0 := fun h => by
  have hi := congrFun ((query_eq_iff _ _ 0 (mass_pos weight payload positive [2,3] (by simp) 0)
    (mass_pos weight payload positive [2,2,3] (by simp) 0)).mp h) ()
  norm_num [response, build, add, zero, weight, coeff, payload, Fin.ext_iff] at hi

theorem actual_word_separates :
    (source weight payload).fullTrace [2] [.inr 3,.inl 0] ≠
      (source weight payload).fullTrace [2,2] [.inr 3,.inl 0] := by
  simpa [source, Transducer.fullTrace, Transducer.trace] using one_probe_separates

theorem empty_refused (q : ℝ) : (source weight payload).out [] (.inl q) = none := by
  simp [source, query, build, zero]

def constantWeight (q : ℝ) (_ : Unit) : ℝ := q^2+1
def constantPayload (_ : Unit) (_ : Unit) : ℝ := 1

theorem constant_positive (q : ℝ) (r : Unit) : 0 < constantWeight q r := by
  unfold constantWeight; nlinarith [sq_nonneg q]

theorem constant_distinct_mass :
    (build constantWeight constantPayload [()]).1 0 ≠
      (build constantWeight constantPayload [(),(),()]).1 0 := by
  norm_num [build, add, zero, constantWeight]

theorem constant_same_future (w : List (ℝ ⊕ Unit)) :
    (source constantWeight constantPayload).fullTrace [()] w =
      (source constantWeight constantPayload).fullTrace [(),(),()] w := by
  rw [constant_trace constantWeight constantPayload constant_positive (fun _ => 1) (fun _ => rfl),
    constant_trace constantWeight constantPayload constant_positive (fun _ => 1) (fun _ => rfl)]
  rfl

end
end VerificationKernel.Mechanics.Calibration.QueryMemoryStateControls

end

section

namespace VerificationKernel.Mechanics.Calibration.FiniteQueryCertificateControls
open VerificationKernel.Mechanics.Recovered QueryMemory QueryMemoryFeatures QueryMemoryCertificate
noncomputable section

abbrev Record := Fin 2 × ℝ × ℝ
def slope (i : Fin 2) : ℝ →ₗ[ℝ] ℝ := (i.val : ℝ) • LinearMap.id
def common (q : ℝ) : ℝ := q^2
def k : ℝ → Record → ℝ := ExponentialMemory.weight common slope id Prod.fst (fun r : Record => r.2.1)
def v (r : Record) (_ : Unit) : ℝ := r.2.2
def c : Record → Fin 2 → ℝ := ExponentialMemory.coefficient Prod.fst (fun r : Record => r.2.1)
def sample (j : Fin 2) : ℝ := j.val
def badSample (_ : Fin 2) : ℝ := 0
def left : Record := (0,0,-1)
def right : Record := (0,0,3)
def highMinus : Record := (1,0,-1)
def highPlus : Record := (1,0,3)
def merged : Record := (0,Real.log 2,1)

theorem source_binding (q : ℝ) (r : Record) :
    k q r = ∑ i, ExponentialMemory.feature common slope id q i * c r i :=
  ExponentialMemory.binding common slope id Prod.fst (fun r : Record => r.2.1) q r

theorem source_positive (q : ℝ) (r : Record) : 0 < k q r := ExponentialMemory.positive _ _ _ _ _ q r

theorem sample_line (j : Fin 2) : id (sample j) = (0 : ℝ) + (j.val : ℝ) • (1 : ℝ) := by
  simp [sample, smul_eq_mul]

theorem separates : Function.Injective (fun i => slope i (1 : ℝ)) := fun i j h =>
  Fin.ext (by exact_mod_cast (by simpa [slope] using h : (i.val : ℝ) = j.val))

theorem distinct_payload : v left () ≠ v right () := by norm_num [v, left, right]

theorem six_probes_iff_future (xs ys : List Record) (hx : xs ≠ []) (hy : ys ≠ []) :
    ProbeAgreement k v sample left right xs ys ↔
      ∀ w, (source k v).fullTrace xs w = (source k v).fullTrace ys w :=
  ExponentialMemory.finite_source_future common slope id Prod.fst (fun r : Record => r.2.1) v
    sample 0 1 sample_line separates left right () distinct_payload xs ys hx hy

theorem coefficient_left (i : Fin 2) : c left i = if i = 0 then 1 else 0 := by
  simp [c, ExponentialMemory.coefficient, left]

theorem coefficient_right (i : Fin 2) : c right i = if i = 0 then 1 else 0 := by
  simp [c, ExponentialMemory.coefficient, right]

theorem coefficient_merged (i : Fin 2) : c merged i = if i = 0 then 2 else 0 := by
  simp [c, ExponentialMemory.coefficient, merged, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem merged_coefficients :
    build (fun i r => c r i) v [left,right] = build (fun i r => c r i) v [merged] := by
  have vl : v left = fun _ => (-1 : ℝ) := rfl
  have vr : v right = fun _ => (3 : ℝ) := rfl
  have vm : v merged = fun _ => (1 : ℝ) := rfl
  apply Prod.ext <;> funext i
  · by_cases hi : i = 0 <;> norm_num [build, add, zero, coefficient_left, coefficient_right, coefficient_merged, hi]
  · funext _; by_cases hi : i = 0 <;>
      norm_num [build, add, zero, coefficient_left, coefficient_right, coefficient_merged, vl, vr, vm, hi]

theorem finite_certificate : ProbeAgreement k v sample left right [left,right] [merged] :=
  probes_of_coefficients k (ExponentialMemory.feature common slope id) c v source_binding
    sample left right [left,right] [merged] merged_coefficients

theorem merged_future (w : List (ℝ ⊕ Record)) :
    (source k v).fullTrace [left,right] w = (source k v).fullTrace [merged] w :=
  (six_probes_iff_future [left,right] [merged] (by simp) (by simp)).mp finite_certificate w

theorem independent_program (rs : List Record) (w : List (ℝ ⊕ Record)) :
    (source k v).fullTrace rs w =
      (compiled (ExponentialMemory.feature common slope id) c v).fullTrace
        (build (fun i r => c r i) v rs) w :=
  source_compiled_trace k _ c v source_binding rs w

theorem new_key_response (q : ℝ) :
    response (build k v [left,right,highPlus]) q () = (2 + 3*Real.exp q)/(2 + Real.exp q) := by
  simp [response, build, add, zero, k, ExponentialMemory.weight, common, slope, v, left, right, highPlus, Real.exp_add]
  field_simp; ring

theorem zero_probes_agree :
    ProbeAgreement k v badSample left right [left,highPlus] [right,highMinus] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro _
    norm_num [badSample, query, response, build, add, zero, k, ExponentialMemory.weight,
      common, slope, v, left, right, highPlus, highMinus]
    funext _; norm_num [response]

theorem contrasting_response (q : ℝ) :
    response (build k v [left,highPlus]) q () - response (build k v [right,highMinus]) q () =
      4*(Real.exp q-1)/(1+Real.exp q) := by
  simp [response, build, add, zero, k, ExponentialMemory.weight, common, slope, v, left, right, highPlus, highMinus, Real.exp_add]
  field_simp; ring

theorem one_margin :
    0 < response (build k v [left,highPlus]) 1 () - response (build k v [right,highMinus]) 1 () := by
  rw [contrasting_response]
  have he : (1 : ℝ) < Real.exp 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 from zero_lt_one)
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr he)) (by linarith)

theorem one_query_separates :
    query (build k v [left,highPlus]) 1 ≠ query (build k v [right,highMinus]) 1 := fun h => by
  have hc := congrFun ((query_eq_iff _ _ 1 (mass_pos k v source_positive [left,highPlus] (by simp) 1)
    (mass_pos k v source_positive [right,highMinus] (by simp) 1)).mp h) ()
  have hp := one_margin; rw [hc, sub_self] at hp; exact lt_irrefl 0 hp

theorem bad_samples_not_faithful :
    ¬ Faithful (fun j i => ExponentialMemory.feature common slope id (badSample j) i) := fun hf => by
  have hfuture := (probes_iff_future k (ExponentialMemory.feature common slope id) c v source_binding
    badSample hf source_positive left right () distinct_payload [left,highPlus] [right,highMinus]
    (by simp) (by simp)).mp zero_probes_agree
  exact one_query_separates (by simpa [source, Transducer.fullTrace, Transducer.trace] using hfuture [.inl 1])

theorem empty_refused (q : ℝ) : query (build k v []) q = none := by simp [query, build, zero]

end
end VerificationKernel.Mechanics.Calibration.FiniteQueryCertificateControls

end
