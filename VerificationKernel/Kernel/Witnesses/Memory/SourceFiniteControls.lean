import VerificationKernel.Kernel.Discovery.SourceMemory
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Memory — SourceFiniteControls

Exact controls for dynamic-key source-finite memory certificates and correlation margins.
-/

section

namespace VerificationKernel.Mechanics.Calibration.SourceFiniteMemoryControls
open VerificationKernel.Mechanics.Recovered QueryMemory NormalizedRecordAdmission SharedRecordProbes
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 2)

def coord (i : Fin 2) : Space →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def product : ℝ →ₗ[ℝ] (ℝ →ₗ[ℝ] ℝ) where
  toFun q := q • LinearMap.id
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [smul_smul]

def content : Space →ₗ[ℝ] (Unit → ℝ) := LinearMap.pi (fun _ => coord 1)
def z : Space → Space := prepared 0 LinearMap.id
def k : ℝ → Space → ℝ := weight z (coord 0) (fun q => product q) 0 (fun _ => 0)
def qr (r : Space) : ℝ := coord 0 (z r)
def v (r : Space) : Unit → ℝ := content (z r)
def rho (r : Space) (_ : Unit) : ℝ := r 0 - r 1
def source := EndogenousMemory.source k v qr rho
def keys := NormalizedFiniteMemory.key (0 : Space) LinearMap.id (coord 0) (coord 0) product
def amp := NormalizedFiniteMemory.amplitude (0 : Space) LinearMap.id (coord 0) (coord 0) product 0
def canonical := DynamicKeyMemory.state keys amp v
def vec (x y : ℝ) : Space := WithLp.toLp 2 ![x,y]
def vertical : Space := vec 0 1
def horizontal : Space := vec 1 0

theorem source_separates : NormalizedMemory.Separates (0 : Space) LinearMap.id
    (coord 0) (coord 0) content (fun q => product q) 0 := fun _ =>
  ⟨vertical, (), by simp [vertical, vec, coord],
   by simp [vertical, vec, coord, address, product],
   by simp [vertical, vec, coord, content]⟩

theorem binding (s r : Space) : k (qr s) r = DynamicKeyMemory.weight keys amp (fun _ => 0) s r :=
  NormalizedFiniteMemory.binding 0 LinearMap.id (coord 0) (coord 0) product 0 (fun _ => 0) s r

theorem positive : ∀ q r, 0 < k q r := weight_positive _ _ _ _ _

theorem paired (a : Space) : ∃ b i, qr b = qr a ∧ k (qr a) a = k (qr a) b ∧ v a i ≠ v b i :=
  NormalizedMemory.source_pairs 0 LinearMap.id (coord 0) (coord 0) content
    (fun q => product q) 0 (fun _ => 0) source_separates a

theorem finite_source_certificate (xs ys : List Space) :
    ∃ n, n = SourceFiniteCertificate.comparisonSize keys xs ys ∧
      n ≤ xs.length + ys.length ∧ ∃ a b : Fin n → Space,
      (∀ j, qr (b j) = qr (a j) ∧ k (qr (a j)) (a j) = k (qr (a j)) (b j) ∧
        ∃ i, v (a j) i ≠ v (b j) i) ∧
      (EndogenousMemory.PairedAgreement k v qr rho a b xs ys ↔ canonical xs = canonical ys) ∧
      ((∀ w, source.fullTrace xs w = source.fullTrace ys w) ↔ canonical xs = canonical ys) :=
  NormalizedFiniteMemory.complete_certificate 0 LinearMap.id (coord 0) (coord 0) content
    product 0 (fun _ => 0) rho source_separates xs ys

theorem norm_vec_lt (x y : ℝ) (h : x^2+y^2 < 1) : ‖vec x y‖ < 1 := by
  have hn : ‖vec x y‖ ^ 2 = x^2+y^2 := by
    simpa [Fin.sum_univ_two, vec] using EuclideanSpace.real_norm_sq_eq (vec x y)
  nlinarith [norm_nonneg (vec x y)]

def raw (x y : ℝ) (h : x^2+y^2 < 1) : Space :=
  Homeomorph.unitBall.symm ⟨vec x y, mem_ball_zero_iff.mpr (norm_vec_lt x y h)⟩

theorem z_raw (x y : ℝ) (h : x^2+y^2 < 1) : z (raw x y h) = vec x y := by
  simp only [z, prepared, LinearMap.id_apply, zero_add, raw, NormalizedRecordAdmission.normalize]
  exact congrArg Subtype.val ((Homeomorph.unitBall (E := Space)).apply_symm_apply _)

theorem key_raw (x y : ℝ) (h : x^2+y^2 < 1) : keys (raw x y h) = x • coord 0 := by
  ext u
  simp only [keys, NormalizedFiniteMemory.key, LinearMap.comp_apply, LinearMap.flip_apply]
  change product (coord 0 u) (coord 0 (z (raw x y h))) = x * coord 0 u
  simp [z_raw, vec, coord, product, mul_comm]

theorem amp_one (r : Space) : amp r = 1 := by
  simp [amp, NormalizedFiniteMemory.amplitude, product, coord]

theorem v_raw (x y : ℝ) (h : x^2+y^2 < 1) : v (raw x y h) = fun _ => y :=
  funext fun _ => by simp [v, z_raw, content, coord, vec]

theorem qr_raw (x y : ℝ) (h : x^2+y^2 < 1) : qr (raw x y h) = x := by
  simp [qr, z_raw, coord, vec]

theorem weight_read (q : ℝ) (r : Space) : k q r = Real.exp (q * qr r) := by
  simp [k, weight, address, product, qr]

def balanced : List Space := [raw (-1/2) (-1/4) (by norm_num), raw (-1/2) (1/4) (by norm_num)]
def neutral : List Space := [raw (-1/2) 0 (by norm_num), raw (-1/2) 0 (by norm_num)]
def positiveCorrelation : List Space := [raw (-1/2) (-1/4) (by norm_num), raw (1/2) (1/4) (by norm_num)]
def negativeCorrelation : List Space := [raw (-1/2) (1/4) (by norm_num), raw (1/2) (-1/4) (by norm_num)]
def newKey : Space := raw (1/2) (1/4) (by norm_num)

theorem balanced_state : canonical balanced =
    Finsupp.single ((-1/2 : ℝ) • coord 0) (2, fun _ : Unit => (0 : ℝ)) := by
  simp only [canonical, balanced, DynamicKeyMemory.state, DynamicKeyMemory.record,
    key_raw, amp_one, v_raw, zero_add, one_mul]
  rw [← Finsupp.single_add]; congr 1; ext _ <;> norm_num

theorem neutral_state : canonical neutral =
    Finsupp.single ((-1/2 : ℝ) • coord 0) (2, fun _ : Unit => (0 : ℝ)) := by
  simp only [canonical, neutral, DynamicKeyMemory.state, DynamicKeyMemory.record,
    key_raw, amp_one, v_raw, zero_add, one_mul]
  rw [← Finsupp.single_add]; congr 1; ext _ <;> norm_num

theorem balanced_future (w : List Space) : source.fullTrace balanced w = source.fullTrace neutral w :=
  SourceFiniteCertificate.future_of_state k qr v rho keys amp (fun _ => 0) binding
    balanced neutral (balanced_state.trans neutral_state.symm) w

theorem new_key_outside (r : Space) (h : r ∈ balanced ++ neutral) : keys newKey ≠ keys r := by
  simp only [balanced, neutral, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [newKey, key_raw] <;> intro he <;>
    have hv := congrArg (fun f : Space →ₗ[ℝ] ℝ => f horizontal) he <;>
    norm_num [horizontal, vec, coord] at hv

theorem new_key_future (w : List Space) :
    source.fullTrace (balanced ++ [newKey]) w = source.fullTrace (neutral ++ [newKey]) w := by
  apply SourceFiniteCertificate.future_of_state k qr v rho keys amp (fun _ => 0) binding
  rw [DynamicKeyMemory.state_snoc, DynamicKeyMemory.state_snoc]
  change canonical balanced + _ = canonical neutral + _
  rw [balanced_state, neutral_state]

theorem central_agreement (a : Space) (ha : qr a = 0) :
    source.out positiveCorrelation a = source.out negativeCorrelation a := funext fun _ => by
  simp [source, EndogenousMemory.source, EndogenousMemory.emit, response, add, build, zero,
    positiveCorrelation, negativeCorrelation, ha, k, weight, address, product, v_raw]; ring

theorem horizontal_norm : ‖horizontal‖ = 1 := by
  norm_num [horizontal, vec, EuclideanSpace.norm_eq, Fin.sum_univ_two]

def contrastKeys : Fin 2 → DynamicKeyMemory.Key Space := ![(-1/2 : ℝ) • coord 0, (1/2 : ℝ) • coord 0]

theorem horizontal_separates : Function.Injective (fun i => contrastKeys i horizontal) := fun i j h => by
  fin_cases i <;> fin_cases j <;> norm_num [contrastKeys, horizontal, vec, coord] at h <;> rfl

theorem contrast_queries_faithful : QueryMemoryFeatures.Faithful
    (fun j i : Fin 2 => Real.exp (contrastKeys i
      (NormalizedRecordAdmission.normalize (SourceAdmittedQueries.sample horizontal j)))) := by
  simpa using SourceAdmittedQueries.samples_faithful contrastKeys (fun _ => 0)
    horizontal horizontal_separates

def derivedProbe : Space := SourceAdmittedQueries.sample horizontal (1 : Fin 2)

theorem z_derived : z derivedProbe = vec (1/6) 0 := by
  simp only [z, prepared, LinearMap.id_apply, zero_add, derivedProbe]
  rw [SourceAdmittedQueries.normalize_sample]
  norm_num [SourceAdmittedQueries.stepSize, horizontal_norm]
  ext i; fin_cases i <;> norm_num [horizontal, vec]

theorem correlation_margin (a : Space) :
    source.out positiveCorrelation a () - source.out negativeCorrelation a () =
      (Real.exp (qr a * (1/2)) - Real.exp (qr a * (-1/2))) /
        (2 * (Real.exp (qr a * (-1/2)) + Real.exp (qr a * (1/2)) + Real.exp (qr a * qr a))) := by
  simp [source, EndogenousMemory.source, EndogenousMemory.emit, response, add, build, zero,
    positiveCorrelation, negativeCorrelation, weight_read, qr_raw, v_raw]
  simp only [div_mul_eq_div_div]; ring

theorem correlation_positive_iff (a : Space) :
    source.out negativeCorrelation a () < source.out positiveCorrelation a () ↔ 0 < qr a := by
  have hd : 0 < 2 * (Real.exp (qr a * (-1/2)) + Real.exp (qr a * (1/2)) + Real.exp (qr a * qr a)) := by positivity
  rw [← sub_pos (a := source.out positiveCorrelation a ()) (b := source.out negativeCorrelation a ()),
    correlation_margin, div_pos_iff_of_pos_right hd, sub_pos, Real.exp_lt_exp]
  constructor <;> intro h <;> nlinarith

theorem derived_margin :
    source.out positiveCorrelation derivedProbe () - source.out negativeCorrelation derivedProbe () =
      (Real.exp (1/12) - Real.exp (-1/12)) /
        (2 * (Real.exp (-1/12) + Real.exp (1/12) + Real.exp (1/36))) := by
  have h := correlation_margin derivedProbe
  norm_num [qr, z_derived, coord, vec] at h
  simpa only [neg_div] using h

theorem derived_distinguishes :
    source.out positiveCorrelation derivedProbe () > source.out negativeCorrelation derivedProbe () := by
  have hp : 0 < (Real.exp (1/12) - Real.exp (-1/12)) /
      (2 * (Real.exp (-1/12) + Real.exp (1/12) + Real.exp (1/36))) :=
    div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (by positivity)
  rw [← derived_margin] at hp; linarith

theorem constant_payload_refused :
    ¬ NormalizedMemory.Separates (0 : Space) LinearMap.id (coord 0) (coord 0)
      (0 : Space →ₗ[ℝ] (Unit → ℝ)) (fun q => product q) 0 := fun h =>
  let ⟨_, _, _, _, hv⟩ := h 0; hv rfl

def zeroPayload : Space → Unit → ℝ := fun _ _ => 0
def constantSource := EndogenousMemory.source k zeroPayload qr rho

def residualOnly : Transducer Unit Space (Unit → ℝ) Unit where
  step _ _ := ()
  out _ r := rho r
  obs _ := ()

theorem constant_trace (xs w : List Space) :
    constantSource.fullTrace xs w = residualOnly.fullTrace () w :=
  DecidingComposition.projection_fullTrace constantSource residualOnly (fun _ => ()) (fun _ _ => rfl)
    (fun ys r => funext fun u => by
      change (EndogenousMemory.source k zeroPayload qr rho).out ys r u = rho r u
      rw [EndogenousMemory.source_output]
      simp only [response, constant_moment k zeroPayload (fun _ => 0) (fun _ => rfl), mul_zero, zero_div, add_zero])
    (fun _ => rfl) xs w

theorem constant_future : ∀ w, constantSource.fullTrace [] w = constantSource.fullTrace [newKey] w := fun _ => by
  rw [constant_trace, constant_trace]

theorem constant_fields_differ : build k zeroPayload [] ≠ build k zeroPayload [newKey] := fun h => by
  have hz := congrFun (congrArg Prod.fst h) 0
  norm_num [build, add, zero, k, weight, address, product] at hz

end
end VerificationKernel.Mechanics.Calibration.SourceFiniteMemoryControls

end
