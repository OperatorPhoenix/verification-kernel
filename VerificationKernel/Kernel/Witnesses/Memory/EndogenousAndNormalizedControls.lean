import VerificationKernel.Kernel.Witnesses.Memory.QueryAndCertificateControls
import VerificationKernel.Kernel.Discovery.SourceMemory
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Memory — EndogenousAndNormalizedControls

Exact controls for endogenous paired-probe memory and normalized record admission.
-/

section

namespace VerificationKernel.Mechanics.Calibration.EndogenousMemoryControls
open VerificationKernel.Mechanics.Recovered QueryMemory QueryMemoryFeatures FiniteQueryCertificateControls
noncomputable section

def role (r : Record) : ℝ := r.1.val
def residual (r : Record) (_ : Unit) : ℝ := r.2.1 + r.2.2 + r.1.val
def probeA (j : Fin 2) : Record := (j,0,-1)
def probeB (j : Fin 2) : Record := (j,0,3)
def prepared (r : Record) : ℝ × ℝ × ℝ := (r.1.val,r.2)
def queryMap : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (ℝ × ℝ)
def biasMap : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
def valueMap : (ℝ × ℝ × ℝ) →ₗ[ℝ] (Unit → ℝ) :=
  LinearMap.pi (fun _ => (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)))
def scoreRead (q : ℝ) : ℝ →ₗ[ℝ] ℝ := q • LinearMap.id

theorem query_binding (r : Record) : queryMap (prepared r) = role r := rfl
theorem payload_binding (r : Record) : valueMap (prepared r) = v r := rfl

theorem weight_binding (q : ℝ) (r : Record) :
    SharedRecordProbes.weight prepared queryMap scoreRead biasMap common q r = k q r := by
  simp only [SharedRecordProbes.weight, SharedRecordProbes.address, prepared, queryMap,
    scoreRead, biasMap, k, ExponentialMemory.weight, slope, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul, id_eq]
  congr 1; ring

theorem probe_displacement (j : Fin 2) : prepared (probeB j) = prepared (probeA j) + (0,0,4) := by
  ext <;> norm_num [prepared, probeA, probeB, Prod.add_def]

theorem probe_roles (j : Fin 2) :
    role (probeB j) = role (probeA j) ∧
      k (sample j) (probeA j) = k (sample j) (probeB j) ∧
      v (probeA j) () ≠ v (probeB j) () := by
  have h := SharedRecordProbes.paired_roles prepared queryMap queryMap valueMap scoreRead
    biasMap common (probeA j) (probeB j) (0,0,4) () (probe_displacement j)
    (by simp [queryMap]) (by simp [SharedRecordProbes.address, queryMap, scoreRead, biasMap])
    (by norm_num [valueMap])
  exact ⟨by simpa only [query_binding] using h.1,
    by simpa only [weight_binding, query_binding, role, probeA, sample] using h.2.1,
    by simpa only [payload_binding] using h.2.2⟩

theorem four_appends_iff_future (xs ys : List Record) :
    EndogenousMemory.PairedAgreement k v role residual probeA probeB xs ys ↔
      ∀ w, (EndogenousMemory.source k v role residual).fullTrace xs w =
        (EndogenousMemory.source k v role residual).fullTrace ys w :=
  EndogenousMemory.pairs_iff_future k (ExponentialMemory.feature common slope id) c v
    source_binding role residual sample
    (ExponentialMemory.samples_faithful common slope id sample 0 1 sample_line separates)
    source_positive probeA probeB (fun _ => ()) (fun _ => rfl) (fun _ => rfl)
    (fun j => (probe_roles j).2.1) (fun j => (probe_roles j).2.2) xs ys

theorem linked_source_program (xs : List Record) (w : List Record) :
    (EndogenousMemory.source k v role residual).fullTrace xs w =
      (EndogenousMemory.compiled (ExponentialMemory.feature common slope id) c v role residual).fullTrace
        (build (fun i r => c r i) v xs) w :=
  EndogenousMemory.source_compiled_trace k _ c v source_binding role residual xs w

theorem linked_certificate :
    EndogenousMemory.PairedAgreement k v role residual probeA probeB [left,right] [merged] :=
  EndogenousMemory.pairs_of_coefficients k _ c v source_binding role residual probeA probeB
    [left,right] [merged] merged_coefficients

theorem linked_merge (w : List Record) :
    (EndogenousMemory.source k v role residual).fullTrace [left,right] w =
      (EndogenousMemory.source k v role residual).fullTrace [merged] w :=
  (four_appends_iff_future [left,right] [merged]).mp linked_certificate w

theorem empty_append (r : Record) :
    (EndogenousMemory.source k v role residual).out [] r () = residual r () + v r () := by
  have hk := ne_of_gt (source_positive (role r) r)
  simp [EndogenousMemory.source, EndogenousMemory.emit, response, build, add, zero, mul_div_cancel_left₀, hk]

theorem off_diagonal_refused : ¬ ∃ r : Record, role r = 0 ∧ r.1 = 1 := by
  rintro ⟨r, hq, hk⟩; simp [role, hk] at hq

def badK (_ : Unit) (r : Fin 4) : ℝ := if r.val = 1 then 3 else if r.val = 3 then 2 else 1
def badV (r : Fin 4) (_ : Unit) : ℝ :=
  if r.val = 0 then 0 else if r.val = 1 then 1/3 else if r.val = 2 then 1 else 3/4
def badSource : Transducer (List (Fin 4)) (Fin 4) (Unit → ℝ) Unit :=
  EndogenousMemory.source badK badV (fun _ => ()) (fun _ _ => 0)
def badOut (xs : List (Fin 4)) (r : Fin 4) : ℝ := badSource.out xs r ()

theorem bad_positive (q : Unit) (r : Fin 4) : 0 < badK q r := by simp only [badK]; split_ifs <;> norm_num

theorem unequal_mass_payload : badK () 2 ≠ badK () 3 ∧ badV 2 () ≠ badV 3 () := by norm_num [badK, badV]

theorem unequal_pair_passes :
    badOut [0] 2 = 1/2 ∧ badOut [1] 2 = 1/2 ∧ badOut [0] 3 = 1/2 ∧ badOut [1] 3 = 1/2 := by
  norm_num [badOut, badSource, EndogenousMemory.source, EndogenousMemory.emit,
    response, build, add, zero, badK, badV]

theorem unequal_pair_separates : badOut [0] 0 = 0 ∧ badOut [1] 0 = 1/4 := by
  norm_num [badOut, badSource, EndogenousMemory.source, EndogenousMemory.emit,
    response, build, add, zero, badK, badV]

theorem unequal_pair_future : badSource.fullTrace [0] [0] ≠ badSource.fullTrace [1] [0] := fun h => by
  have ho : badSource.out [0] 0 = badSource.out [1] 0 := by
    simpa [Transducer.fullTrace, Transducer.trace] using h
  have he : badOut [0] 0 = badOut [1] 0 := congrFun ho ()
  rw [unequal_pair_separates.1, unequal_pair_separates.2] at he; norm_num at he

end
end VerificationKernel.Mechanics.Calibration.EndogenousMemoryControls

end

section

namespace VerificationKernel.Mechanics.Calibration.NormalizedMemoryControls
open VerificationKernel.Mechanics.Recovered QueryMemory SharedRecordProbes NormalizedRecordAdmission
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

def coord (i : Fin 3) : Space →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def keys : Space →ₗ[ℝ] (ℝ × ℝ) := (coord 1).prod (coord 2)
def content : Space →ₗ[ℝ] (Unit → ℝ) := LinearMap.pi (fun _ => coord 1)
def addressing (q : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ := q • LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
def direction (q : ℝ) : Space := WithLp.toLp 2 ![0,1,-q]
def z : Space → Space := prepared 0 LinearMap.id
def k : ℝ → Space → ℝ := weight z keys addressing 0 (fun q => q^2)
def v (r : Space) : Unit → ℝ := content (z r)
def qr (r : Space) : ℝ := coord 0 (z r)
def rho (r : Space) (_ : Unit) : ℝ := r 0 - r 2
def source : Transducer (List Space) Space (Unit → ℝ) Unit := EndogenousMemory.source k v qr rho
def state (xs : List Space) : Field Space Unit := AccessibleMemory.pull qr (build k v xs)

theorem direction_roles (q : ℝ) :
    coord 0 (direction q) = 0 ∧ address keys addressing 0 q (direction q) = 0 ∧
      content (direction q) () ≠ 0 := by
  simp [coord, direction, address, keys, addressing, content]

theorem source_separates :
    NormalizedMemory.Separates (0 : Space) LinearMap.id (coord 0) keys content addressing 0 := fun a =>
  ⟨direction (qr a), (), by simpa [qr, z] using direction_roles (qr a)⟩

theorem paired_records (a : Space) :
    ∃ b : Space, ∃ i : Unit, qr b = qr a ∧ k (qr a) a = k (qr a) b ∧ v a i ≠ v b i :=
  NormalizedMemory.source_pairs 0 LinearMap.id (coord 0) keys content addressing 0
    (fun q => q^2) source_separates a

theorem keys_change (q : ℝ) : keys (direction q) ≠ 0 := fun h => by
  have h' := congrArg Prod.fst h; norm_num [keys, coord, direction] at h'

theorem all_futures_iff (xs ys : List Space) :
    (∀ w, source.fullTrace xs w = source.fullTrace ys w) ↔ state xs = state ys :=
  NormalizedMemory.future_iff_field 0 LinearMap.id (coord 0) keys content
    addressing 0 (fun q => q^2) rho source_separates xs ys

theorem appends_iff (xs ys : List Space) :
    (∀ r, source.out xs r = source.out ys r) ↔ (∀ w, source.fullTrace xs w = source.fullTrace ys w) :=
  NormalizedMemory.appends_iff_future 0 LinearMap.id (coord 0) keys content
    addressing 0 (fun q => q^2) rho source_separates xs ys

theorem independent_field_program (xs : List Space) (w : List Space) :
    source.fullTrace xs w =
      (EndogenousMemory.program (fun r s => k (qr r) s) v id rho).fullTrace (state xs) w :=
  AccessibleMemory.source_trace k v qr rho xs w

/-- All competitors of any fixed declared downstream read see the same vector. -/
theorem all_rival_reads {O : Type*} (score : Space → (Unit → ℝ) → O → ℝ)
    (xs ys : List Space) (h : state xs = state ys) (r : Space) (a b : O) :
    score r (source.out xs r) a - score r (source.out xs r) b =
      score r (source.out ys r) a - score r (source.out ys r) b := by
  have ho : source.out xs r = source.out ys r := by
    simpa [Transducer.fullTrace, Transducer.trace, source] using (all_futures_iff xs ys).mpr h [r]
  rw [ho]

def queryContent : Space →ₗ[ℝ] (Unit → ℝ) := LinearMap.pi (fun _ => coord 0)

theorem query_content_has_no_pair (a : Space) :
    ¬ ∃ b : Space, qr b = qr a ∧ queryContent (z a) () ≠ queryContent (z b) () :=
  fun ⟨_, hq, hv⟩ => hv hq.symm

theorem query_content_refused :
    ¬ NormalizedMemory.Separates (0 : Space) LinearMap.id (coord 0) keys queryContent addressing 0 := fun h =>
  let ⟨_, _, hq, _, hv⟩ := h 0; hv hq

def firstAxis : Space := WithLp.toLp 2 ![1,0,0]
def restricted (b : Bool) : Space := if b then firstAxis else 0

theorem restricted_in_envelope (b : Bool) :
    ‖NormalizedRecordAdmission.normalize (restricted b)‖ < 1 := normalize_lt _

theorem restricted_payload (b : Bool) : v (restricted b) () = 0 := by
  cases b <;>
    simp [v, z, prepared, NormalizedRecordAdmission.normalize, Homeomorph.unitBall_apply_coe,
      OpenPartialHomeomorph.univUnitBall_apply, content, coord, restricted, firstAxis]

theorem restricted_no_pair : ¬ ∃ a b : Bool, v (restricted a) () ≠ v (restricted b) () := by
  simp only [restricted_payload, ne_eq, not_true_eq_false, exists_false, not_false_eq_true]

theorem restricted_ambient_direction (b : Bool) :
    coord 0 (direction (qr (restricted b))) = 0 ∧
      address keys addressing 0 (qr (restricted b)) (direction (qr (restricted b))) = 0 ∧
      content (direction (qr (restricted b))) () ≠ 0 := direction_roles _

def hiddenK (q r : Bool) : ℝ := if q && r then 2 else 1
def hiddenSource : Transducer (List Bool) Bool (Unit → ℝ) Unit :=
  EndogenousMemory.source hiddenK (fun _ _ => 0) (fun _ => false) (fun _ _ => 0)

theorem inaccessible_fields_differ :
    build hiddenK (fun (_ : Bool) (_ : Unit) => (0 : ℝ)) [false] ≠
      build hiddenK (fun (_ : Bool) (_ : Unit) => (0 : ℝ)) [true] := fun h => by
  have hh := congrArg (fun f : Field Bool Unit => f.1 true) h
  norm_num [build, add, zero, hiddenK] at hh

theorem inaccessible_future_equal (w : List Bool) :
    hiddenSource.fullTrace [false] w = hiddenSource.fullTrace [true] w := by
  unfold hiddenSource
  rw [AccessibleMemory.source_trace, AccessibleMemory.source_trace,
    show AccessibleMemory.pull (fun _ : Bool => false) (build hiddenK (fun (_ : Bool) (_ : Unit) => (0 : ℝ)) [false]) =
      AccessibleMemory.pull (fun _ : Bool => false) (build hiddenK (fun (_ : Bool) (_ : Unit) => (0 : ℝ)) [true]) by
      simp [AccessibleMemory.pull, build, add, zero, hiddenK]]

end
end VerificationKernel.Mechanics.Calibration.NormalizedMemoryControls

end
