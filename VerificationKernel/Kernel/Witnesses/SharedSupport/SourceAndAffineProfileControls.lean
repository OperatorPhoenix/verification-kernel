import VerificationKernel.Kernel.Decisions.AffineProfiles
import VerificationKernel.Kernel.Decisions.CoupledSupport
import VerificationKernel.Kernel.Decisions.NativeMargins

/-!
# Shared Support — SourceAndAffineProfileControls

Exact controls for source incidence profiles, safe noninjective updates,
and affine profile convex hulls versus nonlinear consumers.
-/

section

/-! A non-singleton separator and safe noninjective update, followed by a
three-original obstruction to treating current incidence as future state. -/
namespace VerificationKernel.Mechanics.Calibration.SourceProfileControls
open VerificationKernel.Mechanics.Recovered SourceProfile ProfileTransport ConditionedSupport
noncomputable section
variable {Z C : Type*}

def admitted (Z : Type*) : Set ((Bool × Z) × Bool) := {x | x.2 = x.1.1}

theorem source_row (a : Bool × Z) : row (admitted Z) Prod.fst Prod.snd a = {a.1} := by
  ext b
  exact ⟨fun ⟨_, hx, hl, hr⟩ => hr.symm.trans (hx.trans (congrArg Prod.fst hl)),
         fun hb => ⟨(a, b), hb, rfl, rfl⟩⟩

theorem bit_separates : Separates (admitted Z) Prod.fst Prod.snd Prod.fst :=
  (separates_iff_rows _ _ _ _).mpr fun _ _ _ _ he => by rw [source_row, source_row, he]

theorem two_labels_necessary [Fintype C] (z : Z) (label : (Bool × Z) → C)
    (sep : Separates (admitted Z) Prod.fst Prod.snd label) : 2 ≤ Fintype.card C := by
  have h := label_card_lower_bound (admitted Z) Prod.fst Prod.snd label sep
    (fun p : Bool => ((p, z), p)) (fun _ => rfl) fun p q he => by
      change row (admitted Z) Prod.fst Prod.snd (p, z) = row (admitted Z) Prod.fst Prod.snd (q, z) at he
      rw [source_row, source_row] at he
      exact Set.mem_singleton_iff.mp (he ▸ Set.mem_singleton p)
  simpa using h

def dropNuisance (x : (Bool × Z) × Bool) : Bool × Bool := (x.1.1, x.2)

theorem noninjective_on_admitted :
    ∃ x ∈ admitted Bool, ∃ y ∈ admitted Bool, x ≠ y ∧ dropNuisance x = dropNuisance y :=
  ⟨((false, false), false), rfl, ((false, true), false), rfl, by decide, rfl⟩

theorem safe_aliases (x y : (Bool × Z) × Bool) (same : x.1.1 = y.1.1) :
    id '' row (admitted Z) Prod.fst Prod.snd x.1 = id '' row (admitted Z) Prod.fst Prod.snd y.1 := by
  rw [source_row, source_row, same]

theorem safe_profile_update (x : (Bool × Z) × Bool) (hx : x ∈ admitted Z) :
    row (dropNuisance '' admitted Z) Prod.fst Prod.snd (dropNuisance x).1 =
      row (admitted Z) Prod.fst Prod.snd x.1 := by
  have h := (image_rows_descend_iff (admitted Z) Prod.fst Prod.snd dropNuisance
    Prod.fst Prod.snd Prod.fst id (fun _ _ => rfl) (fun _ _ => rfl)).mpr
      (fun a _ b _ he => safe_aliases a b he)
  simpa only [Set.image_id, dropNuisance] using h x hx

/-- The nuisance remains in the consumer's full left view. -/
theorem cell_composes [Fintype Z] (p : Bool) (z : Z)
    (F : (Bool × Z) → ℝ) (G : Bool → ℝ) :
    let cell := {x | x ∈ admitted Z ∧ x.1.1 = p}
    let base : cell := ⟨((p, z), p), rfl, rfl⟩
    regionMaximum cell base (fun x => F x.1 + G x.2) =
      regionMaximum cell base (fun x => F x.1) + regionMaximum cell base (fun x => G x.2) :=
  SourceJoin.maximum_add {x | x ∈ admitted Z ∧ x.1.1 = p}
    ⟨((p, z), p), rfl, rfl⟩ Prod.fst Prod.snd (bit_separates p) F G

def oldRight (i : Fin 3) : Bool := decide (i = 2)
def changedLeft (i : Fin 3) : Bool := decide (i = 1)
def update (i : Fin 3) : Bool × Bool := (changedLeft i, oldRight i)

theorem old_row (i : Fin 3) : row Set.univ id oldRight i = {oldRight i} := by
  ext b
  exact ⟨fun ⟨_, _, hl, hr⟩ => hr.symm.trans (congrArg oldRight hl),
         fun hb => ⟨i, Set.mem_univ _, rfl, hb.symm⟩⟩

theorem equal_current_profiles : row Set.univ id oldRight 0 = row Set.univ id oldRight 1 := by
  rw [old_row, old_row]; rfl

theorem false_row : row (update '' Set.univ) Prod.fst Prod.snd false = Set.univ := by
  rw [image_row Set.univ id oldRight update Prod.fst Prod.snd changedLeft id (fun _ _ => rfl) (fun _ _ => rfl)]
  ext b; simp only [Set.mem_setOf_eq, Set.image_id, old_row, Set.mem_singleton_iff, Set.mem_univ]
  cases b <;> decide

theorem true_row : row (update '' Set.univ) Prod.fst Prod.snd true = {false} := by
  rw [image_row Set.univ id oldRight update Prod.fst Prod.snd changedLeft id (fun _ _ => rfl) (fun _ _ => rfl)]
  ext b; simp only [Set.mem_setOf_eq, Set.image_id, old_row, Set.mem_singleton_iff]
  cases b <;> decide

theorem different_successor_profiles :
    row (update '' Set.univ) Prod.fst Prod.snd (update 0).1 ≠
      row (update '' Set.univ) Prod.fst Prod.snd (update 1).1 := by
  change row (update '' Set.univ) Prod.fst Prod.snd false ≠ row (update '' Set.univ) Prod.fst Prod.snd true
  rw [false_row, true_row]
  intro he
  exact Bool.noConfusion (Set.mem_singleton_iff.mp (he ▸ Set.mem_univ true))

theorem incompatible_aliases : ¬(∀ x ∈ (Set.univ : Set (Fin 3)), ∀ y ∈ Set.univ,
    changedLeft x = changedLeft y → id '' row Set.univ id oldRight x =
      id '' row Set.univ id oldRight y) := fun h => by
  have he := h 0 (Set.mem_univ _) 2 (Set.mem_univ _) rfl
  rw [Set.image_id, Set.image_id, old_row, old_row] at he
  exact Bool.noConfusion (Set.mem_singleton_iff.mp (he ▸ Set.mem_singleton (oldRight 0)))

theorem pointwise_update_refused : ¬(∀ x ∈ (Set.univ : Set (Fin 3)),
    row (update '' Set.univ) Prod.fst Prod.snd (changedLeft x) =
      id '' row Set.univ id oldRight x) := fun h =>
  incompatible_aliases ((image_rows_descend_iff Set.univ id oldRight update
    Prod.fst Prod.snd changedLeft id (fun _ _ => rfl) (fun _ _ => rfl)).mp h)

end
end VerificationKernel.Mechanics.Calibration.SourceProfileControls

end

section

/-! A declared source family, uniform in all real consumer coefficients.
Distinct original incidence has the same affine support; a nonlinear consumer
separates it. No learned-source acquisition or numerical runtime is asserted. -/
namespace VerificationKernel.Mechanics.Calibration.AffineProfileControls
open Finset VerificationKernel.Mechanics.Recovered SourceProfile AffineProfile
open ConditionedSupport Deciding DecidingComposition.SourceCeiling
noncomputable section

def admitted : Set (Bool × Fin 3) := {x | x.1 = true ∨ x.2 ≠ 1}
def feature (x : Bool × Fin 3) : ℝ := x.2.val
def scalarRead (w : ℝ) : ℝ →ₗ[ℝ] ℝ := w • LinearMap.id

theorem admitted_zero (a : Bool) : (a, (0 : Fin 3)) ∈ admitted :=
  Or.inr (by change (0 : Fin 3) ≠ 1; decide)
theorem admitted_two (a : Bool) : (a, (2 : Fin 3)) ∈ admitted :=
  Or.inr (by change (2 : Fin 3) ≠ 1; decide)

theorem feature_bounds (x : Bool × Fin 3) : feature x ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨Nat.cast_nonneg _, by change (x.2.val : ℝ) ≤ 2; exact_mod_cast (by omega : x.2.val ≤ 2)⟩

theorem profile_interval (a : Bool) :
    profile admitted Prod.fst feature a = Set.Icc (0 : ℝ) 2 := by
  refine Set.Subset.antisymm (convexHull_min (fun _ ⟨x, _, _, hx⟩ => hx ▸ feature_bounds x) (convex_Icc _ _)) fun t ht => ?_
  have h0 : (0 : ℝ) ∈ profile admitted Prod.fst feature a :=
    subset_convexHull ℝ _ ⟨(a, 0), admitted_zero a, rfl, by norm_num [feature]⟩
  have h2 : (2 : ℝ) ∈ profile admitted Prod.fst feature a :=
    subset_convexHull ℝ _ ⟨(a, 2), admitted_two a, rfl, by norm_num [feature]⟩
  simpa [profile] using (convex_convexHull ℝ (row admitted Prod.fst feature a)) h0 h2
    (show 0 ≤ 1 - t / 2 by linarith [ht.2]) (show 0 ≤ t / 2 by linarith [ht.1]) (by ring)

theorem rows_different : row admitted Prod.fst feature false ≠ row admitted Prod.fst feature true := by
  intro he
  have ht : (1 : ℝ) ∈ row admitted Prod.fst feature true :=
    ⟨(true, 1), Or.inl rfl, rfl, by norm_num [feature]⟩
  rw [← he] at ht
  obtain ⟨⟨a, t⟩, hadmit, hl, hp⟩ := ht
  change a = false at hl
  have htone : t = 1 := Fin.ext (by exact_mod_cast (by simpa [feature] using hp : (t.val : ℝ) = 1))
  simp [admitted, hl, htone] at hadmit

theorem universal_separator_refused :
    ¬Separates admitted Prod.fst feature (fun _ => ()) := fun h =>
  rows_different ((separates_iff_rows admitted Prod.fst feature (fun _ => ())).mp h
    (false, 0) (admitted_zero false) (true, 0) (admitted_zero true) rfl)

theorem conditional_support (x : Bool × Fin 3) (hx : x ∈ admitted) (w : ℝ) :
    support admitted Prod.fst feature x hx (scalarRead w) = max 0 (2 * w) := by
  refine le_antisymm ((regionMaximum_le_iff {z | z ∈ admitted ∧ z.1 = x.1}
      ⟨x, hx, rfl⟩ (fun z => scalarRead w (feature z)) _).mpr fun z _ => ?_) (max_le ?_ ?_)
  · change w * feature z ≤ max 0 (2 * w)
    by_cases hw : 0 ≤ w
    · linarith [mul_le_mul_of_nonneg_left (feature_bounds z).2 hw, le_max_right (0 : ℝ) (2 * w)]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw) (feature_bounds z).1).trans (le_max_left _ _)
  · simpa [scalarRead] using read_le_support admitted Prod.fst feature x hx (scalarRead w) 0
      (subset_convexHull ℝ _ ⟨(x.1, 0), admitted_zero x.1, rfl, by norm_num [feature]⟩)
  · simpa [scalarRead, mul_comm] using read_le_support admitted Prod.fst feature x hx (scalarRead w) 2
      (subset_convexHull ℝ _ ⟨(x.1, 2), admitted_two x.1, rfl, by norm_num [feature]⟩)

def template (_ : Unit) : admitted := ⟨(false, 0), admitted_zero false⟩

theorem complete_maximum (B w : Bool → ℝ) :
    regionMaximum admitted (template ()) (fun x => B x.1 + w x.1 * feature x) =
      max (B false + max 0 (2 * w false)) (B true + max 0 (2 * w true)) := by
  let msg := BilateralSupport.message admitted Prod.fst feature (fun _ => ()) template B
    (fun a => scalarRead (w a))
  have hm (x : Bool × Fin 3) : msg x = B x.1 + max 0 (2 * w x.1) := by
    dsimp [msg, BilateralSupport.message]; rw [conditional_support]
  have he := BilateralSupport.maximum_eq admitted (template ()) Prod.fst feature
    (fun _ => ()) template B (fun a => scalarRead (w a))
    (fun _ _ => by rw [profile_interval, profile_interval])
  rw [show regionMaximum admitted (template ()) (fun x => B x.1 + w x.1 * feature x) =
      regionMaximum admitted (template ()) msg by simpa [msg, scalarRead] using he]
  refine le_antisymm ((regionMaximum_le_iff admitted (template ()) msg _).mpr fun x _ => by
      rw [hm]; cases x.1; exact le_max_left _ _; exact le_max_right _ _)
    (max_le
      (by have h := le_regionMaximum admitted (template ()) msg (false, 0) (admitted_zero false); rwa [hm] at h)
      (by have h := le_regionMaximum admitted (template ()) msg (true, 0) (admitted_zero true); rwa [hm] at h))

def collapsed (x : Bool × Fin 3) : Unit × ℝ := ((), feature x)

theorem collapsed_affine_profile_exact (x : Bool × Fin 3) (hx : x ∈ admitted) :
    profile (collapsed '' admitted) Prod.fst Prod.snd () = profile admitted Prod.fst feature x.1 := by
  simpa using (AffineProfileTransport.image_profiles_descend_iff admitted Prod.fst feature
    collapsed Prod.fst Prod.snd (fun _ => ()) (AffineMap.id ℝ ℝ)
    (fun _ _ => rfl) (fun _ _ => rfl)).mpr
    (fun _ _ _ _ _ => by rw [profile_interval, profile_interval]) x hx

theorem collapsed_row_rule_refused :
    ¬(∀ x ∈ admitted, row (collapsed '' admitted) Prod.fst Prod.snd () =
      row admitted Prod.fst feature x.1) := fun h =>
  rows_different ((h (false, 0) (admitted_zero false)).symm.trans (h (true, 0) (admitted_zero true)))

theorem nonlinear_false (x : Bool × Fin 3) (hx : x ∈ admitted) (hl : x.1 = false) :
    -(feature x - 1) ^ 2 = -1 := by
  obtain ⟨a, t⟩ := x; change a = false at hl; subst a
  fin_cases t
  · norm_num [feature]
  · simp [admitted] at hx
  · norm_num [feature]

theorem nonlinear_max_false :
    regionMaximum {x | x ∈ admitted ∧ x.1 = false} ⟨(false, 0), admitted_zero false, rfl⟩
      (fun x => -(feature x - 1) ^ 2) = -1 := by
  refine le_antisymm ((regionMaximum_le_iff _ _ _ _).mpr fun x hx => le_of_eq (nonlinear_false x hx.1 hx.2)) ?_
  have h := le_regionMaximum {x | x ∈ admitted ∧ x.1 = false}
    ⟨(false, 0), admitted_zero false, rfl⟩ (fun x => -(feature x - 1) ^ 2) (false, 0) ⟨admitted_zero false, rfl⟩
  norm_num [feature] at h ⊢; exact h

theorem nonlinear_max_true :
    regionMaximum {x | x ∈ admitted ∧ x.1 = true} ⟨(true, 0), admitted_zero true, rfl⟩
      (fun x => -(feature x - 1) ^ 2) = 0 := by
  refine le_antisymm ((regionMaximum_le_iff _ _ _ _).mpr fun _ _ => neg_nonpos.mpr (sq_nonneg _)) ?_
  have h := le_regionMaximum {x | x ∈ admitted ∧ x.1 = true}
    ⟨(true, 0), admitted_zero true, rfl⟩ (fun x => -(feature x - 1) ^ 2) (true, 1) ⟨Or.inl rfl, rfl⟩
  norm_num [feature] at h ⊢; exact h

theorem nonlinear_reuse_refused :
    regionMaximum {x | x ∈ admitted ∧ x.1 = false} ⟨(false, 0), admitted_zero false, rfl⟩
      (fun x => -(feature x - 1) ^ 2) ≠
    regionMaximum {x | x ∈ admitted ∧ x.1 = true} ⟨(true, 0), admitted_zero true, rfl⟩
      (fun x => -(feature x - 1) ^ 2) := by
  rw [nonlinear_max_false, nonlinear_max_true]; norm_num

def offset (a : Bool) : ℝ := if a then -1 else -3
def coefficient (a : Bool) : ℝ := if a then -1 else 1
def nativeScore (x : Bool × Fin 3) (e : ℝ) (r : Bool) : ℝ :=
  if r then 0 else offset x.1 + coefficient x.1 * feature x + e

theorem complete_bound :
    regionMaximum admitted (template ())
      (fun x => offset x.1 + coefficient x.1 * feature x) = -1 := by
  rw [complete_maximum]; norm_num [offset, coefficient]

theorem independent_budget :
    regionMaximum admitted (template ()) (fun x => offset x.1) +
      regionMaximum admitted (template ()) (fun x => coefficient x.1 * feature x) = 1 := by
  have hb := complete_maximum offset (fun _ => 0)
  have hw := complete_maximum (fun _ => 0) coefficient
  norm_num [offset] at hb; norm_num [coefficient] at hw
  simp only [offset, coefficient, ite_mul, neg_one_mul, one_mul]
  rw [hb, hw]; norm_num

theorem uniform_native_certificate (x : Bool × Fin 3) (hx : x ∈ admitted)
    (e : ℝ) (he : e ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    ∀ r, r ≠ true → nativeScore x e r < nativeScore x e true := by
  apply ConsumerSupport.native_all_rivals ()
    (fun (_ : Bool) (_ : Unit) (_ : Unit) y => offset y.1 + coefficient y.1 * feature y)
    (fun _ _ => -1) admitted x hx true (nativeScore x e)
    (univ : Finset Unit) (fun _ _ => 1) (fun _ => e)
    (fun _ => -(1 / 4 : ℝ)) (fun _ => (1 / 4 : ℝ))
  · intro r hr; cases r
    · simp [nativeScore, ConsumerSupport.envelope, finiteMaximum_const]
    · exact (hr rfl).elim
  · intro y hy _ _ _
    have h := le_regionMaximum admitted (template ()) (fun z => offset z.1 + coefficient z.1 * feature z) y hy
    rw [complete_bound] at h; simpa only [Fintype.sum_unique] using h
  · intro _ _ _ _ hneg; norm_num at hneg
  · intro _ _ _ _ _; exact he.2
  · intro _ _; norm_num [finiteMaximum_const, boxSupport]

end
end VerificationKernel.Mechanics.Calibration.AffineProfileControls

end
