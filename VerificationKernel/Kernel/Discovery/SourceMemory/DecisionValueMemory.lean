import VerificationKernel.Kernel.Discovery.QueriedMemory

/-!
# Joint decision and scalar-value memory

Combines a first-max decision consumer and a linear scalar readout `l` on a shared queried memory:
characterizes the joint future state (`future_iff_state`), proves full-field recovery when
`commonGain l ≠ 0` (`future_iff_full_field`) versus contrast-mass recovery when `commonGain l = 0`
(`future_iff_contrast_mass`, `gap_program_trace`), and handles constant scalar reads
(`constant_program_trace`, `constant_future_iff`).
-/

section

namespace VerificationKernel.Mechanics.Recovered.DecisionValueMemory
open QueryMemory
noncomputable section
variable {Q R I : Type*}

def commonGain (l : (I → ℝ) →ₗ[ℝ] ℝ) : ℝ := l (fun _ => 1)

theorem read_decomposition (l : (I → ℝ) →ₗ[ℝ] ℝ) (o : I) (y : I → ℝ) :
    l y = l (fun i => y i-y o) + commonGain l * y o := by
  have he : (fun i => y i - y o) = y - y o • (fun _ => (1 : ℝ)) := funext fun i => by simp
  have h : l (fun i => y i - y o) = l y - y o * commonGain l := by rw [he, map_sub, map_smul]; rfl
  linarith

theorem read_centered (l : (I → ℝ) →ₗ[ℝ] ℝ) (o : I)
    (hc : commonGain l = 0) (y : I → ℝ) : l y = l (fun i => y i-y o) := by
  simpa [hc] using read_decomposition l o y

theorem recover_vector (l : (I → ℝ) →ₗ[ℝ] ℝ) (o : I)
    (hc : commonGain l ≠ 0) (x y : I → ℝ)
    (hd : (fun i => x i-x o) = (fun i => y i-y o)) (hv : l x = l y) : x = y := by
  have he : x o = y o := by
    have hx := read_decomposition l o x
    have hy := read_decomposition l o y
    rw [hd] at hx
    exact mul_left_cancel₀ hc (by linarith)
  exact funext fun i => by have := congrFun hd i; linarith

theorem read_div (l : (I → ℝ) →ₗ[ℝ] ℝ) (y : I → ℝ) (z : ℝ) :
    l (fun i => y i/z) = l y/z := by
  have h : (fun i => y i / z) = z⁻¹ • y := funext fun i => by simp [div_eq_mul_inv, mul_comm]
  rw [h, map_smul]; simp [div_eq_mul_inv, mul_comm]

def scalar (l : (I → ℝ) →ₗ[ℝ] ℝ) (v : R → I → ℝ) : R → Unit → ℝ :=
  fun r _ => l (v r)

def project (l : (I → ℝ) →ₗ[ℝ] ℝ) (f : Field Q I) : Field Q Unit :=
  (f.1, fun q _ => l (f.2 q))

theorem project_build (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (xs : List R) :
    build k (scalar l v) xs = project l (build k v xs) := by
  induction xs with
  | nil => exact Prod.ext rfl (funext fun _ => funext fun _ => (map_zero l).symm)
  | cons r xs ih =>
      rw [build, ih]
      refine Prod.ext rfl (funext fun q => funext fun _ => ?_)
      change l ((build k v xs).2 q) + k q r * l (v r) = l ((build k v xs).2 q + k q r • v r)
      rw [map_add, map_smul]; rfl

def profile (o : I) (l : (I → ℝ) →ₗ[ℝ] ℝ) (f : Field Q I) :
    (Q → I → ℝ) × Field Q Unit :=
  (fun q i => f.2 q i - f.2 q o, project l f)

def contrastMass (o : I) (f : Field Q I) : (Q → I → ℝ) × (Q → ℝ) :=
  (fun q i => f.2 q i - f.2 q o, f.1)

theorem profile_injective (o : I) (l : (I → ℝ) →ₗ[ℝ] ℝ)
    (hc : commonGain l ≠ 0) : Function.Injective (profile (Q := Q) o l) := fun _ _ h =>
  Prod.ext (by simpa only [profile, project] using congrArg Prod.fst (congrArg Prod.snd h)) <|
    funext fun q => recover_vector l o hc _ _ (congrFun (congrArg Prod.fst h) q)
      (congrFun (congrFun (congrArg Prod.snd (congrArg Prod.snd h)) q) ())

theorem profile_zero_iff (o : I) (l : (I → ℝ) →ₗ[ℝ] ℝ)
    (hc : commonGain l = 0) (f g : Field Q I) :
    profile o l f = profile o l g ↔ contrastMass o f = contrastMass o g := by
  refine ⟨fun h => Prod.ext (by simpa only [profile, contrastMass] using congrArg Prod.fst h)
      (congrArg (fun s => s.2.1) h), fun h => ?_⟩
  refine Prod.ext (by simpa only [profile, contrastMass] using congrArg Prod.fst h)
    (Prod.ext (by simpa only [contrastMass, profile, project] using congrArg Prod.snd h)
      (funext fun q => funext fun _ => ?_))
  change l (f.2 q) = l (g.2 q)
  rw [read_centered l o hc (f.2 q), read_centered l o hc (g.2 q)]
  exact congrArg l (congrFun (congrArg Prod.fst h) q)

def state (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (xs : List R) :
    (R → I → ℝ) × Field R Unit := profile o l (AccessibleMemory.pull qr (build k v xs))

theorem state_scalar (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (xs : List R) :
    (state o k v l qr xs).2 = AccessibleMemory.pull qr (build k (scalar l v) xs) := by
  rw [project_build]; rfl

variable [LinearOrder I] [Fintype I]

def source (k : Q → R → ℝ) (v : R → I → ℝ) (l : (I → ℝ) →ₗ[ℝ] ℝ)
    (qr : R → Q) (rho : R → ℝ) : Transducer (List R) R (Option I × (Unit → ℝ)) Unit where
  step xs r := xs ++ [r]
  out xs r := ((DecisionMemory.source k v qr).out xs r,
    fun _ => rho r + l (response (build k v (xs ++ [r])) (qr r)))
  obs _ := ()

def program (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (rho : R → ℝ) :
    Transducer ((R → I → ℝ) × Field R Unit) R (Option I × (Unit → ℝ)) Unit where
  step s r := (DecisionMemory.add o k v qr s.1 r,
    add (fun a r => k (qr a) r) (scalar l v) s.2 r)
  out s r := ((DecisionMemory.program o k v qr).out s.1 r,
    EndogenousMemory.emit (fun a r => k (qr a) r) (scalar l v) id
      (fun r _ => rho r) s.2 r)
  obs _ := ()

theorem scalar_output (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (rho : R → ℝ) (xs : List R) (r : R) :
    ((source k v l qr rho).out xs r).2 =
      (EndogenousMemory.source k (scalar l v) qr (fun r _ => rho r)).out xs r := by
  funext _
  rw [EndogenousMemory.source_output, project_build]
  change rho r + l (fun i => (build k v (xs ++ [r])).2 (qr r) i /
    (build k v (xs ++ [r])).1 (qr r)) =
    rho r + l ((build k v (xs ++ [r])).2 (qr r)) / (build k v (xs ++ [r])).1 (qr r)
  rw [read_div]

theorem state_snoc (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (rho : R → ℝ) (xs : List R) (r : R) :
    state o k v l qr (xs ++ [r]) = (program o k v l qr rho).step (state o k v l qr xs) r := by
  refine Prod.ext (DecisionMemory.state_snoc o k v qr xs r) ?_
  change (state o k v l qr (xs ++ [r])).2 =
    add (fun a r => k (qr a) r) (scalar l v) (state o k v l qr xs).2 r
  rw [state_scalar, build_snoc, state_scalar]; rfl

/-- Shared first-coordinate output identity for all three joint decision-value programs. -/
private lemma decision_out_step (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (qr : R → Q) (hk : ∀ q r, 0 < k q r) (ys : List R) (r : R) :
    (DecisionMemory.source k v qr).out ys r =
      firstMax (DecisionMemory.add o k v qr (DecisionMemory.state o k v qr ys) r r) Finset.univ := by
  rw [DecisionMemory.source_out o k v qr hk]
  change firstMax (DecisionMemory.state o k v qr (ys ++ [r]) r) Finset.univ = _
  rw [DecisionMemory.state_snoc]

theorem source_trace (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (rho : R → ℝ)
    (hk : ∀ q r, 0 < k q r) (xs w : List R) :
    (source k v l qr rho).fullTrace xs w =
      (program o k v l qr rho).fullTrace (state o k v l qr xs) w := by
  apply DecidingComposition.projection_fullTrace
  · exact state_snoc o k v l qr rho
  · intro ys r
    refine Prod.ext (decision_out_step o k v qr hk ys r) ?_
    rw [scalar_output]
    change (EndogenousMemory.source k (scalar l v) qr (fun r _ => rho r)).out ys r =
      EndogenousMemory.emit (fun a r => k (qr a) r) (scalar l v) id
        (fun r _ => rho r) (state o k v l qr ys).2 r
    rw [state_scalar]; rfl
  · intro _; rfl

/-- Protected projections reuse the owned lockstep law. -/
theorem projected_futures (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (rho : R → ℝ) (xs ys : List R)
    (h : ∀ w, (source k v l qr rho).fullTrace xs w = (source k v l qr rho).fullTrace ys w) :
    (∀ w, (DecisionMemory.source k v qr).fullTrace xs w =
      (DecisionMemory.source k v qr).fullTrace ys w) ∧
    (∀ w, (EndogenousMemory.source k (scalar l v) qr (fun r _ => rho r)).fullTrace xs w =
      (EndogenousMemory.source k (scalar l v) qr (fun r _ => rho r)).fullTrace ys w) := by
  have hc (zs w : List R) := lockstep_trace
    (source k v l qr rho) (DecisionMemory.source k v qr)
    (fun _ => True) id id Prod.fst id (fun _ _ _ => trivial)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) zs w trivial
  have hv (zs w : List R) := lockstep_trace
    (source k v l qr rho) (EndogenousMemory.source k (scalar l v) qr (fun r _ => rho r))
    (fun _ => True) id id Prod.snd id (fun _ _ _ => trivial)
    (fun _ _ _ => rfl) (fun s r _ => scalar_output k v l qr rho s r)
    (fun _ _ => rfl) zs w trivial
  simp only [List.map_id, id_eq] at hc hv
  refine ⟨fun w => Prod.ext rfl ?_, fun w => Prod.ext rfl ?_⟩
  · dsimp only [Transducer.fullTrace]; rw [← hc xs w, ← hc ys w]
    exact congrArg (fun t => t.map fun p => (p.1.1, p.2)) (congrArg Prod.snd (h w))
  · dsimp only [Transducer.fullTrace]; rw [← hv xs w, ← hv ys w]
    exact congrArg (fun t => t.map fun p => (p.1.2, p.2)) (congrArg Prod.snd (h w))

theorem future_iff_state (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (rho : R → ℝ)
    (hk : ∀ q r, 0 < k q r) (mid : MidpointMemory.AdmitsMidpoints o k v qr)
    (pairs : ∀ a, ∃ b, qr b = qr a ∧ k (qr a) a = k (qr a) b ∧ l (v a) ≠ l (v b))
    (xs ys : List R) :
    (∀ w, (source k v l qr rho).fullTrace xs w = (source k v l qr rho).fullTrace ys w) ↔
      state o k v l qr xs = state o k v l qr ys := by
  refine ⟨fun h => ?_, fun h w => by
    rw [source_trace o k v l qr rho hk, source_trace o k v l qr rho hk, h]⟩
  obtain ⟨hd, hv⟩ := projected_futures k v l qr rho xs ys h
  refine Prod.ext ((MidpointMemory.future_iff_state o k v qr hk mid xs ys).mp hd) ?_
  rw [state_scalar, state_scalar]
  exact (AccessibleMemory.future_iff_field k (scalar l v) qr (fun r _ => rho r) hk
    (fun a => let ⟨b, hb⟩ := pairs a; ⟨b, (), hb⟩) xs ys).mp hv

theorem future_iff_full_field (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (rho : R → ℝ)
    (hk : ∀ q r, 0 < k q r) (mid : MidpointMemory.AdmitsMidpoints o k v qr)
    (pairs : ∀ a, ∃ b, qr b = qr a ∧ k (qr a) a = k (qr a) b ∧ l (v a) ≠ l (v b))
    (hc : commonGain l ≠ 0) (xs ys : List R) :
    (∀ w, (source k v l qr rho).fullTrace xs w = (source k v l qr rho).fullTrace ys w) ↔
      AccessibleMemory.pull qr (build k v xs) = AccessibleMemory.pull qr (build k v ys) := by
  rw [future_iff_state o k v l qr rho hk mid pairs]
  exact ⟨fun h => profile_injective o l hc h, congrArg (profile o l)⟩

theorem future_iff_contrast_mass (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (rho : R → ℝ)
    (hk : ∀ q r, 0 < k q r) (mid : MidpointMemory.AdmitsMidpoints o k v qr)
    (pairs : ∀ a, ∃ b, qr b = qr a ∧ k (qr a) a = k (qr a) b ∧ l (v a) ≠ l (v b))
    (hc : commonGain l = 0) (xs ys : List R) :
    (∀ w, (source k v l qr rho).fullTrace xs w = (source k v l qr rho).fullTrace ys w) ↔
      contrastMass o (AccessibleMemory.pull qr (build k v xs)) =
        contrastMass o (AccessibleMemory.pull qr (build k v ys)) := by
  rw [future_iff_state o k v l qr rho hk mid pairs]
  exact profile_zero_iff o l hc _ _

def gapProgram (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (rho : R → ℝ) :
    Transducer ((R → I → ℝ) × (R → ℝ)) R (Option I × (Unit → ℝ)) Unit where
  step s r := (DecisionMemory.add o k v qr s.1 r, fun a => s.2 a + k (qr a) r)
  out s r := (firstMax (DecisionMemory.add o k v qr s.1 r r) Finset.univ,
    fun _ => rho r + l (DecisionMemory.add o k v qr s.1 r r) / (s.2 r + k (qr r) r))
  obs _ := ()

theorem gap_program_trace (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (rho : R → ℝ)
    (hk : ∀ q r, 0 < k q r) (hc : commonGain l = 0) (xs w : List R) :
    (source k v l qr rho).fullTrace xs w = (gapProgram o k v l qr rho).fullTrace
      (contrastMass o (AccessibleMemory.pull qr (build k v xs))) w := by
  apply DecidingComposition.projection_fullTrace
  · intro ys r
    exact Prod.ext (DecisionMemory.state_snoc o k v qr ys r)
      (funext fun a => congrFun (congrArg Prod.fst (build_snoc k v ys r)) (qr a))
  · intro ys r
    refine Prod.ext (decision_out_step o k v qr hk ys r) (funext fun _ => ?_)
    change rho r + l (fun i => (build k v (ys ++ [r])).2 (qr r) i /
      (build k v (ys ++ [r])).1 (qr r)) = _
    rw [read_div, read_centered l o hc]
    change rho r + l (DecisionMemory.state o k v qr (ys ++ [r]) r) /
      (build k v (ys ++ [r])).1 (qr r) = _
    rw [DecisionMemory.state_snoc, build_snoc]; rfl
  · intro _; rfl

def constantProgram (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (qr : R → Q) (rho : R → ℝ) (c : ℝ) :
    Transducer (R → I → ℝ) R (Option I × (Unit → ℝ)) Unit where
  step s r := DecisionMemory.add o k v qr s r
  out s r := ((DecisionMemory.program o k v qr).out s r, fun _ => rho r + c)
  obs _ := ()

omit [LinearOrder I] [Fintype I] in
theorem constant_read (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (hk : ∀ q r, 0 < k q r) (c : ℝ)
    (hc : ∀ r, l (v r) = c) (xs : List R) (hn : xs ≠ []) (q : Q) :
    l (response (build k v xs) q) = c := by
  have he := constant_moment k (scalar l v) (fun _ => c) (fun r => funext fun _ => hc r) xs q ()
  rw [project_build] at he
  change l ((build k v xs).2 q) = (build k v xs).1 q * c at he
  change l (fun i => (build k v xs).2 q i / (build k v xs).1 q) = c
  rw [read_div, he]
  field_simp [ne_of_gt (mass_pos k v hk xs hn q)]

theorem constant_program_trace (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (rho : R → ℝ)
    (hk : ∀ q r, 0 < k q r) (c : ℝ) (hc : ∀ r, l (v r) = c) (xs w : List R) :
    (source k v l qr rho).fullTrace xs w = (constantProgram o k v qr rho c).fullTrace
      (DecisionMemory.state o k v qr xs) w := by
  apply DecidingComposition.projection_fullTrace
  · exact DecisionMemory.state_snoc o k v qr
  · intro ys r
    refine Prod.ext (decision_out_step o k v qr hk ys r) (funext fun _ => ?_)
    change rho r + l (response (build k v (ys ++ [r])) (qr r)) = rho r + c
    rw [constant_read k v l hk c hc _ (by simp)]
  · intro _; rfl

theorem constant_future_iff (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (l : (I → ℝ) →ₗ[ℝ] ℝ) (qr : R → Q) (rho : R → ℝ)
    (hk : ∀ q r, 0 < k q r) (mid : MidpointMemory.AdmitsMidpoints o k v qr)
    (c : ℝ) (hc : ∀ r, l (v r) = c) (xs ys : List R) :
    (∀ w, (source k v l qr rho).fullTrace xs w = (source k v l qr rho).fullTrace ys w) ↔
      DecisionMemory.state o k v qr xs = DecisionMemory.state o k v qr ys :=
  ⟨fun h => (MidpointMemory.future_iff_state o k v qr hk mid xs ys).mp
      (projected_futures k v l qr rho xs ys h).1,
    fun h w => by
      rw [constant_program_trace o k v l qr rho hk c hc,
        constant_program_trace o k v l qr rho hk c hc, h]⟩

end
end VerificationKernel.Mechanics.Recovered.DecisionValueMemory

end
