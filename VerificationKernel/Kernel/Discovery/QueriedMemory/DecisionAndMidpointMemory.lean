import VerificationKernel.Kernel.Discovery.QueriedMemory.EndogenousCertificates
import VerificationKernel.Kernel.Decisions.NativeMargins

/-! Ordered all-rival decision translation, choice-only memory, and source-image midpoint memory. -/

section

/-! Ordered all-rival selection helpers. Common-shift/divisor invariance is
owned algebra; translation separation will be bound to actual source appends. -/
namespace VerificationKernel.Mechanics.Recovered.DecisionTranslation
noncomputable section
variable {I : Type*} [LinearOrder I]

theorem firstMax_order (x y : I → ℝ) (L : Finset I)
    (h : ∀ i ∈ L, ∀ j ∈ L, x i ≤ x j ↔ y i ≤ y j) :
    firstMax x L = firstMax y L := by
  cases hx : firstMax x L with
  | none => rw [firstMax_eq_none_iff.mp hx]; exact (firstMax_empty y).symm
  | some a =>
      cases hy : firstMax y L with
      | none => rw [firstMax_eq_none_iff.mp hy, firstMax_empty] at hx; contradiction
      | some b =>
          obtain ⟨ha, hxa, hta⟩ := firstMax_spec hx
          obtain ⟨hb, hyb, htb⟩ := firstMax_spec hy
          have hxy : x a = x b := le_antisymm ((h a ha b hb).mpr (hyb a ha)) (hxa b hb)
          have hyx : y a = y b := le_antisymm (hyb a ha) ((h b hb a ha).mp (hxa b hb))
          exact congrArg some (le_antisymm (hta b hb hxy.symm) (htb a ha hyx))

theorem normalized_choice (x : I → ℝ) (z : ℝ) (hz : 0 < z)
    (o : I) (L : Finset I) :
    firstMax (fun i => x i / z) L = firstMax (fun i => x i - x o) L :=
  firstMax_order _ _ L fun _ _ _ _ =>
    (div_le_div_iff_of_pos_right hz).trans (sub_le_sub_iff_right (x o)).symm

variable [Fintype I]

/-- Every other candidate is kept and placed strictly below the designated
winner. This is an algebraic shift, not yet an admitted source event. -/
theorem separating_shift (x y : I → ℝ) (o i : I)
    (hx : x o = 0) (hy : y o = 0) (hxy : x i < y i) :
    ∃ t : I → ℝ, t o = 0 ∧
      firstMax (fun j => x j + t j) Finset.univ = some o ∧
      firstMax (fun j => y j + t j) Finset.univ = some i := by
  classical
  have hio : i ≠ o := fun h => by subst h; linarith
  let d := -(x i + y i) / 2
  let t : I → ℝ := fun j => if j = o then 0 else if j = i then d else min (-x j) (y i + d - y j) - 1
  have hto : t o = 0 := by simp [t]
  have hti : t i = d := by simp [t, hio]
  refine ⟨t, hto, ?_, ?_⟩
  · refine NativeSelection.firstMax_eq_of_strict _ _ o (Finset.mem_univ o) fun j _ hjo => ?_
    rw [hto, hx]; by_cases hji : j = i
    · subst hji; rw [hti]; dsimp [d]; linarith
    · simp only [t, if_neg hjo, if_neg hji]; linarith [min_le_left (-x j) (y i + d - y j)]
  · refine NativeSelection.firstMax_eq_of_strict _ _ i (Finset.mem_univ i) fun j _ hji => ?_
    rw [hti]; by_cases hjo : j = o
    · subst hjo; rw [hto, hy]; dsimp [d]; linarith
    · simp only [t, if_neg hjo, if_neg hji]; linarith [min_le_right (-x j) (y i + d - y j)]

/-- The complete centered score vector is observable through translated
choices. Admission of those translations is a separate source obligation. -/
theorem choices_iff_centered (x y : I → ℝ) (o : I)
    (hx : x o = 0) (hy : y o = 0) :
    (∀ t : I → ℝ, t o = 0 →
      firstMax (fun i => x i + t i) Finset.univ =
        firstMax (fun i => y i + t i) Finset.univ) ↔ x = y := by
  refine ⟨fun h => funext fun i => by_contra fun hne => ?_, fun h _ _ => by subst h; rfl⟩
  have contra {u v : I → ℝ} (hu : u o = 0) (hv : v o = 0) (hlt : u i < v i)
      (heq : ∀ t : I → ℝ, t o = 0 →
        firstMax (fun j => u j + t j) Finset.univ = firstMax (fun j => v j + t j) Finset.univ) :
      False := by
    obtain ⟨t, ht, huo, hvi⟩ := separating_shift u v o i hu hv hlt
    have hoi : o = i := Option.some.inj (huo.symm.trans ((heq t ht).trans hvi))
    subst hoi; linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact contra hx hy hlt h
  · exact contra hy hx hgt (fun t ht => (h t ht).symm)

end
end VerificationKernel.Mechanics.Recovered.DecisionTranslation

end

section

/-! Exact choice-only memory. The actual query and appended payload are roles
of the same event. No independent query, score consumer or native claim. -/
namespace VerificationKernel.Mechanics.Recovered.DecisionMemory
noncomputable section
variable {Q R I : Type*}

def increment (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (q : Q) (r : R) (i : I) : ℝ := k q r * (v r i - v r o)

def contrast (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (xs : List R) (q : Q) (i : I) : ℝ :=
  (QueryMemory.build k v xs).2 q i - (QueryMemory.build k v xs).2 q o

/-- Only query roles of actual admitted events are observed. -/
def state (o : I) (k : Q → R → ℝ) (v : R → I → ℝ) (qr : R → Q)
    (xs : List R) : R → I → ℝ := fun a => contrast o k v xs (qr a)

def add (o : I) (k : Q → R → ℝ) (v : R → I → ℝ) (qr : R → Q)
    (d : R → I → ℝ) (r : R) : R → I → ℝ :=
  fun a i => d a i + increment o k v (qr a) r i

theorem contrast_snoc (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (xs : List R) (r : R) (q : Q) (i : I) :
    contrast o k v (xs ++ [r]) q i =
      contrast o k v xs q i + increment o k v q r i := by
  simp only [contrast, QueryMemory.build_snoc, QueryMemory.add, increment]
  ring

theorem state_snoc (o : I) (k : Q → R → ℝ) (v : R → I → ℝ) (qr : R → Q)
    (xs : List R) (r : R) :
    state o k v qr (xs ++ [r]) = add o k v qr (state o k v qr xs) r := by
  funext a i
  exact contrast_snoc o k v xs r (qr a) i

theorem repeat_contrast (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (xs : List R) (r : R) (n : ℕ) (q : Q) (i : I) :
    contrast o k v (xs ++ List.replicate n r) q i =
      contrast o k v xs q i + (n : ℝ) * increment o k v q r i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ', ← List.append_assoc, contrast_snoc, ih]
      push_cast
      ring

/-- Strong sufficient source admission, not an arbitrary score intervention. -/
def RepeatedTranslations (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (qr : R → Q) : Prop :=
  ∀ a : R, ∀ t : I → ℝ, t o = 0 →
    ∃ r : R, ∃ n : ℕ, 0 < n ∧ qr r = qr a ∧
      ∀ i, (n : ℝ) * increment o k v (qr a) r i = t i

variable [LinearOrder I] [Fintype I]

/-- The complete source retains every record and reads all normalized scores. -/
def source (k : Q → R → ℝ) (v : R → I → ℝ) (qr : R → Q) :
    Transducer (List R) R (Option I) Unit where
  step xs r := xs ++ [r]
  out xs r := firstMax (QueryMemory.response (QueryMemory.build k v (xs ++ [r]))
    (qr r)) Finset.univ
  obs _ := ()

/-- The replacement drops mass and common-mode numerator only for this
complete ordered-choice consumer. Its state can remain infinite dimensional. -/
def program (o : I) (k : Q → R → ℝ) (v : R → I → ℝ) (qr : R → Q) :
    Transducer (R → I → ℝ) R (Option I) Unit where
  step d r := add o k v qr d r
  out d r := firstMax (add o k v qr d r r) Finset.univ
  obs _ := ()

theorem source_out (o : I) (k : Q → R → ℝ) (v : R → I → ℝ) (qr : R → Q)
    (hk : ∀ q r, 0 < k q r) (xs : List R) (r : R) :
    (source k v qr).out xs r = firstMax (contrast o k v (xs ++ [r]) (qr r))
      Finset.univ := by
  exact DecisionTranslation.normalized_choice _ _
    (QueryMemory.mass_pos k v hk (xs ++ [r]) (by simp) (qr r)) o Finset.univ

theorem source_trace (o : I) (k : Q → R → ℝ) (v : R → I → ℝ) (qr : R → Q)
    (hk : ∀ q r, 0 < k q r) (xs : List R) (w : List R) :
    (source k v qr).fullTrace xs w =
      (program o k v qr).fullTrace (state o k v qr xs) w := by
  apply DecidingComposition.projection_fullTrace
  · intro ys r; exact state_snoc o k v qr ys r
  · intro ys r
    rw [source_out o k v qr hk]
    change firstMax (state o k v qr (ys ++ [r]) r) Finset.univ = _
    rw [state_snoc]
    rfl
  · intro ys; rfl

theorem state_preserves_futures (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (qr : R → Q) (hk : ∀ q r, 0 < k q r) (xs ys : List R)
    (h : state o k v qr xs = state o k v qr ys) (w : List R) :
    (source k v qr).fullTrace xs w = (source k v qr).fullTrace ys w := by
  rw [source_trace o k v qr hk, source_trace o k v qr hk, h]

theorem source_run (k : Q → R → ℝ) (v : R → I → ℝ) (qr : R → Q)
    (xs w : List R) : (source k v qr).run xs w = xs ++ w := by
  induction w generalizing xs with
  | nil => simp
  | cons r w ih =>
      simpa [source, List.append_assoc] using ih (xs ++ [r])

theorem out_after (k : Q → R → ℝ) (v : R → I → ℝ) (qr : R → Q)
    (xs ys : List R)
    (h : ∀ w, (source k v qr).fullTrace xs w = (source k v qr).fullTrace ys w)
    (w : List R) (r : R) :
    (source k v qr).out (xs ++ w) r = (source k v qr).out (ys ++ w) r := by
  have hp := congrArg Prod.snd (h w)
  have hs := congrArg Prod.snd (h (w ++ [r]))
  dsimp [Transducer.fullTrace] at hp hs
  rw [Transducer.trace_append, Transducer.trace_append, hp] at hs
  have ht := List.append_cancel_left hs
  rw [source_run, source_run] at ht
  simpa [Transducer.trace, source] using ht

theorem state_of_futures (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (qr : R → Q) (hk : ∀ q r, 0 < k q r)
    (admitted : RepeatedTranslations o k v qr) (xs ys : List R)
    (h : ∀ w, (source k v qr).fullTrace xs w = (source k v qr).fullTrace ys w) :
    state o k v qr xs = state o k v qr ys := by
  funext a
  apply (DecisionTranslation.choices_iff_centered _ _ o
    (by simp [state, contrast]) (by simp [state, contrast])).mp
  intro t ht
  obtain ⟨r, n, hn, hqr, htotal⟩ := admitted a t ht
  cases n with
  | zero => omega
  | succ n =>
      have he := out_after k v qr xs ys h (List.replicate n r) r
      rw [source_out o k v qr hk, source_out o k v qr hk] at he
      have hex (zs : List R) :
          contrast o k v ((zs ++ List.replicate n r) ++ [r]) (qr r) =
            fun i => state o k v qr zs a i + t i := by
        funext i
        rw [List.append_assoc, ← List.replicate_succ', hqr, repeat_contrast, htotal]
        rfl
      rw [hex xs, hex ys] at he
      exact he

/-- Exact behavioral state under admitted source translations, not equality
of normalized values, scores, native states, or a selected-history guarantee. -/
theorem future_iff_state (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (qr : R → Q) (hk : ∀ q r, 0 < k q r)
    (admitted : RepeatedTranslations o k v qr) (xs ys : List R) :
    (∀ w, (source k v qr).fullTrace xs w = (source k v qr).fullTrace ys w) ↔
      state o k v qr xs = state o k v qr ys :=
  ⟨state_of_futures o k v qr hk admitted xs ys,
    fun h => state_preserves_futures o k v qr hk xs ys h⟩

end
end VerificationKernel.Mechanics.Recovered.DecisionMemory

end

section

/-! The required comparison can remain within the source image. Full arbitrary
centered-output translation is unnecessary; all actual rivals are retained. -/
namespace VerificationKernel.Mechanics.Recovered.MidpointMemory
noncomputable section
variable {Q R I : Type*}

def midpointShift (x y : I → ℝ) : I → ℝ := fun i => -((x i + y i) / 2)

def AdmitsMidpoints (o : I) (k : Q → R → ℝ) (v : R → I → ℝ)
    (qr : R → Q) : Prop :=
  ∀ xs ys : List R, ∀ a : R, ∃ r : R, ∃ n : ℕ, 0 < n ∧ qr r = qr a ∧
    ∀ i, (n : ℝ) * DecisionMemory.increment o k v (qr a) r i =
      midpointShift (DecisionMemory.contrast o k v xs (qr a))
        (DecisionMemory.contrast o k v ys (qr a)) i

theorem full_translations_admit_midpoints (o : I) (k : Q → R → ℝ)
    (v : R → I → ℝ) (qr : R → Q)
    (h : DecisionMemory.RepeatedTranslations o k v qr) :
    AdmitsMidpoints o k v qr := by
  intro xs ys a
  exact h a _ (by simp [midpointShift, DecisionMemory.contrast])

variable [LinearOrder I] [Fintype I]

/-- At the common midpoint the two score vectors are opposites. A shared
maximizer must therefore be a minimum as well, forcing the centered difference
to vanish. No omitted rival or fitted output label is involved. -/
theorem midpoint_choice_iff (x y : I → ℝ) (o : I) (hx : x o = 0) (hy : y o = 0) :
    firstMax (fun i => x i + midpointShift x y i) Finset.univ =
      firstMax (fun i => y i + midpointShift x y i) Finset.univ ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  cases hs : firstMax (fun i => x i + midpointShift x y i) Finset.univ with
  | none =>
      have hm : o ∈ (Finset.univ : Finset I) := Finset.mem_univ o
      rw [firstMax_eq_none_iff.mp hs] at hm; simp at hm
  | some a =>
      have hmax := (firstMax_spec hs).2.1
      have hmin := (firstMax_spec (h.symm.trans hs)).2.1
      have ha : x a = y a := by
        have hp := hmax o (Finset.mem_univ o); have hn := hmin o (Finset.mem_univ o)
        dsimp [midpointShift] at hp hn; rw [hx, hy] at hp hn; linarith
      funext i
      have hi := hmax i (Finset.mem_univ i); have hj := hmin i (Finset.mem_univ i)
      dsimp [midpointShift] at hi hj; linarith

theorem repeated_out (o : I) (k : Q → R → ℝ) (v : R → I → ℝ) (qr : R → Q)
    (hk : ∀ q r, 0 < k q r) (xs : List R) (r : R) (n : ℕ) :
    (DecisionMemory.source k v qr).out (xs ++ List.replicate n r) r =
      firstMax (fun i => DecisionMemory.contrast o k v xs (qr r) i +
        ((n+1 : ℕ) : ℝ) * DecisionMemory.increment o k v (qr r) r i) Finset.univ := by
  rw [DecisionMemory.source_out o k v qr hk, List.append_assoc, ← List.replicate_succ']
  congr 1
  funext i
  exact DecisionMemory.repeat_contrast o k v xs r (n+1) (qr r) i

/-- A local necessity result at one actual query. Its witness may depend on
the two source histories; it does not depend on expected output labels. -/
theorem point_of_futures (o : I) (k : Q → R → ℝ) (v : R → I → ℝ) (qr : R → Q)
    (hk : ∀ q r, 0 < k q r) (xs ys : List R) (a : R)
    (admitted : ∃ r : R, ∃ n : ℕ, 0 < n ∧ qr r = qr a ∧
      ∀ i, (n : ℝ) * DecisionMemory.increment o k v (qr a) r i =
        midpointShift (DecisionMemory.contrast o k v xs (qr a))
          (DecisionMemory.contrast o k v ys (qr a)) i)
    (h : ∀ w, (DecisionMemory.source k v qr).fullTrace xs w =
      (DecisionMemory.source k v qr).fullTrace ys w) :
    DecisionMemory.state o k v qr xs a = DecisionMemory.state o k v qr ys a := by
  apply (midpoint_choice_iff _ _ o
    (by simp [DecisionMemory.state, DecisionMemory.contrast])
    (by simp [DecisionMemory.state, DecisionMemory.contrast])).mp
  obtain ⟨r, n, hn, hq, htotal⟩ := admitted
  cases n with
  | zero => omega
  | succ n =>
      have he := DecisionMemory.out_after k v qr xs ys h (List.replicate n r) r
      rw [repeated_out o k v qr hk, repeated_out o k v qr hk] at he
      simpa only [hq, htotal, DecisionMemory.state] using he

theorem future_iff_state (o : I) (k : Q → R → ℝ) (v : R → I → ℝ) (qr : R → Q)
    (hk : ∀ q r, 0 < k q r) (admitted : AdmitsMidpoints o k v qr) (xs ys : List R) :
    (∀ w, (DecisionMemory.source k v qr).fullTrace xs w =
      (DecisionMemory.source k v qr).fullTrace ys w) ↔
        DecisionMemory.state o k v qr xs = DecisionMemory.state o k v qr ys := by
  constructor
  · intro h
    funext a
    exact point_of_futures o k v qr hk xs ys a (admitted xs ys a) h
  · exact fun h => DecisionMemory.state_preserves_futures o k v qr hk xs ys h

end
end VerificationKernel.Mechanics.Recovered.MidpointMemory

end
