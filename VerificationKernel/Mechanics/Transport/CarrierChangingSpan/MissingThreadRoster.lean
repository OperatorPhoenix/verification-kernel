import VerificationKernel.Mechanics.Transport.CarrierChangingSpan.ThreadComparisonAndSaturation

/-!
# Carrier-changing span: exact missing-thread roster and finite defect count

Exact missing-thread roster characterization, canonical quotient-class roster
presentations, cartesian exactness, and finite cardinality defect count.
-/

universe uA uB uC

namespace VerificationKernel.Mechanics.Transport

namespace ThreadComparison

variable
    {I : Type uA}
    {J : Type uB}
    (T : ThreadComparison I J)

/-! ## Exact missing-thread roster -/

/-- A fine `F`-class literally meets the selected old image.  The definition
is quotient-level and existential; it makes no representative choice. -/
def FineClassMeetsOld
    (u : T.UpperApex) : Prop :=
  ∃ x : I,
    u = Quotient.mk T.fine (T.map x)

/-- The containing coarse `E`-class of a fine class meets the selected old
image. -/
def CoarseClassMeetsOld
    (u : T.UpperApex) : Prop :=
  ∃ x : I,
    T.upperCoarseLeg u =
      Quotient.mk T.coarse (T.map x)

/-- Fine-class form of the missing roster `Ω`: its containing coarse class
meets the old image, while the fine class itself does not. -/
def MissingFineRoster : Set T.UpperApex :=
  {u |
    T.CoarseClassMeetsOld u ∧
      ¬ T.FineClassMeetsOld u}

/-- The fine class carried by a formal pullback thread meets the old image. -/
def PullbackFineClassMeetsOld
    (p : T.PullbackApex) : Prop :=
  T.FineClassMeetsOld p.1.1

/-- The containing coarse class carried by a formal pullback thread meets the
old image. -/
def PullbackCoarseClassMeetsOld
    (p : T.PullbackApex) : Prop :=
  T.CoarseClassMeetsOld p.1.1

/-- Every point of the ordinary pullback has a coarse class meeting the old
image.  Its lower coordinate supplies the witness. -/
theorem pullback_coarseClassMeetsOld
    (p : T.PullbackApex) :
    T.PullbackCoarseClassMeetsOld p := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep p.1.2
  refine ⟨x, ?_⟩
  calc
    T.upperCoarseLeg p.1.1 =
        T.lowerFineLeg p.1.2 :=
      p.2
    _ = Quotient.mk T.coarse (T.map x) := by
      rw [← hx]
      rfl

/-- A pullback thread is directly realized exactly when its fine class meets
the old image. -/
theorem mem_range_kappa_iff_fineClassMeetsOld
    (p : T.PullbackApex) :
    p ∈ Set.range T.kappa ↔
      T.PullbackFineClassMeetsOld p := by
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Quotient.inductionOn with
    | _ x =>
        exact ⟨x, rfl⟩
  · rintro ⟨x, hfirst⟩
    refine
      ⟨Quotient.mk T.directSetoid x, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact hfirst.symm
    · apply T.lowerFineLeg_injective
      calc
        T.lowerFineLeg
            (Quotient.mk T.lowerSetoid x) =
            Quotient.mk T.coarse (T.map x) :=
          rfl
        _ = T.upperCoarseLeg p.1.1 := by
          rw [hfirst]
          rfl
        _ = T.lowerFineLeg p.1.2 :=
          p.2

/-! ## Canonical quotient-class roster presentations -/

/-- Fine classes that literally meet the selected old image. -/
abbrev DirectClassRoster :=
  {u : T.UpperApex // T.FineClassMeetsOld u}

/-- Fine classes whose containing coarse class meets the selected old
image. -/
abbrev PullbackClassRoster :=
  {u : T.UpperApex // T.CoarseClassMeetsOld u}

/-- The canonical fine-class coordinate of a directly realized class. -/
def directClassMap
    (q : T.DirectApex) :
    T.DirectClassRoster :=
  ⟨(T.kappa q).1.1,
    (T.mem_range_kappa_iff_fineClassMeetsOld
      (T.kappa q)).1 ⟨q, rfl⟩⟩

@[simp]
theorem directClassMap_mk
    (x : I) :
    (T.directClassMap
        (Quotient.mk T.directSetoid x)).1 =
      Quotient.mk T.fine (T.map x) :=
  rfl

/-- The canonical direct class coordinate is injective. -/
theorem directClassMap_injective :
    Function.Injective T.directClassMap := by
  intro q q' h
  induction q using Quotient.inductionOn with
  | _ x =>
      induction q' using Quotient.inductionOn with
      | _ x' =>
          have hclass :
              Quotient.mk T.fine (T.map x) =
                Quotient.mk T.fine (T.map x') :=
            congrArg Subtype.val h
          apply Quotient.sound
          exact @Quotient.exact _ T.fine _ _ hclass

/-- Every fine class meeting the old image is represented by a unique direct
class. -/
theorem directClassMap_surjective :
    Function.Surjective T.directClassMap := by
  rintro ⟨u, ⟨x, hx⟩⟩
  refine
    ⟨Quotient.mk T.directSetoid x, ?_⟩
  apply Subtype.ext
  exact hx.symm

/-- Canonical description
`C_KI ≃ {F-classes meeting the old image}`.

The forward coordinate is canonical.  `Equiv.ofBijective` packages its
unique inverse noncomputably because the subtype records image membership as
a proposition. -/
noncomputable def directApexClassEquiv :
    T.DirectApex ≃ T.DirectClassRoster :=
  Equiv.ofBijective T.directClassMap
    ⟨T.directClassMap_injective,
      T.directClassMap_surjective⟩

@[simp]
theorem directApexClassEquiv_apply
    (q : T.DirectApex) :
    T.directApexClassEquiv q =
      T.directClassMap q :=
  rfl

/-- The canonical first-coordinate projection of a formal pullback thread. -/
def pullbackClassMap
    (p : T.PullbackApex) :
    T.PullbackClassRoster :=
  ⟨p.1.1, T.pullback_coarseClassMeetsOld p⟩

@[simp]
theorem pullbackClassMap_val
    (p : T.PullbackApex) :
    (T.pullbackClassMap p).1 = p.1.1 :=
  rfl

/-- A compatible pullback thread is determined by its upper fine class. -/
theorem pullbackClassMap_injective :
    Function.Injective T.pullbackClassMap := by
  intro p p' h
  have hfirst : p.1.1 = p'.1.1 :=
    congrArg Subtype.val h
  apply Subtype.ext
  apply Prod.ext
  · exact hfirst
  · apply T.lowerFineLeg_injective
    calc
      T.lowerFineLeg p.1.2 =
          T.upperCoarseLeg p.1.1 :=
        p.2.symm
      _ = T.upperCoarseLeg p'.1.1 :=
        congrArg T.upperCoarseLeg hfirst
      _ = T.lowerFineLeg p'.1.2 :=
        p'.2

/-- Every upper fine class whose containing coarse class meets the old image
supplies exactly one compatible pullback thread. -/
theorem pullbackClassMap_surjective :
    Function.Surjective T.pullbackClassMap := by
  rintro ⟨u, ⟨x, hx⟩⟩
  let p : T.PullbackApex :=
    ⟨(u, Quotient.mk T.lowerSetoid x), hx⟩
  refine ⟨p, ?_⟩
  apply Subtype.ext
  rfl

/-- Canonical description
`P_KJI ≃ {F-classes whose E-class meets the old image}`. -/
noncomputable def pullbackApexClassEquiv :
    T.PullbackApex ≃ T.PullbackClassRoster :=
  Equiv.ofBijective T.pullbackClassMap
    ⟨T.pullbackClassMap_injective,
      T.pullbackClassMap_surjective⟩

@[simp]
theorem pullbackApexClassEquiv_apply
    (p : T.PullbackApex) :
    T.pullbackApexClassEquiv p =
      T.pullbackClassMap p :=
  rfl

/-- Every fine class meeting the old image has a containing coarse class
meeting that image. -/
theorem coarseClassMeetsOld_of_fineClassMeetsOld
    {u : T.UpperApex}
    (h : T.FineClassMeetsOld u) :
    T.CoarseClassMeetsOld u := by
  rcases h with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [hx]
  rfl

/-- Inclusion of realized fine classes into formally compatible fine
classes. -/
def classRosterInclusion :
    T.DirectClassRoster → T.PullbackClassRoster :=
  fun u =>
    ⟨u.1,
      T.coarseClassMeetsOld_of_fineClassMeetsOld u.2⟩

@[simp]
theorem classRosterInclusion_val
    (u : T.DirectClassRoster) :
    (T.classRosterInclusion u).1 = u.1 :=
  rfl

/-- Choice-free forward-map form of the class-roster comparison: the
pullback fine-class projection sends `κ` to literal roster inclusion. -/
theorem kappa_classMaps_commute
    (q : T.DirectApex) :
    T.pullbackClassMap (T.kappa q) =
      T.classRosterInclusion
        (T.directClassMap q) := by
  apply Subtype.ext
  rfl

/-- Under the two canonical class-roster descriptions, `κ` is literally the
inclusion of fine classes meeting the old image into fine classes whose
coarse class meets that image.  This is the noncomputable-Equiv packaging
corollary of `kappa_classMaps_commute`; only inverse packaging uses choice. -/
theorem kappa_identified_with_classRosterInclusion
    (q : T.DirectApex) :
    T.pullbackApexClassEquiv (T.kappa q) =
      T.classRosterInclusion
        (T.directApexClassEquiv q) := by
  apply Subtype.ext
  rfl

/-- Pullback-level exact missing-thread roster.  This is the classwise
defect, not merely a name for the set-theoretic complement. -/
def MissingThreads : Set T.PullbackApex :=
  {p |
    T.PullbackCoarseClassMeetsOld p ∧
      ¬ T.PullbackFineClassMeetsOld p}

@[simp]
theorem mem_missingThreads_iff
    (p : T.PullbackApex) :
    p ∈ T.MissingThreads ↔
      T.PullbackCoarseClassMeetsOld p ∧
        ¬ T.PullbackFineClassMeetsOld p :=
  Iff.rfl

/-- A formal compatible thread is missing exactly when its coarse class
meets the old image but its fine class does not. -/
theorem not_mem_range_kappa_iff_missing
    (p : T.PullbackApex) :
    p ∉ Set.range T.kappa ↔
      T.PullbackCoarseClassMeetsOld p ∧
        ¬ T.PullbackFineClassMeetsOld p := by
  constructor
  · intro hnot
    exact
      ⟨T.pullback_coarseClassMeetsOld p,
        fun hfine =>
          hnot
            ((T.mem_range_kappa_iff_fineClassMeetsOld p).2
              hfine)⟩
  · rintro ⟨_, hnotFine⟩ hin
    exact
      hnotFine
        ((T.mem_range_kappa_iff_fineClassMeetsOld p).1
          hin)

/-- The pullback roster projects to precisely the fine-class roster `Ω`. -/
theorem mem_missingThreads_iff_fst_mem_missingFineRoster
    (p : T.PullbackApex) :
    p ∈ T.MissingThreads ↔
      p.1.1 ∈ T.MissingFineRoster :=
  Iff.rfl

/-- Nontrivial roster characterization followed by the exact complement
identity. -/
theorem missingThreads_eq_compl_range :
    T.MissingThreads =
      (Set.range T.kappa)ᶜ := by
  apply Set.ext
  intro p
  exact
    (T.not_mem_range_kappa_iff_missing p).symm

/-- Directly realized and missing formal threads are disjoint. -/
theorem range_disjoint_missingThreads :
    Disjoint (Set.range T.kappa) T.MissingThreads := by
  apply Set.disjoint_left.2
  intro p hrange hmissing
  exact
    ((T.not_mem_range_kappa_iff_missing p).2 hmissing)
      hrange

/-- Every formal compatible thread is either directly realized or appears in
the exact missing roster. -/
theorem range_union_missingThreads :
    Set.range T.kappa ∪ T.MissingThreads =
      Set.univ := by
  classical
  apply Set.ext
  intro p
  constructor
  · intro _
    trivial
  · intro _
    by_cases hrange : p ∈ Set.range T.kappa
    · exact Or.inl hrange
    · exact
        Or.inr
          ((T.not_mem_range_kappa_iff_missing p).1
            hrange)

/-- The missing roster is empty exactly when the comparator is surjective. -/
theorem missingThreads_eq_empty_iff_kappa_surjective :
    T.MissingThreads = ∅ ↔
      Function.Surjective T.kappa := by
  constructor
  · intro hempty p
    by_contra hnot
    have hmissing : p ∈ T.MissingThreads :=
      (T.not_mem_range_kappa_iff_missing p).1 hnot
    rw [hempty] at hmissing
    exact hmissing
  · intro hsurjective
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hmissing
    exact
      ((T.not_mem_range_kappa_iff_missing p).2 hmissing)
        (hsurjective p)

/-- Empty exact roster, comparator exactness, and saturation equality are the
same condition. -/
theorem missingThreads_eq_empty_iff_saturation_eq :
    T.MissingThreads = ∅ ↔
      SetoidSaturation T.coarse T.OldImage =
        SetoidSaturation T.fine T.OldImage :=
  T.missingThreads_eq_empty_iff_kappa_surjective.trans
    T.kappa_surjective_iff_saturation_eq

/-! ## Cartesian exactness and the finite defect count -/

/-- The formed comparison square is cartesian exactly when its canonical
map into the ordinary pullback is bijective. -/
def Cartesian : Prop :=
  Function.Bijective T.kappa

theorem cartesian_iff_kappa_bijective :
    T.Cartesian ↔ Function.Bijective T.kappa :=
  Iff.rfl

/-- Automatic injectivity reduces cartesianness to comparator
surjectivity. -/
theorem cartesian_iff_kappa_surjective :
    T.Cartesian ↔ Function.Surjective T.kappa := by
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨T.kappa_injective, h⟩

/-- Cartesian exactness is the pointwise thread-lifting law. -/
theorem cartesian_iff_threadLift :
    T.Cartesian ↔ T.ThreadLift :=
  T.cartesian_iff_kappa_surjective.trans
    T.kappa_surjective_iff_threadLift

/-- Cartesian exactness is the vanishing of the exact missing roster. -/
theorem cartesian_iff_missingThreads_empty :
    T.Cartesian ↔ T.MissingThreads = ∅ :=
  T.cartesian_iff_kappa_surjective.trans
    T.missingThreads_eq_empty_iff_kappa_surjective.symm

/-- Cartesian exactness is the realized saturation equality. -/
theorem cartesian_iff_saturation_eq :
    T.Cartesian ↔
      SetoidSaturation T.coarse T.OldImage =
        SetoidSaturation T.fine T.OldImage :=
  T.kappa_bijective_iff_saturation_eq

/-- For finite direct and pullback apexes, the exact defect cardinality is
the pullback cardinality minus the directly realized cardinality.

This is derived from the proved complement identity and injectivity of
`κ`; no finite plant is enumerated. -/
theorem finite_missingThreads_cardinality
    [Finite T.PullbackApex]
    [Finite T.DirectApex] :
    T.MissingThreads.ncard =
      Nat.card T.PullbackApex -
        Nat.card T.DirectApex := by
  rw [T.missingThreads_eq_compl_range]
  rw [Set.ncard_compl]
  rw [Set.ncard_range_of_injective T.kappa_injective]

end ThreadComparison

end VerificationKernel.Mechanics.Transport
