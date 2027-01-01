import VerificationKernel.Mechanics.Core.FutureCongruence
import Mathlib.Logic.Equiv.Defs

/-!
# Effective crystallization and its universal property

The complete-future relation is quotiented directly, without selecting
representatives.  Observations and typed totalized evaluators descend through
the quotient.  The resulting system is the reflector into future-separated
systems and the terminal/coarsest effective deterministic quotient of a fixed
source.  The quotient itself carries an injective map to the complete-signature
space whose range is exactly the realized point range, giving the choice-free
regular-image comparison.

No claim here concerns shortest coordinates, shortest formulas, basis size,
maximal traces, or carrier-changing coverage.
-/

universe uSemantic uState

namespace VerificationKernel.Mechanics.Core
namespace DeterministicSystem

variable
    {D : OutcomeDoctrine.{uSemantic}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}

/-! ## The complete-future effective quotient -/

/-- The setoid whose classes are complete deterministic futures. -/
def futureSetoid
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    Setoid (X.State c) where
  r := FutureEquivalent X c
  iseqv := {
    refl := futureEquivalent_refl c
    symm := fun h => futureEquivalent_symm h
    trans := fun hxy hyz => futureEquivalent_trans hxy hyz
  }

/-- The crystallized state carrier `Q_G,c = X_c / E_G,c`. -/
def CrystalState
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    Type uState :=
  Quotient (futureSetoid X c)

/-- Canonical effective-quotient projection. -/
def crystalQuotient
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    X.State c → CrystalState X c :=
  Quotient.mk (futureSetoid X c)

theorem crystalQuotient_surjective
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    Function.Surjective (crystalQuotient X c) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨x, rfl⟩

/-- Effectiveness: two source states have the same quotient class exactly
when they have the same complete finite future. -/
theorem crystalQuotient_eq_iff
    (X : DeterministicSystem D G O)
    (c : D.Color)
    (x y : X.State c) :
    crystalQuotient X c x = crystalQuotient X c y ↔
      FutureEquivalent X c x y := by
  constructor
  · exact Quotient.exact
  · intro hxy
    change
      Quotient.mk (futureSetoid X c) x =
        Quotient.mk (futureSetoid X c) y
    exact Quotient.sound hxy

/-- Distinguished observations descended through complete-future classes. -/
def crystalObserve
    (X : DeterministicSystem D G O)
    {c : D.Color}
    (i : O.Name c) :
    CrystalState X c → O.Value i :=
  Quotient.lift
    (X.observe i)
    (fun _ _ hxy => hxy 0 i)

@[simp] theorem crystalObserve_mk
    (X : DeterministicSystem D G O)
    {c : D.Color}
    (i : O.Name c)
    (x : X.State c) :
    crystalObserve X i (crystalQuotient X c x) = X.observe i x :=
  rfl

/-- A primitive evaluator descended through complete-future classes.  The
fixed-point theorem supplies exactly the constructor-indexed congruence needed
by `Quotient.lift`. -/
def crystalEvaluate
    (X : DeterministicSystem D G O)
    {c : D.Color}
    (a : G.Generator c) :
    CrystalState X c → D.Outcome (CrystalState X) a.1 :=
  Quotient.lift
    (fun x =>
      OutcomeDoctrine.Outcome.map
        (crystalQuotient X)
        (X.evaluate a x))
    (fun x y hxy => by
      apply
        (OutcomeDoctrine.Outcome.rel_kernel_iff_map_eq
          (crystalQuotient X)
          (X.evaluate a x)
          (X.evaluate a y)).1
      exact OutcomeDoctrine.Outcome.Rel.mono
        (fun d u v huv => Quotient.sound huv)
        (futureEquivalent_sound.stable a hxy))

@[simp] theorem crystalEvaluate_mk
    (X : DeterministicSystem D G O)
    {c : D.Color}
    (a : G.Generator c)
    (x : X.State c) :
    crystalEvaluate X a (crystalQuotient X c x) =
      OutcomeDoctrine.Outcome.map
        (crystalQuotient X)
        (X.evaluate a x) :=
  rfl

/-- The deterministic system carried by the effective future quotient. -/
def crystalSystem
    (X : DeterministicSystem D G O) :
    DeterministicSystem D G O where
  State := CrystalState X
  observe := crystalObserve X
  evaluate := crystalEvaluate X

/-- The quotient projection is a typed deterministic-system morphism. -/
def crystalProjection
    (X : DeterministicSystem D G O) :
    Hom X (crystalSystem X) where
  toState := crystalQuotient X
  observe_naturality := by
    intro c i x
    rfl
  evaluate_naturality := by
    intro c a x
    rfl

/-! ## Morphisms preserve finite and complete futures -/

/-- Every deterministic-system morphism preserves every finite-horizon
signature exactly. -/
theorem depthSignature_naturality
    {X Y : DeterministicSystem D G O}
    (f : Hom X Y)
    (n : Nat)
    (c : D.Color)
    (x : X.State c) :
    depthSignature Y n c (f.toState c x) =
      depthSignature X n c x := by
  induction n generalizing c with
  | zero =>
      funext i
      exact f.observe_naturality i x
  | succ n ih =>
      change
        (presentSignature Y (f.toState c x),
          fun a =>
            OutcomeDoctrine.Outcome.map
              (depthSignature Y n)
              (Y.evaluate a (f.toState c x))) =
          (presentSignature X x,
            fun a =>
              OutcomeDoctrine.Outcome.map
                (depthSignature X n)
                (X.evaluate a x))
      apply Prod.ext
      · change
          presentSignature Y (f.toState c x) =
            presentSignature X x
        funext i
        exact f.observe_naturality i x
      · change
          (fun a =>
            OutcomeDoctrine.Outcome.map
              (depthSignature Y n)
              (Y.evaluate a (f.toState c x))) =
            (fun a =>
              OutcomeDoctrine.Outcome.map
                (depthSignature X n)
                (X.evaluate a x))
        funext a
        rw [← f.evaluate_naturality a x]
        rw [OutcomeDoctrine.Outcome.map_comp]
        cases h : X.evaluate a x with
        | live tag label next =>
            simp only [OutcomeDoctrine.Outcome.map_live]
            rw [ih]
        | nonlive tag payload =>
            simp only [OutcomeDoctrine.Outcome.map_nonlive]
        | excluded witness =>
            simp only [OutcomeDoctrine.Outcome.map_excluded]

/-- Every deterministic-system morphism preserves the packaged complete
finite-future signature. -/
theorem completeSignature_naturality
    {X Y : DeterministicSystem D G O}
    (f : Hom X Y)
    (c : D.Color)
    (x : X.State c) :
    completeSignature Y c (f.toState c x) =
      completeSignature X c x := by
  funext n
  exact depthSignature_naturality f n c x

/-- System morphisms preserve complete-future equivalence. -/
theorem Hom.preservesFutureEquivalent
    {X Y : DeterministicSystem D G O}
    (f : Hom X Y)
    {c : D.Color}
    {x y : X.State c}
    (hxy : FutureEquivalent X c x y) :
    FutureEquivalent Y c (f.toState c x) (f.toState c y) := by
  apply (futureEquivalent_iff_completeSignature_eq _ _ _).2
  rw [completeSignature_naturality f, completeSignature_naturality f]
  exact (futureEquivalent_iff_completeSignature_eq _ _ _).1 hxy

/-! ## The crystallization reflector -/

/-- A system is future separated when equality is its complete-future
congruence at every color. -/
def FutureSeparated
    (Y : DeterministicSystem D G O) : Prop :=
  ∀ c (y y' : Y.State c), FutureEquivalent Y c y y' → y = y'

/-- The effective future quotient is itself future separated. -/
theorem crystalSystem_futureSeparated
    (X : DeterministicSystem D G O) :
    FutureSeparated (crystalSystem X) := by
  intro c q q' hqq'
  revert hqq'
  refine Quotient.inductionOn q ?_
  intro x
  refine Quotient.inductionOn q' ?_
  intro y hqq'
  apply Quotient.sound
  apply (futureEquivalent_iff_completeSignature_eq c x y).2
  rw [← completeSignature_naturality (crystalProjection X) c x]
  rw [← completeSignature_naturality (crystalProjection X) c y]
  exact
    (futureEquivalent_iff_completeSignature_eq
      (X := crystalSystem X)
      c
      (crystalQuotient X c x)
      (crystalQuotient X c y)).1 hqq'

/-- Crystallization acts on a system morphism by `[x] ↦ [f x]`. -/
def crystallizeHom
    {X Y : DeterministicSystem D G O}
    (f : Hom X Y) :
    Hom (crystalSystem X) (crystalSystem Y) where
  toState := fun c =>
    Quotient.lift
      (fun x => crystalQuotient Y c (f.toState c x))
      (fun x y hxy =>
        Quotient.sound (f.preservesFutureEquivalent hxy))
  observe_naturality := by
    intro c i q
    refine Quotient.inductionOn q ?_
    intro x
    exact f.observe_naturality i x
  evaluate_naturality := by
    intro c a q
    refine Quotient.inductionOn q ?_
    intro x
    change
      OutcomeDoctrine.Outcome.map
          (fun d q =>
            Quotient.lift
              (fun u => crystalQuotient Y d (f.toState d u))
              (fun u v huv =>
                Quotient.sound (f.preservesFutureEquivalent huv))
              q)
          (OutcomeDoctrine.Outcome.map
            (crystalQuotient X)
            (X.evaluate a x)) =
        OutcomeDoctrine.Outcome.map
          (crystalQuotient Y)
          (Y.evaluate a (f.toState c x))
    rw [← f.evaluate_naturality a x]
    rw [OutcomeDoctrine.Outcome.map_comp]
    cases X.evaluate a x <;> rfl

@[simp] theorem crystallizeHom_mk
    {X Y : DeterministicSystem D G O}
    (f : Hom X Y)
    (c : D.Color)
    (x : X.State c) :
    (crystallizeHom f).toState c (crystalQuotient X c x) =
      crystalQuotient Y c (f.toState c x) :=
  rfl

/-- Crystallization preserves identity morphisms. -/
theorem crystallizeHom_id
    (X : DeterministicSystem D G O) :
    crystallizeHom (Hom.id X) =
      Hom.id (crystalSystem X) := by
  apply Hom.ext
  intro c q
  refine Quotient.inductionOn q ?_
  intro x
  rfl

/-- Crystallization preserves composition propositionally. -/
theorem crystallizeHom_comp
    {X Y Z : DeterministicSystem D G O}
    (g : Hom Y Z)
    (f : Hom X Y) :
    crystallizeHom (Hom.comp g f) =
      Hom.comp (crystallizeHom g) (crystallizeHom f) := by
  apply Hom.ext
  intro c q
  refine Quotient.inductionOn q ?_
  intro x
  rfl

/-- The quotient projections form the unit naturality square. -/
theorem crystallizeHom_projection_naturality
    {X Y : DeterministicSystem D G O}
    (f : Hom X Y) :
    Hom.comp (crystallizeHom f) (crystalProjection X) =
      Hom.comp (crystalProjection Y) f := by
  apply Hom.ext
  intro c x
  rfl

/-- Direct factorization of a morphism into a future-separated system. -/
def reflectionFactor
    {X Y : DeterministicSystem D G O}
    (f : Hom X Y)
    (hY : FutureSeparated Y) :
    Hom (crystalSystem X) Y where
  toState := fun c =>
    Quotient.lift
      (f.toState c)
      (fun x y hxy => hY c _ _ (f.preservesFutureEquivalent hxy))
  observe_naturality := by
    intro c i q
    refine Quotient.inductionOn q ?_
    intro x
    exact f.observe_naturality i x
  evaluate_naturality := by
    intro c a q
    refine Quotient.inductionOn q ?_
    intro x
    change
      OutcomeDoctrine.Outcome.map
          (fun d q =>
            Quotient.lift
              (f.toState d)
              (fun u v huv =>
                hY d _ _ (f.preservesFutureEquivalent huv))
              q)
          (OutcomeDoctrine.Outcome.map
            (crystalQuotient X)
            (X.evaluate a x)) =
        Y.evaluate a (f.toState c x)
    rw [← f.evaluate_naturality a x]
    cases X.evaluate a x <;> rfl

/-- The reflector factor composes with the quotient projection to recover the
original morphism. -/
theorem reflectionFactor_comp_projection
    {X Y : DeterministicSystem D G O}
    (f : Hom X Y)
    (hY : FutureSeparated Y) :
    Hom.comp (reflectionFactor f hY) (crystalProjection X) = f := by
  apply Hom.ext
  intro c x
  rfl

/-- The reflector factor is the unique system morphism with the displayed
factorization equation. -/
theorem reflectionFactor_unique
    {X Y : DeterministicSystem D G O}
    (f : Hom X Y)
    (hY : FutureSeparated Y)
    (g : Hom (crystalSystem X) Y)
    (hg : Hom.comp g (crystalProjection X) = f) :
    g = reflectionFactor f hY := by
  apply Hom.ext
  intro c q
  refine Quotient.inductionOn q ?_
  intro x
  have hx := congrArg
    (fun k : Hom X Y => k.toState c x)
    hg
  exact hx

/-- Hom-set universal property expressing
`crystallization ⊣ inclusion(future-separated)`. -/
theorem crystal_reflector_universal
    {X Y : DeterministicSystem D G O}
    (hY : FutureSeparated Y)
    (f : Hom X Y) :
    ∃ g : Hom (crystalSystem X) Y,
      Hom.comp g (crystalProjection X) = f ∧
      ∀ g' : Hom (crystalSystem X) Y,
        Hom.comp g' (crystalProjection X) = f → g' = g := by
  refine ⟨reflectionFactor f hY,
    reflectionFactor_comp_projection f hY, ?_⟩
  intro g hg
  exact reflectionFactor_unique f hY g hg

/-! ## The choice-free realized-image factor -/

/-- Injective image leg from the crystallized quotient into the ambient
complete-signature carrier. -/
def crystalSignatureInclusion
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    CrystalState X c → CompleteFiniteFuture D G O c :=
  Quotient.lift
    (completeSignature X c)
    (fun x y hxy =>
      (futureEquivalent_iff_completeSignature_eq c x y).1 hxy)

/-- The original complete signature is the image leg after the effective
quotient projection. -/
@[simp] theorem crystalSignature_factorization
    (X : DeterministicSystem D G O)
    (c : D.Color)
    (x : X.State c) :
    crystalSignatureInclusion X c (crystalQuotient X c x) =
      completeSignature X c x :=
  rfl

/-- The image leg is injective.  Together with quotient surjectivity and the
factorization equation, this is the regular epi-mono image factorization of
the complete future map. -/
theorem crystalSignatureInclusion_injective
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    Function.Injective (crystalSignatureInclusion X c) := by
  intro q q' h
  revert h
  refine Quotient.inductionOn q ?_
  intro x
  refine Quotient.inductionOn q' ?_
  intro y hxy
  apply Quotient.sound
  exact
    (futureEquivalent_iff_completeSignature_eq c x y).2 hxy

/-- The regular image factor has exactly the literal realized point range of
the complete signature.  This states image equality propositionally and
introduces neither a range-subtype inverse nor a representative choice. -/
theorem crystalSignatureInclusion_range_iff
    (X : DeterministicSystem D G O)
    (c : D.Color)
    (s : CompleteFiniteFuture D G O c) :
    (∃ q : CrystalState X c,
      crystalSignatureInclusion X c q = s) ↔
      ∃ x : X.State c, completeSignature X c x = s := by
  constructor
  · intro h
    rcases h with ⟨q, hq⟩
    revert hq
    refine Quotient.inductionOn q ?_
    intro x hx
    exact ⟨x, hx⟩
  · intro h
    rcases h with ⟨x, hx⟩
    exact ⟨crystalQuotient X c x, hx⟩

/-! ## The exact realized range and its canonical quotient comparison -/

/-- The literal realized complete-signature range.  Its membership proof is
proposition-valued: the carrier retains a signature, not a selected source
representative. -/
def RealizedCompleteSignature
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    Type uSemantic :=
  {s : CompleteFiniteFuture D G O c //
    ∃ x : X.State c, completeSignature X c x = s}

/-- Inclusion of the literal realized range into the ambient complete-signature
carrier. -/
def realizedSignatureInclusion
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    RealizedCompleteSignature X c → CompleteFiniteFuture D G O c :=
  Subtype.val

/-- Canonical corestriction of the complete-signature map to its exact realized
range. -/
def completeSignatureCorestriction
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    X.State c → RealizedCompleteSignature X c :=
  fun x => ⟨completeSignature X c x, ⟨x, rfl⟩⟩

@[simp] theorem realizedSignature_factorization
    (X : DeterministicSystem D G O)
    (c : D.Color)
    (x : X.State c) :
    realizedSignatureInclusion X c
        (completeSignatureCorestriction X c x) =
      completeSignature X c x :=
  rfl

/-- Canonical forward map from the effective quotient into the exact realized
complete-signature range.  Its range witness follows from the already-proved
regular image equality and chooses no representative. -/
def crystalToRealizedSignature
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    CrystalState X c → RealizedCompleteSignature X c :=
  fun q =>
    ⟨crystalSignatureInclusion X c q,
      (crystalSignatureInclusion_range_iff X c _).1 ⟨q, rfl⟩⟩

@[simp] theorem crystalToRealizedSignature_val
    (X : DeterministicSystem D G O)
    (c : D.Color)
    (q : CrystalState X c) :
    realizedSignatureInclusion X c
        (crystalToRealizedSignature X c q) =
      crystalSignatureInclusion X c q :=
  rfl

/-- The quotient-to-range comparison factors the original complete-signature
map through the quotient projection and the literal range corestriction. -/
@[simp] theorem crystalToRealizedSignature_factorization
    (X : DeterministicSystem D G O)
    (c : D.Color)
    (x : X.State c) :
    crystalToRealizedSignature X c (crystalQuotient X c x) =
      completeSignatureCorestriction X c x := by
  apply Subtype.ext
  exact crystalSignature_factorization X c x

/-- The canonical quotient-to-realized-range map is injective. -/
theorem crystalToRealizedSignature_injective
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    Function.Injective (crystalToRealizedSignature X c) := by
  intro q q' hqq'
  apply crystalSignatureInclusion_injective X c
  exact congrArg Subtype.val hqq'

/-- The canonical quotient-to-realized-range map is surjective.  This proof
uses the range witness only inside a proposition and constructs its quotient
class; it defines no representative selector. -/
theorem crystalToRealizedSignature_surjective
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    Function.Surjective (crystalToRealizedSignature X c) := by
  intro s
  rcases s.property with ⟨x, hx⟩
  refine ⟨crystalQuotient X c x, ?_⟩
  apply Subtype.ext
  exact (crystalSignature_factorization X c x).trans hx

/-- The canonical quotient-to-realized-range map is bijective. -/
theorem crystalToRealizedSignature_bijective
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    Function.Bijective (crystalToRealizedSignature X c) :=
  ⟨crystalToRealizedSignature_injective X c,
    crystalToRealizedSignature_surjective X c⟩

/-- The isolated equivalence packaging of the canonical bijection.

`Equiv.ofBijective` obtains an inverse from proposition-valued surjectivity.
Thus this definition invokes unique-choice packaging at the quotient-class
level.  It never selects a representative in `X`; the forward map, its
bijectivity, the exact range theorem, and the quotient factorization above are
constructive. -/
noncomputable def crystalSignatureEquiv
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    CrystalState X c ≃ RealizedCompleteSignature X c :=
  Equiv.ofBijective
    (crystalToRealizedSignature X c)
    (crystalToRealizedSignature_bijective X c)

@[simp] theorem crystalSignatureEquiv_apply
    (X : DeterministicSystem D G O)
    (c : D.Color)
    (q : CrystalState X c) :
    crystalSignatureEquiv X c q =
      crystalToRealizedSignature X c q :=
  rfl

/-- Explicit backward map from an exact realized signature to its unique
effective future class.  The only choice involved is the isolated inverse
packaging described at `crystalSignatureEquiv`; no source representative is
returned or retained. -/
noncomputable def realizedSignatureToCrystal
    (X : DeterministicSystem D G O)
    (c : D.Color) :
    RealizedCompleteSignature X c → CrystalState X c :=
  (crystalSignatureEquiv X c).symm

@[simp] theorem realizedSignatureToCrystal_forward
    (X : DeterministicSystem D G O)
    (c : D.Color)
    (q : CrystalState X c) :
    realizedSignatureToCrystal X c
        (crystalToRealizedSignature X c q) =
      q :=
  (crystalSignatureEquiv X c).symm_apply_apply q

@[simp] theorem crystalToRealizedSignature_backward
    (X : DeterministicSystem D G O)
    (c : D.Color)
    (s : RealizedCompleteSignature X c) :
    crystalToRealizedSignature X c
        (realizedSignatureToCrystal X c s) =
      s :=
  (crystalSignatureEquiv X c).apply_symm_apply s

/-- The quotient-to-range map is the unique map satisfying the canonical
factorization through every source state. -/
theorem crystalToRealizedSignature_unique
    (X : DeterministicSystem D G O)
    (c : D.Color)
    (f : CrystalState X c → RealizedCompleteSignature X c)
    (hf :
      ∀ x : X.State c,
        f (crystalQuotient X c x) =
          completeSignatureCorestriction X c x) :
    f = crystalToRealizedSignature X c := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  change
    f (crystalQuotient X c x) =
      crystalToRealizedSignature X c (crystalQuotient X c x)
  rw [hf x, crystalToRealizedSignature_factorization]

/-! ## Terminality among effective deterministic quotients -/

/-- Universal quotient data for one color-indexed map.  This packages exactly
the effective-quotient elimination rule; no section and no representatives
are included. -/
structure EffectiveQuotientMap
    (Source Target : D.Color → Type uState)
    (q : (c : D.Color) → Source c → Target c) where
  surjective : ∀ c, Function.Surjective (q c)
  descend :
    ∀ (P : D.Color → Type uState)
      (f : (c : D.Color) → Source c → P c),
      (∀ c x y, q c x = q c y → f c x = f c y) →
        (c : D.Color) → Target c → P c
  descend_comp :
    ∀ (P : D.Color → Type uState)
      (f : (c : D.Color) → Source c → P c)
      (h : ∀ c x y, q c x = q c y → f c x = f c y)
      (c : D.Color)
      (x : Source c),
      descend P f h c (q c x) = f c x

/-- The canonical complete-future projection carries the effective quotient
universal rule. -/
def crystalEffectiveQuotient
    (X : DeterministicSystem D G O) :
    EffectiveQuotientMap X.State (CrystalState X) (crystalQuotient X) where
  surjective := crystalQuotient_surjective X
  descend := fun P f h c =>
    Quotient.lift
      (f c)
      (fun x y hxy =>
        h c x y (Quotient.sound hxy))
  descend_comp := by
    intro P f h c x
    rfl

/-- An object of the deterministic realized-quotient category over fixed
`X`: an effective quotient whose projection is a system morphism. -/
structure DeterministicRealizedQuotient
    (X : DeterministicSystem D G O) where
  target : DeterministicSystem D G O
  projection : Hom X target
  effective :
    EffectiveQuotientMap
      X.State target.State projection.toState

/-- The crystallized projection as an object of the effective deterministic
realized-quotient category. -/
def crystalRealizedQuotient
    (X : DeterministicSystem D G O) :
    DeterministicRealizedQuotient X where
  target := crystalSystem X
  projection := crystalProjection X
  effective := crystalEffectiveQuotient X

/-- The kernel of every deterministic-system morphism is a sound typed future
congruence. -/
theorem homKernel_sound
    {X Y : DeterministicSystem D G O}
    (f : Hom X Y) :
    IsSoundFutureCongruence X
      (fun c x y => f.toState c x = f.toState c y) where
  refl := by
    intro c x
    rfl
  symm := by
    intro c x y h
    exact h.symm
  trans := by
    intro c x y z hxy hyz
    exact hxy.trans hyz
  stable := by
    intro c a x y hxy
    apply
      (OutcomeDoctrine.Outcome.rel_kernel_iff_map_eq
        f.toState
        (X.evaluate a x)
        (X.evaluate a y)).2
    rw [f.evaluate_naturality, f.evaluate_naturality, hxy]
  observes := by
    intro c x y hxy i
    rw [← f.observe_naturality i x]
    rw [← f.observe_naturality i y]
    exact congrArg (Y.observe i) hxy

/-- Every deterministic quotient kernel lies inside complete-future
equivalence. -/
theorem realizedQuotient_kernel_le_future
    {X : DeterministicSystem D G O}
    (Z : DeterministicRealizedQuotient X) :
    ∀ c x y,
      Z.projection.toState c x = Z.projection.toState c y →
        FutureEquivalent X c x y :=
  soundCongruence_le_futureEquivalent (homKernel_sound Z.projection)

/-- Underlying state map of the terminal factor.  Naming it keeps the
effective-quotient computation rule visible without unfolding the whole
system morphism. -/
def realizedQuotientTerminalState
    {X : DeterministicSystem D G O}
    (Z : DeterministicRealizedQuotient X) :
    (c : D.Color) → Z.target.State c → CrystalState X c :=
  Z.effective.descend
    (CrystalState X)
    (crystalQuotient X)
    (fun c x y hxy => by
      change
        Quotient.mk (futureSetoid X c) x =
          Quotient.mk (futureSetoid X c) y
      exact Quotient.sound
        (realizedQuotient_kernel_le_future Z c x y hxy))

@[simp] theorem realizedQuotientTerminalState_projection
    {X : DeterministicSystem D G O}
    (Z : DeterministicRealizedQuotient X)
    (c : D.Color)
    (x : X.State c) :
    realizedQuotientTerminalState Z c
        (Z.projection.toState c x) =
      crystalQuotient X c x :=
  Z.effective.descend_comp _ _ _ c x

/-- Canonical factor from any effective deterministic quotient to the
complete-future quotient. -/
def realizedQuotientTerminalFactor
    {X : DeterministicSystem D G O}
    (Z : DeterministicRealizedQuotient X) :
    Hom Z.target (crystalSystem X) where
  toState := realizedQuotientTerminalState Z
  observe_naturality := by
    intro c i z
    rcases Z.effective.surjective c z with ⟨x, rfl⟩
    rw [realizedQuotientTerminalState_projection]
    exact (Z.projection.observe_naturality i x).symm
  evaluate_naturality := by
    intro c a z
    rcases Z.effective.surjective c z with ⟨x, rfl⟩
    change
      OutcomeDoctrine.Outcome.map
          (realizedQuotientTerminalState Z)
          (Z.target.evaluate a (Z.projection.toState c x)) =
        crystalEvaluate X a
          (realizedQuotientTerminalState Z c
            (Z.projection.toState c x))
    rw [realizedQuotientTerminalState_projection]
    rw [crystalEvaluate_mk]
    rw [← Z.projection.evaluate_naturality a x]
    cases h : X.evaluate a x with
    | live tag label next =>
        simp only [OutcomeDoctrine.Outcome.map_live]
        rw [realizedQuotientTerminalState_projection]
    | nonlive tag payload =>
        rfl
    | excluded witness =>
        rfl

/-- The terminal factor commutes over the fixed source. -/
theorem realizedQuotientTerminalFactor_comp
    {X : DeterministicSystem D G O}
    (Z : DeterministicRealizedQuotient X) :
    Hom.comp
      (realizedQuotientTerminalFactor Z)
      Z.projection =
        crystalProjection X := by
  apply Hom.ext
  intro c x
  exact Z.effective.descend_comp _ _ _ c x

/-- Uniqueness of the factor follows from quotient surjectivity, not from a
chosen section. -/
theorem realizedQuotientTerminalFactor_unique
    {X : DeterministicSystem D G O}
    (Z : DeterministicRealizedQuotient X)
    (h : Hom Z.target (crystalSystem X))
    (hh :
      Hom.comp h Z.projection =
        crystalProjection X) :
    h = realizedQuotientTerminalFactor Z := by
  apply Hom.ext
  intro c z
  rcases Z.effective.surjective c z with ⟨x, rfl⟩
  have hx := congrArg
    (fun k : Hom X (crystalSystem X) => k.toState c x)
    hh
  exact hx.trans
    (realizedQuotientTerminalState_projection Z c x).symm

/-- Terminal/coarsest deterministic-quotient theorem.  This universal
property, not presentation length, is the exact minimal-state claim. -/
theorem crystal_terminal_effective_quotient
    {X : DeterministicSystem D G O}
    (Z : DeterministicRealizedQuotient X) :
    ∃ h : Hom Z.target (crystalSystem X),
      Hom.comp h Z.projection = crystalProjection X ∧
      ∀ h' : Hom Z.target (crystalSystem X),
        Hom.comp h' Z.projection = crystalProjection X → h' = h := by
  refine ⟨realizedQuotientTerminalFactor Z,
    realizedQuotientTerminalFactor_comp Z, ?_⟩
  intro h hh
  exact realizedQuotientTerminalFactor_unique Z h hh

end DeterministicSystem
end VerificationKernel.Mechanics.Core
