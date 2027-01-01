import VerificationKernel.Mechanics.Topology.CompleteBoundedFutureLaw.CompactDeterministicEnvelope

/-!
# Complete Bounded Future Law — UniversalRepresentationProperty

Competing compact deterministic representations, isometric uniform extension of
the completed future algebra, and the terminal/coarsest universal property.
-/

noncomputable section

open Function Set Topology

universe uC uX uG uO uL

namespace VerificationKernel.Mechanics.Topology
namespace CompleteBoundedFutureLaw

variable (G : TotalTypedGrammar) (O : BoundedRealOutputs G)

/-! ## Competing compact deterministic representations -/

/-- A compact deterministic representation supplies only selected outputs
and primitive operations, not the completed future algebra. -/
structure CompactDeterministicRepresentation (L : G.Color → Type uL)
    [∀ c, TopologicalSpace (L c)] [∀ c, CompactSpace (L c)] [∀ c, T2Space (L c)] where
  eta : (c : G.Color) → G.State c → L c
  dense_eta : ∀ c, DenseRange (eta c)
  outputExtension : {c : G.Color} → O.Output c → L c → ℝ
  continuous_outputExtension : ∀ {c : G.Color} (o : O.Output c), Continuous (outputExtension o)
  outputExtension_eta : ∀ {c : G.Color} (o : O.Output c) (x : G.State c),
    outputExtension o (eta c x) = O.eval o x
  generatorExtension : {c d : G.Color} → G.Generator c d → L c → L d
  continuous_generatorExtension :
    ∀ {c d : G.Color} (a : G.Generator c d), Continuous (generatorExtension a)
  generatorExtension_eta : ∀ {c d : G.Color} (a : G.Generator c d) (x : G.State c),
    generatorExtension a (eta c x) = eta d (G.step a x)

variable {L : G.Color → Type uL}
  [∀ c, TopologicalSpace (L c)] [∀ c, CompactSpace (L c)] [∀ c, T2Space (L c)]
  (R : CompactDeterministicRepresentation G O L)

/-- The competitor's extension of a legal word. -/
def representationWordMap {c d : G.Color} : Word G c d → L c → L d
  | .nil _ => id
  | .cons a w => representationWordMap w ∘ R.generatorExtension a

theorem continuous_representationWordMap {c d : G.Color} (w : Word G c d) :
    Continuous (representationWordMap G O R w) := by
  induction w with
  | nil => exact continuous_id
  | cons a _ ih => exact ih.comp (R.continuous_generatorExtension a)

@[simp] theorem representationWordMap_eta {c d : G.Color} (w : Word G c d) (x : G.State c) :
    representationWordMap G O R w (R.eta c x) = R.eta d (Word.eval w x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change representationWordMap G O R w (R.generatorExtension a (R.eta _ x)) =
      R.eta _ (Word.eval w (G.step a x))
    rw [R.generatorExtension_eta, ih]

/-- Recursive continuous extension of a future polynomial on a competitor. -/
def polynomialExtension {c : G.Color} :
    FuturePolynomial G O c → BoundedContinuousFunction (L c) ℝ
  | .constant r => algebraMap ℝ _ r
  | .atom a =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun l => R.outputExtension a.output (representationWordMap G O R a.word l),
       (R.continuous_outputExtension a.output).comp
         (continuous_representationWordMap G O R a.word)⟩
  | .add p q => polynomialExtension p + polynomialExtension q
  | .mul p q => polynomialExtension p * polynomialExtension q

@[simp] theorem polynomialExtension_eta {c : G.Color}
    (p : FuturePolynomial G O c) (x : G.State c) :
    polynomialExtension G O R p (R.eta c x) = FuturePolynomial.eval G O p (discretize x) := by
  induction p with
  | constant _ => rfl
  | atom a =>
    change R.outputExtension a.output (representationWordMap G O R a.word (R.eta c x)) =
      O.eval a.output (Word.eval a.word x)
    rw [representationWordMap_eta, R.outputExtension_eta]
  | add _ _ hp hq => exact congrArg₂ (· + ·) hp hq
  | mul _ _ hp hq => exact congrArg₂ (· * ·) hp hq

/-- A chosen polynomial representative of one raw future-algebra element. -/
def rawRepresentative {c : G.Color} (f : rawFutureAlgebra G O c) : FuturePolynomial G O c :=
  Classical.choose (rawFutureAlgebra_has_polynomial G O f.2)

theorem rawRepresentative_spec {c : G.Color} (f : rawFutureAlgebra G O c) :
    FuturePolynomial.eval G O (rawRepresentative G O f) = f.1 :=
  Classical.choose_spec (rawFutureAlgebra_has_polynomial G O f.2)

/-- Extension of the raw algebra.  Its apparent representative choice is
removed by density in the lemmas below. -/
def rawAlgebraExtension {c : G.Color} (f : rawFutureAlgebra G O c) :
    BoundedContinuousFunction (L c) ℝ :=
  polynomialExtension G O R (rawRepresentative G O f)

@[simp] theorem rawAlgebraExtension_eta {c : G.Color}
    (f : rawFutureAlgebra G O c) (x : G.State c) :
    rawAlgebraExtension G O R f (R.eta c x) = f.1 (discretize x) := by
  rw [rawAlgebraExtension, polynomialExtension_eta]
  exact congrArg (fun h : BoundedContinuousFunction (WithDiscreteTopology (G.State c)) ℝ =>
    h (discretize x)) (rawRepresentative_spec G O f)

/-- Restriction of bounded continuous functions along a dense raw carrier.
The source of `eta` is made discrete explicitly. -/
def denseRestriction {X : Type uX} {M : Type uL} [TopologicalSpace M] (eta : X → M) :
    (BoundedContinuousFunction M ℝ) →ₐ[ℝ]
      BoundedContinuousFunction (WithDiscreteTopology X) ℝ where
  toFun := fun f => f.compContinuous ⟨fun x => eta (undiscretize x), continuous_of_discreteTopology⟩
  map_one' := BoundedContinuousFunction.ext fun _ => rfl
  map_mul' _ _ := BoundedContinuousFunction.ext fun _ => rfl
  map_zero' := BoundedContinuousFunction.ext fun _ => rfl
  map_add' _ _ := BoundedContinuousFunction.ext fun _ => rfl
  commutes' _ := BoundedContinuousFunction.ext fun _ => rfl

@[simp] theorem denseRestriction_apply {X : Type uX} {M : Type uL} [TopologicalSpace M]
    (eta : X → M) (f : BoundedContinuousFunction M ℝ) (x : WithDiscreteTopology X) :
    denseRestriction eta f x = f (eta (undiscretize x)) := rfl

/-- Restriction along a dense carrier is an isometry for the sup norm. -/
theorem denseRestriction_isometry {X : Type uX} {M : Type uL} [TopologicalSpace M]
    (eta : X → M) (hdense : DenseRange eta) :
    Isometry (denseRestriction eta) := by
  rw [isometry_iff_dist_eq]
  intro f g
  refine le_antisymm
    ((BoundedContinuousFunction.dist_le dist_nonneg).2 fun x =>
      BoundedContinuousFunction.dist_coe_le_dist (eta (undiscretize x)))
    ((BoundedContinuousFunction.dist_le dist_nonneg).2 fun m => ?_)
  let s : Set M := {z | dist (f z) (g z) ≤ dist (denseRestriction eta f) (denseRestriction eta g)}
  have hs_closed : IsClosed s := isClosed_le (f.continuous.dist g.continuous) continuous_const
  have hs_range : Set.range eta ⊆ s := by
    rintro _ ⟨x, rfl⟩
    exact BoundedContinuousFunction.dist_coe_le_dist
      (f := denseRestriction eta f) (g := denseRestriction eta g) (discretize x)
  exact closure_minimal hs_range hs_closed (hdense.closure_range ▸ Set.mem_univ m)

theorem rawAlgebraExtension_isometry {c : G.Color} :
    Isometry (rawAlgebraExtension G O R :
      rawFutureAlgebra G O c → BoundedContinuousFunction (L c) ℝ) := by
  rw [isometry_iff_dist_eq]
  intro f g
  have hExt : ∀ h : rawFutureAlgebra G O c,
      denseRestriction (R.eta c) (rawAlgebraExtension G O R h) = h.1 := fun h =>
    BoundedContinuousFunction.ext fun x => by
      simp [rawAlgebraExtension_eta]
  calc dist (rawAlgebraExtension G O R f) (rawAlgebraExtension G O R g)
      = dist (denseRestriction (R.eta c) (rawAlgebraExtension G O R f))
          (denseRestriction (R.eta c) (rawAlgebraExtension G O R g)) :=
        ((denseRestriction_isometry (R.eta c) (R.dense_eta c)).dist_eq _ _).symm
    _ = dist f g := by rw [hExt f, hExt g]; rfl

/-- Dense inclusion of the raw algebra into its uniform closure. -/
def rawToCompleted {c : G.Color} (f : rawFutureAlgebra G O c) :
    completedFutureAlgebra G O c :=
  ⟨f.1, Subalgebra.le_topologicalClosure _ f.2⟩

theorem rawToCompleted_isometry {c : G.Color} :
    Isometry (rawToCompleted G O : rawFutureAlgebra G O c → completedFutureAlgebra G O c) :=
  fun _ _ => rfl

theorem denseRange_rawToCompleted {c : G.Color} :
    DenseRange (rawToCompleted G O : rawFutureAlgebra G O c → completedFutureAlgebra G O c) := by
  change Dense (Set.range (rawToCompleted G O))
  rw [Subtype.dense_iff]
  intro f hf
  refine closure_mono ?_ hf
  intro g hg
  exact ⟨rawToCompleted G O ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩, rfl⟩

/-- The competitor's extension of the completed algebra, obtained by
uniformly extending the raw-algebra isometry along its dense inclusion. -/
def completedAlgebraExtension {c : G.Color} :
    completedFutureAlgebra G O c → BoundedContinuousFunction (L c) ℝ :=
  ((rawToCompleted_isometry G O :
      Isometry (rawToCompleted G O :
        rawFutureAlgebra G O c → completedFutureAlgebra G O c)).isUniformInducing.isDenseInducing
    (denseRange_rawToCompleted G O)).extend (rawAlgebraExtension G O R)

theorem uniformContinuous_completedAlgebraExtension {c : G.Color} :
    UniformContinuous (completedAlgebraExtension G O R :
      completedFutureAlgebra G O c → BoundedContinuousFunction (L c) ℝ) :=
  uniformContinuous_uniformly_extend (rawToCompleted_isometry G O).isUniformInducing
    (denseRange_rawToCompleted G O) (rawAlgebraExtension_isometry G O R).uniformContinuous

theorem continuous_completedAlgebraExtension {c : G.Color} :
    Continuous (completedAlgebraExtension G O R :
      completedFutureAlgebra G O c → BoundedContinuousFunction (L c) ℝ) :=
  (uniformContinuous_completedAlgebraExtension G O R).continuous

@[simp] theorem completedAlgebraExtension_raw {c : G.Color} (f : rawFutureAlgebra G O c) :
    completedAlgebraExtension G O R (rawToCompleted G O f) = rawAlgebraExtension G O R f :=
  uniformly_extend_of_ind (rawToCompleted_isometry G O).isUniformInducing
    (denseRange_rawToCompleted G O) (rawAlgebraExtension_isometry G O R).uniformContinuous f

/-- Every completed coordinate, derived from the raw algebra by uniform
completion, agrees with its original bounded function on the dense raw
carrier. -/
@[simp] theorem completedAlgebraExtension_eta {c : G.Color}
    (f : completedFutureAlgebra G O c) (x : G.State c) :
    completedAlgebraExtension G O R f (R.eta c x) = f.1 (discretize x) := by
  have hlhs : Continuous (fun g : completedFutureAlgebra G O c =>
      completedAlgebraExtension G O R g (R.eta c x)) :=
    (BoundedContinuousFunction.lipschitz_eval_const (R.eta c x)).continuous.comp
      (continuous_completedAlgebraExtension G O R)
  have hrhs : Continuous (fun g : completedFutureAlgebra G O c => g.1 (discretize x)) :=
    (BoundedContinuousFunction.lipschitz_eval_const (discretize x)).continuous.comp
      continuous_subtype_val
  exact congrFun ((denseRange_rawToCompleted G O).equalizer hlhs hrhs <| funext fun g => by
    change completedAlgebraExtension G O R (rawToCompleted G O g) (R.eta c x) = g.1 (discretize x)
    rw [completedAlgebraExtension_raw, rawAlgebraExtension_eta]) f

theorem denseRestriction_completedAlgebraExtension {c : G.Color}
    (f : completedFutureAlgebra G O c) :
    denseRestriction (R.eta c) (completedAlgebraExtension G O R f) = f.1 :=
  BoundedContinuousFunction.ext fun x => by
    simp [completedAlgebraExtension_eta]

/-- The derived completion extension remains isometric. -/
theorem norm_completedAlgebraExtension {c : G.Color} (f : completedFutureAlgebra G O c) :
    ‖completedAlgebraExtension G O R f‖ = ‖f.1‖ := by
  have hzero : denseRestriction (R.eta c) (0 : BoundedContinuousFunction (L c) ℝ) = 0 :=
    BoundedContinuousFunction.ext fun _ => rfl
  calc ‖completedAlgebraExtension G O R f‖
      = dist (denseRestriction (R.eta c) (completedAlgebraExtension G O R f))
          (denseRestriction (R.eta c) 0) :=
        ((denseRestriction_isometry (R.eta c) (R.dense_eta c)).dist_eq _ _).symm
    _ = ‖f.1‖ := by rw [denseRestriction_completedAlgebraExtension, hzero]; rfl

/-- The derived extensions make the competitor a Unit 1 representation of
the entire completed future roster. -/
def completedRosterRepresentation (c : G.Color) :
    SelectedRosterEnvelope.CompactRepresentation
      (rosterCoordinate (fun f : completedFutureAlgebra G O c => futureCoordinate G O f) Set.univ)
      (L c) where
  eta := R.eta c
  dense_eta := R.dense_eta c
  extension := fun f l =>
    ⟨completedAlgebraExtension G O R f.1 l,
     norm_completedAlgebraExtension G O R f.1 ▸
       BoundedContinuousFunction.neg_norm_le_apply (completedAlgebraExtension G O R f.1) l,
     norm_completedAlgebraExtension G O R f.1 ▸
       BoundedContinuousFunction.apply_le_norm (completedAlgebraExtension G O R f.1) l⟩
  continuous_extension := fun f => (completedAlgebraExtension G O R f.1).continuous.subtype_mk _
  extension_eta := fun f x => Subtype.ext (completedAlgebraExtension_eta G O R f.1 x)

/-- Canonical colorwise terminal map from a compact deterministic
representation to the complete future envelope. -/
def terminalEnvelopeMap (c : G.Color) : L c → CompleteFutureEnvelope G O c :=
  SelectedRosterEnvelope.terminalMap
    (rosterCoordinate (fun f : completedFutureAlgebra G O c => futureCoordinate G O f) Set.univ)
    (completedRosterRepresentation G O R c)

theorem continuous_terminalEnvelopeMap (c : G.Color) :
    Continuous (terminalEnvelopeMap G O R c) :=
  SelectedRosterEnvelope.continuous_terminalMap
    (rosterCoordinate (fun f : completedFutureAlgebra G O c => futureCoordinate G O f) Set.univ)
    (completedRosterRepresentation G O R c)

theorem terminalEnvelopeMap_surjective (c : G.Color) :
    Surjective (terminalEnvelopeMap G O R c) :=
  SelectedRosterEnvelope.terminalMap_surjective
    (rosterCoordinate (fun f : completedFutureAlgebra G O c => futureCoordinate G O f) Set.univ)
    (completedRosterRepresentation G O R c)

@[simp] theorem terminalEnvelopeMap_eta (c : G.Color) (x : G.State c) :
    terminalEnvelopeMap G O R c (R.eta c x) = envelopeDenseMap G O c x :=
  SelectedRosterEnvelope.terminalMap_eta
    (rosterCoordinate (fun f : completedFutureAlgebra G O c => futureCoordinate G O f) Set.univ)
    (completedRosterRepresentation G O R c) x

/-- The canonical maps preserve every primitive deterministic operation. -/
theorem terminalEnvelopeMap_generator {c d : G.Color} (a : G.Generator c d) :
    terminalEnvelopeMap G O R d ∘ R.generatorExtension a =
      (primitiveEnvelopeOperation G O a).toFun ∘ terminalEnvelopeMap G O R c :=
  (R.dense_eta c).equalizer
    ((continuous_terminalEnvelopeMap G O R d).comp (R.continuous_generatorExtension a))
    ((primitiveEnvelopeOperation G O a).continuous_toFun.comp (continuous_terminalEnvelopeMap G O R c))
    (funext fun x => by
      change terminalEnvelopeMap G O R d (R.generatorExtension a (R.eta c x)) =
        (primitiveEnvelopeOperation G O a).toFun (terminalEnvelopeMap G O R c (R.eta c x))
      rw [R.generatorExtension_eta, terminalEnvelopeMap_eta, terminalEnvelopeMap_eta,
        primitiveEnvelopeOperation_denseMap])

/-- Raw algebra element corresponding to a selected output through the empty
identity word. -/
def rawOutputCoordinate {c : G.Color} (o : O.Output c) : rawFutureAlgebra G O c :=
  ⟨futureAtomFunction G O { target := c, word := .nil c, output := o },
   Algebra.subset_adjoin ⟨{ target := c, word := .nil c, output := o }, rfl⟩⟩

/-- The same output as a coordinate of the completed future law. -/
def completedOutputCoordinate {c : G.Color} (o : O.Output c) : completedFutureAlgebra G O c :=
  rawToCompleted G O (rawOutputCoordinate G O o)

theorem rawAlgebraExtension_output {c : G.Color} (o : O.Output c) :
    rawAlgebraExtension G O R (rawOutputCoordinate G O o) =
      BoundedContinuousFunction.mkOfCompact
        ⟨R.outputExtension o, R.continuous_outputExtension o⟩ :=
  BoundedContinuousFunction.ext <| congrFun <|
    (R.dense_eta c).equalizer
      (rawAlgebraExtension G O R (rawOutputCoordinate G O o)).continuous
      (R.continuous_outputExtension o)
      (funext fun x => by
        change rawAlgebraExtension G O R (rawOutputCoordinate G O o) (R.eta c x) =
          R.outputExtension o (R.eta c x)
        rw [rawAlgebraExtension_eta, R.outputExtension_eta]; rfl)

theorem completedAlgebraExtension_output {c : G.Color} (o : O.Output c) :
    completedAlgebraExtension G O R (completedOutputCoordinate G O o) =
      BoundedContinuousFunction.mkOfCompact
        ⟨R.outputExtension o, R.continuous_outputExtension o⟩ := by
  rw [completedOutputCoordinate, completedAlgebraExtension_raw, rawAlgebraExtension_output]

/-- The canonical terminal map preserves each originally selected output. -/
theorem terminalEnvelopeMap_output {c : G.Color} (o : O.Output c) (l : L c) :
    ((envelopeProjection G O (completedOutputCoordinate G O o)
      (terminalEnvelopeMap G O R c l) :
        FutureTarget G O (completedOutputCoordinate G O o)) : ℝ) =
      R.outputExtension o l := by
  change completedAlgebraExtension G O R (completedOutputCoordinate G O o) l = R.outputExtension o l
  rw [completedAlgebraExtension_output]; rfl

/-! ## Terminal/coarsest deterministic universal property -/

/-- The exact predicate saying that a colorwise map is the compact
deterministic comparison from a competitor to the complete future envelope.
Surjectivity is included because compactness and dense carrier agreement force
it. -/
def IsCompleteFutureComparison (q : (c : G.Color) → L c → CompleteFutureEnvelope G O c) : Prop :=
  (∀ c, Continuous (q c)) ∧
  (∀ c, Surjective (q c)) ∧
  (∀ c x, q c (R.eta c x) = envelopeDenseMap G O c x) ∧
  (∀ {c} (o : O.Output c) (l : L c),
    ((envelopeProjection G O (completedOutputCoordinate G O o) (q c l) :
      FutureTarget G O (completedOutputCoordinate G O o)) : ℝ) = R.outputExtension o l) ∧
  (∀ {c d} (a : G.Generator c d),
    q d ∘ R.generatorExtension a = (primitiveEnvelopeOperation G O a).toFun ∘ q c)

/-- The completed bounded future envelopes are terminal, hence coarsest,
among compact Hausdorff deterministic representations carrying the selected
bounded outputs and primitive total operations.

The completed-coordinate extensions used to invoke Unit 1 are derived above
from word-polynomials, density, and uniform closure; they are not a field of
the competing representation. -/
theorem completeBoundedFutureLaw_leastEnvelope :
    ∃! q : (c : G.Color) → L c → CompleteFutureEnvelope G O c,
      IsCompleteFutureComparison G O R q :=
  ⟨terminalEnvelopeMap G O R,
   ⟨continuous_terminalEnvelopeMap G O R, terminalEnvelopeMap_surjective G O R,
    terminalEnvelopeMap_eta G O R, fun o l => terminalEnvelopeMap_output G O R o l,
    terminalEnvelopeMap_generator G O R⟩,
   fun _ hq' => funext fun c =>
     (R.dense_eta c).equalizer (hq'.1 c) (continuous_terminalEnvelopeMap G O R c)
       (funext fun x => (hq'.2.2.1 c x).trans (terminalEnvelopeMap_eta G O R c x).symm)⟩

end CompleteBoundedFutureLaw
end VerificationKernel.Mechanics.Topology
