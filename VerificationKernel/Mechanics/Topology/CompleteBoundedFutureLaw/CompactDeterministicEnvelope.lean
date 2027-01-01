import VerificationKernel.Mechanics.Topology.CompleteBoundedFutureLaw.GrammarAndFutureClosure

/-!
# Complete Bounded Future Law — CompactDeterministicEnvelope

The compact deterministic envelope selected by the completed future law,
together with primitive and legal-word envelope operations.
-/

noncomputable section

open Function Set Topology

universe uC uX uG uO uL

namespace VerificationKernel.Mechanics.Topology
namespace CompleteBoundedFutureLaw

variable (G : TotalTypedGrammar) (O : BoundedRealOutputs G)

/-! ## The compact deterministic envelope and its operations -/

/-- A compact interval target for one completed bounded future function.
Using the closed range itself would give the same realized envelope; the
norm interval avoids imposing any topology on the raw state set. -/
abbrev FutureTarget {c : G.Color} (f : completedFutureAlgebra G O c) :=
  Set.Icc (-‖f.1‖) ‖f.1‖

/-- Evaluation of one completed future coordinate into its compact target. -/
def futureCoordinate {c : G.Color} (f : completedFutureAlgebra G O c) (x : G.State c) :
    FutureTarget G O f :=
  ⟨f.1 (discretize x),
   BoundedContinuousFunction.neg_norm_le_apply f.1 (discretize x),
   BoundedContinuousFunction.apply_le_norm f.1 (discretize x)⟩

@[simp] theorem futureCoordinate_val {c : G.Color} (f : completedFutureAlgebra G O c)
    (x : G.State c) :
    (futureCoordinate G O f x : ℝ) = f.1 (discretize x) := rfl

/-- The Unit 1 envelope selected by every element of the complete bounded
future law. -/
abbrev CompleteFutureEnvelope (c : G.Color) :=
  RosterEnvelope (fun f : completedFutureAlgebra G O c => futureCoordinate G O f) Set.univ

/-- Dense raw-state map into the complete future envelope. -/
def envelopeDenseMap (c : G.Color) : G.State c → CompleteFutureEnvelope G O c :=
  SelectedRosterEnvelope.denseMap
    (rosterCoordinate (fun f : completedFutureAlgebra G O c => futureCoordinate G O f) Set.univ)

theorem denseRange_envelopeDenseMap (c : G.Color) : DenseRange (envelopeDenseMap G O c) :=
  SelectedRosterEnvelope.denseRange_denseMap
    (rosterCoordinate (fun f : completedFutureAlgebra G O c => futureCoordinate G O f) Set.univ)

/-- Projection associated with one completed future coordinate. -/
def envelopeProjection {c : G.Color} (f : completedFutureAlgebra G O c) :
    CompleteFutureEnvelope G O c → FutureTarget G O f :=
  SelectedRosterEnvelope.projection
    (rosterCoordinate (fun g : completedFutureAlgebra G O c => futureCoordinate G O g) Set.univ)
    ⟨f, Set.mem_univ f⟩

theorem continuous_envelopeProjection {c : G.Color} (f : completedFutureAlgebra G O c) :
    Continuous (envelopeProjection G O f) :=
  SelectedRosterEnvelope.continuous_projection
    (rosterCoordinate (fun g : completedFutureAlgebra G O c => futureCoordinate G O g) Set.univ)
    ⟨f, Set.mem_univ f⟩

@[simp] theorem envelopeProjection_denseMap {c : G.Color} (f : completedFutureAlgebra G O c)
    (x : G.State c) :
    envelopeProjection G O f (envelopeDenseMap G O c x) = futureCoordinate G O f x := rfl

/-- One pulled-back target coordinate extends over the source envelope by
the source projection indexed by its completed pullback. -/
def primitiveCoordinateExtension {c d : G.Color} (a : G.Generator c d)
    (f : completedFutureAlgebra G O d) :
    RosterEnvelopeRefinement.EnvelopeExtension
      (fun g : completedFutureAlgebra G O c => futureCoordinate G O g)
      Set.univ (fun x => futureCoordinate G O f (G.step a x)) where
  toFun := fun p =>
    let q := envelopeProjection G O (completedPullback G O a f) p
    ⟨q.1,
     (neg_le_neg (completedPullback_norm_le G O a f)).trans q.2.1,
     q.2.2.trans (completedPullback_norm_le G O a f)⟩
  continuous_toFun :=
    (continuous_subtype_val.comp
      (continuous_envelopeProjection G O (completedPullback G O a f))).subtype_mk _
  denseMap_commutes _ := Subtype.ext rfl

/-- Every primitive deterministic operation extends to the completed future
envelopes.  Existence is the Unit 2 coordinate-pullback criterion; the
coordinate extensions above are supplied by the proved closure stability. -/
def primitiveEnvelopeOperation {c d : G.Color} (a : G.Generator c d) :
    RosterEnvelopeRefinement.EnvelopeOperation
      (fun f : completedFutureAlgebra G O c => futureCoordinate G O f)
      (fun f : completedFutureAlgebra G O d => futureCoordinate G O f)
      Set.univ Set.univ (G.step a) :=
  Classical.choice <|
    (RosterEnvelopeRefinement.envelopeOperation_exists_iff_coordinatePullbacksExtend
        (coordC := fun f : completedFutureAlgebra G O c => futureCoordinate G O f)
        (coordD := fun f : completedFutureAlgebra G O d => futureCoordinate G O f)
        (A := Set.univ) (B := Set.univ) (g := G.step a)).2
      (fun f => ⟨primitiveCoordinateExtension G O a f.1⟩)

theorem continuous_primitiveEnvelopeOperation {c d : G.Color} (a : G.Generator c d) :
    Continuous (primitiveEnvelopeOperation G O a).toFun :=
  (primitiveEnvelopeOperation G O a).continuous_toFun

@[simp] theorem primitiveEnvelopeOperation_denseMap {c d : G.Color}
    (a : G.Generator c d) (x : G.State c) :
    (primitiveEnvelopeOperation G O a).toFun (envelopeDenseMap G O c x) =
      envelopeDenseMap G O d (G.step a x) :=
  (primitiveEnvelopeOperation G O a).denseMap_commutes x

/-- Extension of every legal word, including empty identities. -/
def wordEnvelopeOperation {c d : G.Color} (w : Word G c d) :
    RosterEnvelopeRefinement.EnvelopeOperation
      (fun f : completedFutureAlgebra G O c => futureCoordinate G O f)
      (fun f : completedFutureAlgebra G O d => futureCoordinate G O f)
      Set.univ Set.univ (Word.eval w) :=
  match w with
  | .nil _ => RosterEnvelopeRefinement.EnvelopeOperation.id
  | .cons a w => (wordEnvelopeOperation w).comp (primitiveEnvelopeOperation G O a)

@[simp] theorem wordEnvelopeOperation_nil (c : G.Color) :
    (wordEnvelopeOperation G O (.nil c)).toFun =
      (id : CompleteFutureEnvelope G O c → CompleteFutureEnvelope G O c) := rfl

@[simp] theorem wordEnvelopeOperation_cons {c d e : G.Color}
    (a : G.Generator c d) (w : Word G d e) :
    (wordEnvelopeOperation G O (.cons a w)).toFun =
      (wordEnvelopeOperation G O w).toFun ∘ (primitiveEnvelopeOperation G O a).toFun := rfl

@[simp] theorem wordEnvelopeOperation_denseMap {c d : G.Color}
    (w : Word G c d) (x : G.State c) :
    (wordEnvelopeOperation G O w).toFun (envelopeDenseMap G O c x) =
      envelopeDenseMap G O d (Word.eval w x) :=
  (wordEnvelopeOperation G O w).denseMap_commutes x

theorem wordEnvelopeOperation_append {c d e : G.Color}
    (w : Word G c d) (v : Word G d e) :
    (wordEnvelopeOperation G O (Word.append w v)).toFun =
      (wordEnvelopeOperation G O v).toFun ∘ (wordEnvelopeOperation G O w).toFun := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [Word.cons_append, wordEnvelopeOperation_cons, ih]; rfl

/-- Every equation between realized typed words descends to the compact
future envelopes.  Thus the named identity and append laws above are not the
only inherited equations: any law already true on the raw carrier remains
true after completion. -/
theorem wordEnvelopeOperation_congr {c d : G.Color} (w v : Word G c d)
    (h : Word.eval w = Word.eval v) :
    (wordEnvelopeOperation G O w).toFun = (wordEnvelopeOperation G O v).toFun :=
  (denseRange_envelopeDenseMap G O c).equalizer
    (wordEnvelopeOperation G O w).continuous_toFun
    (wordEnvelopeOperation G O v).continuous_toFun
    (funext fun x => by
      change (wordEnvelopeOperation G O w).toFun (envelopeDenseMap G O c x) =
        (wordEnvelopeOperation G O v).toFun (envelopeDenseMap G O c x)
      rw [wordEnvelopeOperation_denseMap, wordEnvelopeOperation_denseMap, congrFun h x])

end CompleteBoundedFutureLaw
end VerificationKernel.Mechanics.Topology
