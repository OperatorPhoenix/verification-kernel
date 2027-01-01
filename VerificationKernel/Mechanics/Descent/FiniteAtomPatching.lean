import VerificationKernel.Mechanics.Topology.BooleanGuardStone
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Finite Boolean atom patching

F3 Unit 12, subproof 3 only.  A finite concrete Boolean guard algebra on a
possibly infinite carrier has finitely many canonical guard-profile cells.
Given a finite selected chart cover, a function class closed under Boolean
masks, and an admitted class member extending a function on each chart, the
function is a finite sum of masked local extensions and therefore belongs to
the class.

The load-bearing index is the realized guard quotient, and every summand is
masked by Unit 8's representative-free `classCell`.  No quotient
representative is selected.  The explicitly classical layer enumerates the
finite quotient classes and selects, for each such class, one covering chart
and one admitted local extension.

This file proves only the additive patching/equalizer lemma and its honest
`Subalgebra` and `Submodule` bridges.  It does not prove Boolean-frame descent,
marked operation pullback, packet assembly, path or receipt descent,
Beck--Chevalley coherence, implementation conformance, adoption, or
scientific evidence.
-/

noncomputable section

open Function Set
open VerificationKernel.Mechanics.Topology

universe uK uι uM uR

namespace VerificationKernel.Mechanics.Descent.FiniteAtomPatching

/-! ## Finite selected covers and exact Boolean masks -/

/-- A finite selected chart family covers every carrier point.  Finiteness is
carried by the `Fintype` instance on the chart index, not by the carrier. -/
def GuardCover
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    (B : ConcreteGuardAlgebra K)
    (chart : ι → B) : Prop :=
  ∀ x : K, ∃ i : ι, x ∈ ((chart i : B) : Set K)

/-- Pointwise coverage is exactly equality of the finite chart join with
top. -/
theorem guardCover_iff_finset_sup_eq_top
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    (B : ConcreteGuardAlgebra K)
    (chart : ι → B) :
    GuardCover B chart ↔ Finset.univ.sup chart = ⊤ := by
  constructor
  · intro cover
    apply le_antisymm le_top
    intro x _
    obtain ⟨i, hxi⟩ := cover x
    exact
      (mem_finset_sup_guard B Finset.univ chart x).2
        ⟨i, Finset.mem_univ i, hxi⟩
  · intro joined x
    have hx :
        x ∈ (((Finset.univ.sup chart : B)) : Set K) := by
      rw [joined]
      simp
    obtain ⟨i, _, hxi⟩ :=
      (mem_finset_sup_guard B Finset.univ chart x).1 hx
    exact ⟨i, hxi⟩

/-- An exact action of Boolean guards by pointwise masks.  Only the on-guard
and off-guard equations are needed for atom patching. -/
structure BooleanMaskAction
    {K : Type uK}
    (B : ConcreteGuardAlgebra K)
    (M : Type uM)
    [Zero M] where
  mask : B → (K → M) → (K → M)
  on_guard :
    ∀ (U : B) (f : K → M) (x : K),
      x ∈ (U : Set K) → mask U f x = f x
  off_guard :
    ∀ (U : B) (f : K → M) (x : K),
      x ∉ (U : Set K) → mask U f x = 0

/-- Closure of an additive function class under every selected Boolean
mask. -/
def MaskStable
    {K : Type uK}
    {B : ConcreteGuardAlgebra K}
    {M : Type uM}
    [AddCommMonoid M]
    (A : BooleanMaskAction B M)
    (C : AddSubmonoid (K → M)) : Prop :=
  ∀ (U : B) (f : K → M), f ∈ C → A.mask U f ∈ C

/-- Local admitted extension of `f` from every selected chart. -/
def LocallyExtendable
    {K : Type uK}
    {ι : Type uι}
    {B : ConcreteGuardAlgebra K}
    {M : Type uM}
    [AddCommMonoid M]
    (C : AddSubmonoid (K → M))
    (chart : ι → B)
    (f : K → M) : Prop :=
  ∀ i : ι,
    ∃ g : K → M,
      g ∈ C ∧ Set.EqOn g f (chart i : Set K)

/-! ## Canonical class-cell partition -/

/-- Every point lies in its canonical Unit 8 class cell. -/
theorem mem_own_classCell
    {K : Type uK}
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    (x : K) :
    x ∈ (classCell B (guardQuotientMap B x) : Set K) :=
  (mem_classCell_iff B (guardQuotientMap B x) x).2 rfl

/-- Every cell in the canonical partition is a genuine Boolean atom. -/
theorem classCell_is_partition_atom
    {K : Type uK}
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    (q : GuardQuotient B) :
    IsAtom (classCell B q) :=
  classCell_isAtom B q

/-- A point belongs to at most one canonical class cell. -/
theorem classCell_membership_unique
    {K : Type uK}
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    {x : K}
    {q r : GuardQuotient B}
    (hxq : x ∈ (classCell B q : Set K))
    (hxr : x ∈ (classCell B r : Set K)) :
    q = r :=
  ((mem_classCell_iff B q x).1 hxq).symm.trans
    ((mem_classCell_iff B r x).1 hxr)

/-- Distinct canonical class cells are disjoint. -/
theorem classCell_disjoint
    {K : Type uK}
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    {q r : GuardQuotient B}
    (hqr : q ≠ r) :
    Disjoint (classCell B q) (classCell B r) := by
  rw [disjoint_iff]
  apply le_antisymm
  · intro x hx
    exact
      (hqr
        (classCell_membership_unique B hx.1 hx.2)).elim
  · exact bot_le

/-- Every canonical class cell is wholly contained in some chart of a
pointwise cover.  The proof eliminates one existential point only inside the
proposition; it does not construct a quotient-representative selector. -/
theorem classCell_le_some_chart
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    (chart : ι → B)
    (cover : GuardCover B chart)
    (q : GuardQuotient B) :
    ∃ i : ι, classCell B q ≤ chart i := by
  obtain ⟨x, hxCell⟩ := classCell_nonempty B q
  obtain ⟨i, hxi⟩ := cover x
  refine ⟨i, ?_⟩
  intro y hyCell
  have hyClass :
      guardQuotientMap B y = q :=
    (mem_classCell_iff B q y).1 hyCell
  have hxClass :
      guardQuotientMap B x = q :=
    (mem_classCell_iff B q x).1 hxCell
  have profile : GuardRel B y x :=
    Quotient.exact (hyClass.trans hxClass.symm)
  exact (profile (chart i)).2 hxi

/-! ## Explicit finite atom patch data and deterministic reconstruction -/

/-- All choices needed by the finite atom sum, made explicit.

The index is a guard-quotient class, its patch is supported on the canonical
`classCell`, and its local extension comes from one chart containing that
whole cell. -/
structure AtomPatchData
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    {M : Type uM}
    [AddCommMonoid M]
    (C : AddSubmonoid (K → M))
    (chart : ι → B)
    (f : K → M) where
  selectedChart : GuardQuotient B → ι
  cell_le_chart :
    ∀ q : GuardQuotient B,
      classCell B q ≤ chart (selectedChart q)
  extension : GuardQuotient B → (K → M)
  extension_mem :
    ∀ q : GuardQuotient B, extension q ∈ C
  extension_agrees :
    ∀ q : GuardQuotient B,
      Set.EqOn (extension q) f
        (chart (selectedChart q) : Set K)

/-- Finite enumeration of the realized guard quotient, derived from Unit 8's
exact finite-algebra/finite-quotient theorem. -/
@[reducible] noncomputable def guardQuotientFintype
    {K : Type uK}
    (B : ConcreteGuardAlgebra K)
    [Finite B] :
    Fintype (GuardQuotient B) := by
  letI : Finite (GuardQuotient B) :=
    (finite_guardAlgebra_iff_guardQuotient B).1 inferInstance
  exact Fintype.ofFinite _

/-- The explicit finite sum over canonical class cells. -/
noncomputable def AtomPatchData.patchSum
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    {B : ConcreteGuardAlgebra K}
    [Finite B]
    {M : Type uM}
    [AddCommMonoid M]
    {C : AddSubmonoid (K → M)}
    {chart : ι → B}
    {f : K → M}
    (A : BooleanMaskAction B M)
    (D : AtomPatchData B C chart f) :
    K → M := by
  letI := guardQuotientFintype B
  exact
    ∑ q : GuardQuotient B,
      A.mask (classCell B q) (D.extension q)

/-- Mask stability puts the entire explicit finite atom sum in the admitted
class. -/
theorem AtomPatchData.patchSum_mem
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    {B : ConcreteGuardAlgebra K}
    [Finite B]
    {M : Type uM}
    [AddCommMonoid M]
    {C : AddSubmonoid (K → M)}
    {chart : ι → B}
    {f : K → M}
    (A : BooleanMaskAction B M)
    (stable : MaskStable A C)
    (D : AtomPatchData B C chart f) :
    D.patchSum A ∈ C := by
  classical
  letI := guardQuotientFintype B
  change
    (∑ q : GuardQuotient B,
      A.mask (classCell B q) (D.extension q)) ∈ C
  exact
    C.sum_mem fun q _ =>
      stable (classCell B q) (D.extension q)
        (D.extension_mem q)

/-- The explicit finite atom sum reconstructs the target function
pointwise. -/
theorem AtomPatchData.patchSum_eq
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    {B : ConcreteGuardAlgebra K}
    [Finite B]
    {M : Type uM}
    [AddCommMonoid M]
    {C : AddSubmonoid (K → M)}
    {chart : ι → B}
    {f : K → M}
    (A : BooleanMaskAction B M)
    (D : AtomPatchData B C chart f) :
    D.patchSum A = f := by
  classical
  letI := guardQuotientFintype B
  funext x
  change
    (∑ q : GuardQuotient B,
      A.mask (classCell B q) (D.extension q)) x = f x
  rw [Finset.sum_apply]
  let qx : GuardQuotient B := guardQuotientMap B x
  rw [Finset.sum_eq_single qx]
  · have hxCell :
        x ∈ (classCell B qx : Set K) :=
      mem_own_classCell B x
    rw [A.on_guard (classCell B qx) (D.extension qx) x hxCell]
    exact
      D.extension_agrees qx
        (D.cell_le_chart qx hxCell)
  · intro q _ hq
    apply A.off_guard
    intro hxq
    have equality :
        qx = q :=
      (mem_classCell_iff B q x).1 hxq
    exact hq equality.symm
  · simp

/-- A finite chart cover plus local admitted extensions supplies explicit
atom patch data.  This is the sole witness-selection layer of the generic
equalizer theorem. -/
theorem exists_atomPatchData
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    {M : Type uM}
    [AddCommMonoid M]
    (C : AddSubmonoid (K → M))
    (chart : ι → B)
    (cover : GuardCover B chart)
    (f : K → M)
    (hLocal : LocallyExtendable C chart f) :
    Nonempty (AtomPatchData B C chart f) := by
  classical
  let selectedChart : GuardQuotient B → ι :=
    fun q => Classical.choose
      (classCell_le_some_chart B chart cover q)
  have selectedChart_spec :
      ∀ q : GuardQuotient B,
        classCell B q ≤ chart (selectedChart q) :=
    fun q => Classical.choose_spec
      (classCell_le_some_chart B chart cover q)
  let selectedExtension : GuardQuotient B → (K → M) :=
    fun q => Classical.choose (hLocal (selectedChart q))
  have selectedExtension_spec :
      ∀ q : GuardQuotient B,
        selectedExtension q ∈ C ∧
          Set.EqOn (selectedExtension q) f
            (chart (selectedChart q) : Set K) :=
    fun q => Classical.choose_spec (hLocal (selectedChart q))
  exact
    ⟨{
      selectedChart := selectedChart
      cell_le_chart := selectedChart_spec
      extension := selectedExtension
      extension_mem := fun q => (selectedExtension_spec q).1
      extension_agrees := fun q => (selectedExtension_spec q).2
    }⟩

/-! ## Exact membership equalizer and uniqueness -/

/-- Membership in a mask-stable additive function class is equivalent to
admitting a class member extending the function on every selected chart. -/
theorem mem_iff_locallyExtendable
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    {M : Type uM}
    [AddCommMonoid M]
    (A : BooleanMaskAction B M)
    (C : AddSubmonoid (K → M))
    (stable : MaskStable A C)
    (chart : ι → B)
    (cover : GuardCover B chart)
    (f : K → M) :
    f ∈ C ↔ LocallyExtendable C chart f := by
  constructor
  · intro hf i
    exact ⟨f, hf, fun _ _ => rfl⟩
  · intro hLocal
    obtain ⟨D⟩ :=
      exists_atomPatchData B C chart cover f hLocal
    have sum_mem : D.patchSum A ∈ C :=
      D.patchSum_mem A stable
    rw [D.patchSum_eq A] at sum_mem
    exact sum_mem

/-- Compatible restrictions on a covering chart family determine at most one
global function. -/
theorem eq_of_eqOn_cover
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    (B : ConcreteGuardAlgebra K)
    (chart : ι → B)
    (cover : GuardCover B chart)
    {M : Type uM}
    {f g : K → M}
    (localEquality :
      ∀ i : ι, Set.EqOn f g (chart i : Set K)) :
    f = g := by
  funext x
  obtain ⟨i, hxi⟩ := cover x
  exact localEquality i hxi

/-- The admitted global extension furnished by the equalizer theorem is
unique once its restrictions are fixed. -/
theorem unique_global_of_local_restrictions
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    (B : ConcreteGuardAlgebra K)
    (chart : ι → B)
    (cover : GuardCover B chart)
    {M : Type uM}
    (localValue : ι → K → M)
    (f g : K → M)
    (hf :
      ∀ i : ι, Set.EqOn f (localValue i) (chart i : Set K))
    (hg :
      ∀ i : ι, Set.EqOn g (localValue i) (chart i : Set K)) :
    f = g := by
  apply eq_of_eqOn_cover B chart cover
  intro i x hxi
  exact (hf i hxi).trans (hg i hxi).symm

/-! ## Honest Subalgebra and Submodule bridges -/

/-- Exact finite atom patching for a selected function subalgebra.  Boolean
mask stability is an explicit hypothesis; it is not inferred from algebra
closure alone. -/
theorem subalgebra_mem_iff_locallyExtendable
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    {R : Type uR}
    [CommSemiring R]
    (A : BooleanMaskAction B R)
    (S : Subalgebra R (K → R))
    (stable :
      ∀ (U : B) (f : K → R),
        f ∈ S → A.mask U f ∈ S)
    (chart : ι → B)
    (cover : GuardCover B chart)
    (f : K → R) :
    f ∈ S ↔
      ∀ i : ι,
        ∃ g : K → R,
          g ∈ S ∧ Set.EqOn g f (chart i : Set K) := by
  exact
    mem_iff_locallyExtendable B A
      S.toSubsemiring.toAddSubmonoid
      stable chart cover f

/-- Exact finite atom patching for a selected function submodule.  Boolean
mask stability is an explicit hypothesis; module closure under constant
scalars alone does not supply it. -/
theorem submodule_mem_iff_locallyExtendable
    {K : Type uK}
    {ι : Type uι}
    [Fintype ι]
    (B : ConcreteGuardAlgebra K)
    [Finite B]
    {R : Type uR}
    {M : Type uM}
    [Semiring R]
    [AddCommMonoid M]
    [Module R M]
    (A : BooleanMaskAction B M)
    (N : Submodule R (K → M))
    (stable :
      ∀ (U : B) (f : K → M),
        f ∈ N → A.mask U f ∈ N)
    (chart : ι → B)
    (cover : GuardCover B chart)
    (f : K → M) :
    f ∈ N ↔
      ∀ i : ι,
        ∃ g : K → M,
          g ∈ N ∧ Set.EqOn g f (chart i : Set K) := by
  exact
    mem_iff_locallyExtendable B A N.toAddSubmonoid
      stable chart cover f

/-!
## Trust and scope note

The deterministic reconstruction from explicit `AtomPatchData` uses only
finite sums, Unit 8 class-cell exactness, and the supplied mask equations.
`Classical.choice` enters the public existential equalizer through finite
enumeration and the construction of `AtomPatchData`: one covering chart and
one admitted local extension are selected for each finite guard class.  No
map `GuardQuotient B → K`, quotient section, or representative selector is
defined.

The checked declaration surface has exactly the standard axioms
`propext`, `Classical.choice`, and `Quot.sound` (or a subset).  Choice is
inherited from Unit 8's finite class-cell enumeration and the finite witness
selection just described; it is never used to choose quotient
representatives.

No statement here promotes the additive equalizer to a complete packet,
frame, locale, operation-closure, path, receipt, or coherence theorem.
-/

end VerificationKernel.Mechanics.Descent.FiniteAtomPatching
