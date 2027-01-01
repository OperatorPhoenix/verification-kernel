import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Antichain
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Minimal
import Mathlib.Order.WellQuasiOrder
import Lean.Elab.Tactic.Omega

/-!
# Pure-order inverse crystallization

Assistant-level encoding of the order-theoretic core of the fixed-carrier
inverse problem.

A declaration family is represented only by an antitone family of equivalence
relations on one fixed state carrier.  For one state pair, resolvers form an
upper set and blind declarations form a lower set.  Conversely, every upper
set occurs as the resolver set of a two-state family, so antitonicity alone
does not provide minimal resolvers, a finite frontier, or a least resolver.

The nonempty resolver set has a guarded forced core, defined as its infimum.
It is a resolver exactly when a least resolver exists.  Minimal-frontier
results state their additional hypotheses explicitly: downward
well-foundedness supplies dominating minima, and a well-quasi-order supplies
finiteness of their antichain.

This file does not encode formation closure, compact or Scott theory, packet
obstruction families, effective-declaration quotients, carrier change, or an
application interpretation.  It does not infer minimal elements from
completeness or from an ascending-chain condition.
-/

universe uDeclaration uState

namespace VerificationKernel.Mechanics.Inverse

/-! ## Antitone fixed-carrier kernel families -/

/-- A fixed-carrier declaration family whose future kernels refine
antitonically as declarations grow. -/
structure KernelFamily
    (Declaration : Type uDeclaration)
    (State : Type uState)
    [Preorder Declaration] where
  kernel : Declaration → State → State → Prop
  kernel_equivalence : ∀ d, Equivalence (kernel d)
  antitone :
    ∀ ⦃d e : Declaration⦄, d ≤ e →
      ∀ ⦃x y : State⦄, kernel e x y → kernel d x y

namespace KernelFamily

variable {Declaration : Type uDeclaration} {State : Type uState}

section Preorder

variable [Preorder Declaration]

/-- A declaration resolves a pair when that pair is absent from its future
kernel. -/
protected def Resolves
    (K : KernelFamily Declaration State)
    (p : State × State)
    (d : Declaration) : Prop :=
  ¬ K.kernel d p.1 p.2

/-- A declaration is blind to a pair when that pair remains in its future
kernel. -/
protected def Blind
    (K : KernelFamily Declaration State)
    (p : State × State)
    (d : Declaration) : Prop :=
  K.kernel d p.1 p.2

/-- All declarations resolving one fixed state pair. -/
def resolverSet
    (K : KernelFamily Declaration State)
    (p : State × State) :
    Set Declaration :=
  {d | K.Resolves p d}

/-- All declarations still blind to one fixed state pair. -/
def blindSet
    (K : KernelFamily Declaration State)
    (p : State × State) :
    Set Declaration :=
  {d | K.Blind p d}

/-- Conservative kernel refinement makes the resolver set upward closed. -/
theorem resolverSet_isUpperSet
    (K : KernelFamily Declaration State)
    (p : State × State) :
    IsUpperSet (resolverSet K p) := by
  intro d e hde hd he
  exact hd (K.antitone hde he)

/-- Conservative kernel refinement makes the blind set downward closed. -/
theorem blindSet_isLowerSet
    (K : KernelFamily Declaration State)
    (p : State × State) :
    IsLowerSet (blindSet K p) := by
  intro d e hed hd
  exact K.antitone hed hd

end Preorder

/-! ## Nonempty forced cores -/

section CompleteLattice

variable [CompleteLattice Declaration]

/-- The forced core is the infimum of a *nonempty* resolver set.

The nonemptiness argument is deliberately part of the input.  This prevents
the empty infimum `⊤` from being mislabeled as forced structure when no
resolver exists. -/
def forcedCore
    (K : KernelFamily Declaration State)
    (p : State × State)
    (_h : (resolverSet K p).Nonempty) :
    Declaration :=
  sInf (resolverSet K p)

/-- The guarded forced core is exactly the greatest lower bound of all
resolvers. -/
theorem forcedCore_isGLB
    (K : KernelFamily Declaration State)
    (p : State × State)
    (h : (resolverSet K p).Nonempty) :
    IsGLB (resolverSet K p) (forcedCore K p h) := by
  exact isGLB_sInf _

/-- If the forced core resolves, then it is the least resolver. -/
theorem forcedCore_isLeast
    (K : KernelFamily Declaration State)
    (p : State × State)
    (h : (resolverSet K p).Nonempty)
    (hres : K.Resolves p (forcedCore K p h)) :
    IsLeast (resolverSet K p) (forcedCore K p h) := by
  refine ⟨hres, ?_⟩
  intro d hd
  exact sInf_le hd

/-- A nonempty resolver set has a least element exactly when its forced core
itself resolves. -/
theorem hasLeastResolver_iff_forcedCore_resolves
    (K : KernelFamily Declaration State)
    (p : State × State)
    (h : (resolverSet K p).Nonempty) :
    (∃ l, IsLeast (resolverSet K p) l) ↔
      K.Resolves p (forcedCore K p h) := by
  constructor
  · rintro ⟨l, hl⟩
    have hcore : forcedCore K p h = l := by
      apply le_antisymm
      · exact sInf_le hl.1
      · exact le_sInf fun d hd => hl.2 hd
    simpa [resolverSet, hcore] using hl.1
  · intro hcore
    exact
      ⟨forcedCore K p h,
        forcedCore_isLeast K p h hcore⟩

end CompleteLattice

/-! ## Greatest declaration and nonexistence -/

section Top

variable [Preorder Declaration] [OrderTop Declaration]

/-- With a greatest declaration, some resolver exists exactly when the
greatest declaration resolves. -/
theorem resolverSet_nonempty_iff_top_resolves
    (K : KernelFamily Declaration State)
    (p : State × State) :
    (resolverSet K p).Nonempty ↔ K.Resolves p ⊤ := by
  constructor
  · rintro ⟨d, hd⟩
    exact resolverSet_isUpperSet K p le_top hd
  · intro h
    exact ⟨⊤, h⟩

/-- With a greatest declaration, no resolver exists exactly when the top
declaration remains blind. -/
theorem noResolver_iff_top_blind
    (K : KernelFamily Declaration State)
    (p : State × State) :
    resolverSet K p = ∅ ↔ K.Blind p ⊤ := by
  classical
  constructor
  · intro hempty
    by_contra hblind
    have htop : ⊤ ∈ resolverSet K p := hblind
    rw [hempty] at htop
    exact htop
  · intro hblind
    ext d
    constructor
    · intro hd
      have htop : ⊤ ∈ resolverSet K p :=
        resolverSet_isUpperSet K p le_top hd
      exact (htop hblind).elim
    · intro hd
      exact hd.elim

end Top

end KernelFamily

/-! ## Minimal frontiers -/

/-- Explicit order-minimality inside a selected declaration set. -/
def MinimalIn
    {Declaration : Type uDeclaration}
    [Preorder Declaration]
    (U : Set Declaration)
    (d : Declaration) : Prop :=
  d ∈ U ∧
    ∀ ⦃e : Declaration⦄, e ∈ U → e ≤ d → d ≤ e

/-- The lower frontier of an upper set: all of its order-minimal
declarations. -/
def frontier
    {Declaration : Type uDeclaration}
    [Preorder Declaration]
    (U : Set Declaration) :
    Set Declaration :=
  {d | MinimalIn U d}

/-- The upper set generated by a selected family of declarations. -/
def upperGeneration
    {Declaration : Type uDeclaration}
    [Preorder Declaration]
    (S : Set Declaration) :
    Set Declaration :=
  {d | ∃ s, s ∈ S ∧ s ≤ d}

/-- The explicit local predicate agrees with the standard order-theoretic
minimality predicate. -/
theorem minimalIn_iff_minimal
    {Declaration : Type uDeclaration}
    [Preorder Declaration]
    {U : Set Declaration}
    {d : Declaration} :
    MinimalIn U d ↔ Minimal (fun e => e ∈ U) d :=
  Iff.rfl

/-- Downward well-foundedness gives a minimal member below every selected
declaration. -/
theorem exists_frontier_le_of_wellFounded
    {Declaration : Type uDeclaration}
    [Preorder Declaration]
    [WellFoundedLT Declaration]
    {U : Set Declaration}
    {d : Declaration}
    (hd : d ∈ U) :
    ∃ m, m ∈ frontier U ∧ m ≤ d := by
  obtain ⟨m, hmd, hm⟩ :=
    exists_minimal_le_of_wellFoundedLT
      (fun e => e ∈ U) d hd
  exact ⟨m, hm, hmd⟩

/-- A well-founded upper set is generated by its minimal frontier. -/
theorem upperSet_eq_upperGeneration_frontier
    {Declaration : Type uDeclaration}
    [Preorder Declaration]
    [WellFoundedLT Declaration]
    {U : Set Declaration}
    (hU : IsUpperSet U) :
    U = upperGeneration (frontier U) := by
  ext d
  constructor
  · intro hd
    exact exists_frontier_le_of_wellFounded hd
  · rintro ⟨m, hm, hmd⟩
    exact hU hmd hm.1

/-- In a partial order, distinct frontier elements are incomparable. -/
theorem frontier_isAntichain
    {Declaration : Type uDeclaration}
    [PartialOrder Declaration]
    (U : Set Declaration) :
    IsAntichain (fun d e => d ≤ e) (frontier U) := by
  intro a ha b hb hab hle
  exact hab (le_antisymm hle (hb.2 ha.1 hle))

/-- A well-quasi-order makes the minimal antichain finite. -/
theorem frontier_finite_of_wqo
    {Declaration : Type uDeclaration}
    [PartialOrder Declaration]
    [WellQuasiOrderedLE Declaration]
    (U : Set Declaration) :
    (frontier U).Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain
    (frontier_isAntichain U)

/-- In particular, every frontier in a finite declaration type is finite. -/
theorem frontier_finite_of_finite
    {Declaration : Type uDeclaration}
    [Preorder Declaration]
    [Finite Declaration]
    (U : Set Declaration) :
    (frontier U).Finite :=
  Set.toFinite _

/-- Under downward well-foundedness, a declaration is least exactly when it
is the unique frontier element. -/
theorem isLeast_iff_frontier_eq_singleton
    {Declaration : Type uDeclaration}
    [PartialOrder Declaration]
    [WellFoundedLT Declaration]
    {U : Set Declaration}
    {m : Declaration} :
    IsLeast U m ↔ frontier U = {m} := by
  constructor
  · intro hleast
    ext d
    constructor
    · intro hd
      have hmd : m ≤ d := hleast.2 hd.1
      have hdm : d ≤ m := hd.2 hleast.1 hmd
      have hdm_eq : d = m := le_antisymm hdm hmd
      simp [hdm_eq]
    · intro hd
      have hdm_eq : d = m := by
        simpa using hd
      subst d
      exact
        ⟨hleast.1, fun e he _ => hleast.2 he⟩
  · intro hfront
    have hmfront : m ∈ frontier U := by
      rw [hfront]
      simp
    refine ⟨hmfront.1, ?_⟩
    intro d hd
    obtain ⟨n, hnfront, hnd⟩ :=
      exists_frontier_le_of_wellFounded hd
    have hnm : n = m := by
      have hnmem : n ∈ ({m} : Set Declaration) := by
        simpa [hfront] using hnfront
      simpa using hnmem
    simpa [hnm] using hnd

/-- Equivalently, under the same explicit hypothesis, existence of a unique
minimal member is equivalent to existence of a least member. -/
theorem existsUnique_minimalIn_iff_exists_isLeast
    {Declaration : Type uDeclaration}
    [PartialOrder Declaration]
    [WellFoundedLT Declaration]
    {U : Set Declaration} :
    (∃! m, MinimalIn U m) ↔
      ∃ m, IsLeast U m := by
  constructor
  · rintro ⟨m, hm, hunique⟩
    refine ⟨m, hm.1, ?_⟩
    intro d hd
    obtain ⟨n, hn, hnd⟩ :=
      exists_frontier_le_of_wellFounded hd
    have hnm : n = m := hunique n hn
    simpa [hnm] using hnd
  · rintro ⟨m, hm⟩
    refine
      ⟨m,
        ⟨hm.1, fun e he _ => hm.2 he⟩, ?_⟩
    intro d hd
    have hmd : m ≤ d := hm.2 hd.1
    have hdm : d ≤ m := hd.2 hm.1 hmd
    exact le_antisymm hdm hmd

/-! ## Sharpness on a two-state carrier -/

section Sharpness

variable {Declaration : Type uDeclaration} [Preorder Declaration]

/-- Given an upper set `U`, use equality as the kernel inside `U` and the
universal relation outside `U`.  The implication form avoids any selected
decider for membership in `U`. -/
def sharpKernel
    (U : Set Declaration)
    (hU : IsUpperSet U) :
    KernelFamily Declaration Bool where
  kernel d x y := d ∈ U → x = y
  kernel_equivalence d := by
    constructor
    · intro x _
      rfl
    · intro x y hxy hd
      exact (hxy hd).symm
    · intro x y z hxy hyz hd
      exact (hxy hd).trans (hyz hd)
  antitone := by
    intro d e hde x y he hd
    exact he (hU hde hd)

/-- The distinguished unequal pair on the sharpness carrier. -/
def sharpPair : Bool × Bool :=
  (false, true)

/-- Every upper set is exactly the resolver set of its sharp two-state kernel
family. -/
theorem sharpKernel_resolverSet
    (U : Set Declaration)
    (hU : IsUpperSet U) :
    KernelFamily.resolverSet (sharpKernel U hU) sharpPair = U := by
  classical
  ext d
  constructor
  · intro hres
    by_contra hd
    apply hres
    intro hmem
    exact (hd hmem).elim
  · intro hd hkernel
    exact Bool.false_ne_true (hkernel hd)

/-- If a chosen base declaration lies outside the prescribed upper set, then
the sharp family is blind there. -/
theorem sharpKernel_base_blind
    (U : Set Declaration)
    (hU : IsUpperSet U)
    {d₀ : Declaration}
    (hd₀ : d₀ ∉ U) :
    (sharpKernel U hU).Blind sharpPair d₀ := by
  intro hd
  exact (hd₀ hd).elim

end Sharpness

/-! ## Exact order controls -/

namespace Controls

/-- Two Boolean declaration atoms, represented by finite subsets. -/
abbrev Declaration :=
  Finset Bool

/-- The singleton declaration containing the `α` atom. -/
def alphaDeclaration : Declaration :=
  {false}

/-- The singleton declaration containing the `β` atom. -/
def betaDeclaration : Declaration :=
  {true}

/-! ### Unique least resolver -/

/-- The unique-route control resolves exactly when `α` is declared. -/
def uniqueResolvers : Set Declaration :=
  {d | false ∈ d}

theorem uniqueResolvers_isUpperSet :
    IsUpperSet uniqueResolvers := by
  intro d e hde hd
  exact hde hd

def uniqueKernel : KernelFamily Declaration Bool :=
  sharpKernel uniqueResolvers uniqueResolvers_isUpperSet

theorem uniqueKernel_resolverSet :
    KernelFamily.resolverSet uniqueKernel sharpPair =
      uniqueResolvers :=
  sharpKernel_resolverSet
    uniqueResolvers uniqueResolvers_isUpperSet

theorem uniqueResolvers_isLeast :
    IsLeast uniqueResolvers alphaDeclaration := by
  constructor
  · simp [uniqueResolvers, alphaDeclaration]
  · intro d hd
    exact Finset.singleton_subset_iff.mpr hd

theorem uniqueKernel_hasLeast :
    IsLeast
      (KernelFamily.resolverSet uniqueKernel sharpPair)
      alphaDeclaration := by
  rw [uniqueKernel_resolverSet]
  exact uniqueResolvers_isLeast

theorem uniqueKernel_frontier :
    frontier
        (KernelFamily.resolverSet uniqueKernel sharpPair) =
      ({alphaDeclaration} : Set Declaration) :=
  isLeast_iff_frontier_eq_singleton.mp uniqueKernel_hasLeast

/-! ### Two incomparable minima and no least resolver -/

/-- The alternative-route control resolves when either `α` or `β` is
declared. -/
def alternativeResolvers : Set Declaration :=
  {d | false ∈ d ∨ true ∈ d}

theorem alternativeResolvers_isUpperSet :
    IsUpperSet alternativeResolvers := by
  intro d e hde hd
  exact
    hd.imp (fun ha => hde ha) (fun hb => hde hb)

def alternativeKernel : KernelFamily Declaration Bool :=
  sharpKernel
    alternativeResolvers alternativeResolvers_isUpperSet

theorem alternativeKernel_resolverSet :
    KernelFamily.resolverSet alternativeKernel sharpPair =
      alternativeResolvers :=
  sharpKernel_resolverSet
    alternativeResolvers alternativeResolvers_isUpperSet

theorem alpha_minimal_alternative :
    MinimalIn alternativeResolvers alphaDeclaration := by
  constructor
  · simp [alternativeResolvers, alphaDeclaration]
  · intro d hd hda
    change false ∈ d ∨ true ∈ d at hd
    have ha : false ∈ d := by
      rcases hd with ha | hb
      · exact ha
      · have hbad : true ∈ alphaDeclaration := hda hb
        simp [alphaDeclaration] at hbad
    exact Finset.singleton_subset_iff.mpr ha

theorem beta_minimal_alternative :
    MinimalIn alternativeResolvers betaDeclaration := by
  constructor
  · simp [alternativeResolvers, betaDeclaration]
  · intro d hd hdb
    change false ∈ d ∨ true ∈ d at hd
    have hb : true ∈ d := by
      rcases hd with ha | hb
      · have hbad : false ∈ betaDeclaration := hdb ha
        simp [betaDeclaration] at hbad
      · exact hb
    exact Finset.singleton_subset_iff.mpr hb

theorem alternative_frontier :
    frontier alternativeResolvers =
      ({alphaDeclaration, betaDeclaration} :
        Set Declaration) := by
  ext d
  constructor
  · intro hd
    change MinimalIn alternativeResolvers d at hd
    rcases hd.1 with ha | hb
    · have had : alphaDeclaration ≤ d :=
        Finset.singleton_subset_iff.mpr ha
      have hda : d ≤ alphaDeclaration :=
        hd.2 alpha_minimal_alternative.1 had
      have hdeq : d = alphaDeclaration :=
        le_antisymm hda had
      simp [hdeq]
    · have hbd : betaDeclaration ≤ d :=
        Finset.singleton_subset_iff.mpr hb
      have hdb : d ≤ betaDeclaration :=
        hd.2 beta_minimal_alternative.1 hbd
      have hdeq : d = betaDeclaration :=
        le_antisymm hdb hbd
      simp [hdeq]
  · intro hd
    rcases hd with hd | hd
    · simpa [frontier, hd] using
        alpha_minimal_alternative
    · have hdeq : d = betaDeclaration := by
        simpa using hd
      simpa [frontier, hdeq] using
        beta_minimal_alternative

theorem alternativeKernel_frontier :
    frontier
        (KernelFamily.resolverSet alternativeKernel sharpPair) =
      ({alphaDeclaration, betaDeclaration} :
        Set Declaration) := by
  rw [alternativeKernel_resolverSet]
  exact alternative_frontier

theorem alternative_minima_incomparable :
    ¬ alphaDeclaration ≤ betaDeclaration ∧
      ¬ betaDeclaration ≤ alphaDeclaration := by
  constructor
  · intro h
    have hbad : false ∈ betaDeclaration :=
      h (by simp [alphaDeclaration])
    change false ∈ ({true} : Finset Bool) at hbad
    exact Bool.false_ne_true (Finset.mem_singleton.mp hbad)
  · intro h
    have hbad : true ∈ alphaDeclaration :=
      h (by simp [betaDeclaration])
    change true ∈ ({false} : Finset Bool) at hbad
    exact
      Bool.false_ne_true
        (Finset.mem_singleton.mp hbad).symm

theorem alternative_has_no_least :
    ¬ ∃ d, IsLeast alternativeResolvers d := by
  rintro ⟨d, hd⟩
  have hda : d ≤ alphaDeclaration :=
    hd.2 alpha_minimal_alternative.1
  have hdb : d ≤ betaDeclaration :=
    hd.2 beta_minimal_alternative.1
  rcases hd.1 with ha | hb
  · have hbad : false ∈ betaDeclaration := hdb ha
    change false ∈ ({true} : Finset Bool) at hbad
    exact Bool.false_ne_true (Finset.mem_singleton.mp hbad)
  · have hbad : true ∈ alphaDeclaration := hda hb
    change true ∈ ({false} : Finset Bool) at hbad
    exact
      Bool.false_ne_true
        (Finset.mem_singleton.mp hbad).symm

theorem alternativeKernel_has_no_least :
    ¬ ∃ d,
      IsLeast
        (KernelFamily.resolverSet alternativeKernel sharpPair)
        d := by
  rw [alternativeKernel_resolverSet]
  exact alternative_has_no_least

/-! ### No admitted resolver -/

def noResolvers : Set Declaration :=
  ∅

theorem noResolvers_isUpperSet :
    IsUpperSet noResolvers := by
  intro d e _ hd
  exact hd.elim

def noResolverKernel : KernelFamily Declaration Bool :=
  sharpKernel noResolvers noResolvers_isUpperSet

theorem noResolverKernel_resolverSet :
    KernelFamily.resolverSet noResolverKernel sharpPair =
      ∅ := by
  simpa [noResolverKernel, noResolvers] using
    sharpKernel_resolverSet
      noResolvers noResolvers_isUpperSet

theorem noResolverKernel_top_blind :
    noResolverKernel.Blind sharpPair ⊤ :=
  (KernelFamily.noResolver_iff_top_blind
      noResolverKernel sharpPair).mp
    noResolverKernel_resolverSet

/-! ### Nonempty upper set with no minimal element -/

/-- Every integer declaration resolves.  The usual integer order has no
minimal declaration. -/
def integerResolvers : Set ℤ :=
  Set.univ

theorem integerResolvers_isUpperSet :
    IsUpperSet integerResolvers := by
  intro d e _ _
  trivial

def integerKernel : KernelFamily ℤ Bool :=
  sharpKernel integerResolvers integerResolvers_isUpperSet

theorem integerKernel_resolverSet :
    KernelFamily.resolverSet integerKernel sharpPair =
      integerResolvers :=
  sharpKernel_resolverSet
    integerResolvers integerResolvers_isUpperSet

theorem integerResolvers_nonempty :
    integerResolvers.Nonempty :=
  ⟨0, trivial⟩

theorem integerKernel_resolvers_nonempty :
    (KernelFamily.resolverSet integerKernel sharpPair).Nonempty := by
  rw [integerKernel_resolverSet]
  exact integerResolvers_nonempty

theorem integer_frontier_empty :
    frontier integerResolvers = ∅ := by
  ext n
  constructor
  · intro hn
    have hpred : n - 1 ∈ integerResolvers :=
      trivial
    have hpred_le : n - 1 ≤ n := by
      omega
    have hn_le_pred : n ≤ n - 1 :=
      hn.2 hpred hpred_le
    omega
  · intro hn
    exact hn.elim

theorem integerKernel_frontier_empty :
    frontier
        (KernelFamily.resolverSet integerKernel sharpPair) =
      ∅ := by
  rw [integerKernel_resolverSet]
  exact integer_frontier_empty

/-- The declaration order in the preceding control is genuinely not
downward well founded. -/
theorem integer_lt_not_wellFounded :
    ¬ WellFounded ((· < ·) : ℤ → ℤ → Prop) := by
  intro hwf
  letI : WellFoundedLT ℤ := ⟨hwf⟩
  obtain ⟨m, hm⟩ :=
    exists_minimal_of_wellFoundedLT
      (fun _ : ℤ => True) ⟨0, trivial⟩
  have hpred_le : m - 1 ≤ m := by
    omega
  have hm_le_pred : m ≤ m - 1 :=
    hm.2 trivial hpred_le
  omega

end Controls

end VerificationKernel.Mechanics.Inverse
