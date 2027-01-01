import VerificationKernel.Mechanics.Transport.CarrierChangingSpan
import Mathlib.Data.Setoid.Basic

/-!
# Strict-atlas state closure/descent interchange

F3 Unit 11, state-set cell only.  A strict atlas consists of literal chart
subsets of one realized carrier, a global future setoid, authored chart
setoids, joint coverage, exact authored overlap compatibility, and the
soundness needed to compare each actual global restriction to its authored
chart law.

The canonical comparison is deliberately a span

```
Quotient authoredGenerated ← Quotient actualGenerated → Quotient global.
```

It is always formed once restriction soundness is supplied.  Its exactness
is equivalent to the two independent state conditions: local recovery and
quotient effectivity.  A direct map between the endpoint quotients is not
assumed at formation, since either orientation needs one of those conditions
before it is even well-defined.

The abstract theorem requires no finiteness or decidability.  It does not
assemble support, topology, algebra, module, frame, value, path, receipt,
provenance, or any complete-packet cell, and it asserts no equipment,
internal distributive law, implementation conformance, adoption, or
scientific evidence.
-/

noncomputable section

open Function

universe uR uI

namespace VerificationKernel.Mechanics.Descent

/-! ## Generic representative-preserving quotient maps -/

/-- The representative-preserving quotient map induced by a setoid
inequality.  This named wrapper keeps the direction visible:
`S ≤ T` induces `R/S → R/T`. -/
abbrev quotientMap
    {R : Type uR}
    {S T : Setoid R}
    (h : S ≤ T) :
    Quotient S → Quotient T :=
  Setoid.map_of_le h

@[simp]
theorem quotientMap_mk
    {R : Type uR}
    {S T : Setoid R}
    (h : S ≤ T)
    (x : R) :
    quotientMap h (Quotient.mk S x) = Quotient.mk T x :=
  rfl

/-- A representative-preserving map between two quotients forms exactly
when the source setoid refines the target setoid.  Failure of this condition
is therefore `UNDEFINED`, not a formed noninvertibility defect. -/
theorem exists_representativePreserving_iff_le
    {R : Type uR}
    (S T : Setoid R) :
    (∃ f : Quotient S → Quotient T,
        ∀ x : R, f (Quotient.mk S x) = Quotient.mk T x) ↔
      S ≤ T := by
  constructor
  · rintro ⟨f, hf⟩ x y hxy
    apply (Quotient.eq).1
    rw [← hf x, ← hf y]
    exact congrArg f ((Quotient.eq).2 hxy)
  · intro h
    exact ⟨quotientMap h, fun _ => rfl⟩

/-- Every representative-preserving quotient map induced by a setoid
inequality is surjective. -/
theorem quotientMap_surjective
    {R : Type uR}
    {S T : Setoid R}
    (h : S ≤ T) :
    Surjective (quotientMap h) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
      exact ⟨Quotient.mk S x, rfl⟩

/-- Injectivity of `R/S → R/T` is exactly the reverse relation inequality. -/
theorem quotientMap_injective_iff
    {R : Type uR}
    {S T : Setoid R}
    (h : S ≤ T) :
    Injective (quotientMap h) ↔ T ≤ S := by
  constructor
  · intro hinj x y hxy
    apply (Quotient.eq).1
    apply hinj
    exact (Quotient.eq).2 hxy
  · intro hrev q q' heq
    induction q using Quotient.inductionOn with
    | _ x =>
        induction q' using Quotient.inductionOn with
        | _ y =>
            apply (Quotient.eq).2
            exact hrev ((Quotient.eq).1 heq)

/-- The induced quotient map is bijective exactly when the two setoids are
equal. -/
theorem quotientMap_bijective_iff
    {R : Type uR}
    {S T : Setoid R}
    (h : S ≤ T) :
    Bijective (quotientMap h) ↔ S = T := by
  constructor
  · intro hb
    exact le_antisymm h ((quotientMap_injective_iff h).1 hb.1)
  · intro heq
    subst T
    exact ⟨(quotientMap_injective_iff le_rfl).2 le_rfl,
      quotientMap_surjective le_rfl⟩

/-- A representative-preserving bijection exists exactly when its endpoint
setoids are equal.  This statement quantifies over the map but never chooses
quotient representatives. -/
theorem exists_bijective_representativePreserving_iff_eq
    {R : Type uR}
    (S T : Setoid R) :
    (∃ f : Quotient S → Quotient T,
        (∀ x : R, f (Quotient.mk S x) = Quotient.mk T x) ∧
        Bijective f) ↔
      S = T := by
  constructor
  · rintro ⟨f, hf, hinj, _⟩
    apply Setoid.ext
    intro x y
    constructor
    · intro hxy
      apply (Quotient.eq).1
      rw [← hf x, ← hf y]
      exact congrArg f ((Quotient.eq).2 hxy)
    · intro hxy
      apply (Quotient.eq).1
      apply hinj
      rw [hf x, hf y]
      exact (Quotient.eq).2 hxy
  · rintro rfl
    exact ⟨id, fun _ => rfl, bijective_id⟩

/-! ## Strict literal atlases -/

/-
An already formed strict state atlas on one realized carrier.

Charts are literal subsets, so their carrier maps are `Subtype.val`.
`overlapCompatible` records strict equality of the authored kernels on every
literal overlap.  `restrictionSound` is the separately supplied formation
condition `Dᵢ ≤ Eᵢ`.  Coverage and overlap compatibility are retained even
though the abstract two-leg span theorem uses only the soundness field.

For nonliteral chart maps, monicity, pullback overlaps, and Cech cocycles
would need separate data; that generalization is outside Unit 11. -/
/-- Literal charts jointly cover the realized carrier. -/
def JointCover
    {R : Type uR}
    {I : Type uI}
    (chart : I → Set R) : Prop :=
  ∀ x : R, ∃ i : I, x ∈ chart i

/-- Authored chart kernels agree exactly when restricted to any literal
overlap.  This named formation predicate can be tested before attempting to
construct a strict atlas. -/
def AuthoredOverlapCompatible
    {R : Type uR}
    {I : Type uI}
    (chart : I → Set R)
    (authored : (i : I) → Setoid (chart i)) : Prop :=
  ∀ (i j : I) (x y : R)
    (hxi : x ∈ chart i) (hyi : y ∈ chart i)
    (hxj : x ∈ chart j) (hyj : y ∈ chart j),
    authored i ⟨x, hxi⟩ ⟨y, hyi⟩ ↔
      authored j ⟨x, hxj⟩ ⟨y, hyj⟩

/-- An already formed strict state atlas on one realized carrier.

Its literal charts, joint cover, strict authored overlap agreement, global
kernel, authored local kernels, and restriction soundness are all explicit
formation data. -/
structure StrictStateAtlas
    (R : Type uR)
    (I : Type uI) where
  chart : I → Set R
  global : Setoid R
  authored : (i : I) → Setoid (chart i)
  cover : JointCover chart
  overlapCompatible : AuthoredOverlapCompatible chart authored
  restrictionSound :
    ∀ (i : I) ⦃x y : chart i⦄,
      global x.1 y.1 → authored i x y

namespace StrictStateAtlas

variable
    {R : Type uR}
    {I : Type uI}
    (P : StrictStateAtlas R I)

/-- The actual restriction `Dᵢ` of the global future setoid to chart `i`. -/
def actual (i : I) : Setoid (P.chart i) :=
  VerificationKernel.Mechanics.Transport.pullbackSetoid
    (fun x : P.chart i => x.1) P.global

/-- The supplied formation condition, restated as the setoid inequality
`Dᵢ ≤ Eᵢ`. -/
theorem actual_le_local (i : I) :
    P.actual i ≤ P.authored i :=
  fun _ _ h => P.restrictionSound i h

/-- Push a family of chart relations to the common realized carrier. -/
def Push
    (L : (i : I) → Setoid (P.chart i))
    (x y : R) : Prop :=
  ∃ (i : I) (a b : P.chart i),
    L i a b ∧ a.1 = x ∧ b.1 = y

/-- Equivalence closure on the realized carrier of pushed chart relations. -/
def Gen
    (L : (i : I) → Setoid (P.chart i)) :
    Setoid R :=
  Relation.EqvGen.setoid (P.Push L)

/-- The global equivalence `A` generated by actual chart restrictions. -/
def actualGenerated : Setoid R :=
  P.Gen P.actual

/-- The global equivalence `B` generated by authored chart kernels. -/
def authoredGenerated : Setoid R :=
  P.Gen P.authored

/-- Pointwise enlargement of chart relations enlarges their pushed
relations. -/
theorem push_mono
    {L M : (i : I) → Setoid (P.chart i)}
    (h : ∀ i, L i ≤ M i) :
    P.Push L ≤ P.Push M := by
  intro x y hxy
  rcases hxy with ⟨i, a, b, hab, ha, hb⟩
  exact ⟨i, a, b, h i hab, ha, hb⟩

/-- Pointwise enlargement of chart relations enlarges their generated
global setoids. -/
theorem gen_mono
    {L M : (i : I) → Setoid (P.chart i)}
    (h : ∀ i, L i ≤ M i) :
    P.Gen L ≤ P.Gen M :=
  Relation.EqvGen.mono (P.push_mono h)

/-- To bound a generated chart relation by a setoid, it suffices to bound
each pushed generator. -/
theorem gen_le_of_push_le
    {L : (i : I) → Setoid (P.chart i)}
    {T : Setoid R}
    (h : P.Push L ≤ T.r) :
    P.Gen L ≤ T := by
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
      exact h x y hxy
  | refl x =>
      exact T.refl x
  | symm x y _ ih =>
      exact T.symm ih
  | trans x y z _ _ hxy hyz =>
      exact T.trans hxy hyz

/-- Restriction soundness gives `A ≤ B`. -/
theorem actualGenerated_le_authoredGenerated :
    P.actualGenerated ≤ P.authoredGenerated :=
  P.gen_mono P.actual_le_local

/-- Every actual generator is a genuine global equality, hence `A ≤ G`
without local recovery or quotient effectivity. -/
theorem actualGenerated_le_global :
    P.actualGenerated ≤ P.global := by
  apply P.gen_le_of_push_le
  intro x y hxy
  rcases hxy with ⟨i, a, b, hab, rfl, rfl⟩
  exact hab

/-! ## Chartwise recovery diagnostics -/

/-- The representative-preserving chart comparison `Rᵢ/Dᵢ → Rᵢ/Eᵢ`. -/
def chartMap (i : I) :
    Quotient (P.actual i) → Quotient (P.authored i) :=
  quotientMap (P.actual_le_local i)

@[simp]
theorem chartMap_mk (i : I) (x : P.chart i) :
    P.chartMap i (Quotient.mk (P.actual i) x) =
      Quotient.mk (P.authored i) x :=
  rfl

/-- A chart comparison is injective exactly when that chart has local
recovery. -/
theorem chartMap_injective_iff (i : I) :
    Injective (P.chartMap i) ↔ P.actual i = P.authored i := by
  change Injective (quotientMap (P.actual_le_local i)) ↔ _
  rw [quotientMap_injective_iff]
  exact ⟨fun h => le_antisymm (P.actual_le_local i) h,
    fun h => h ▸ le_rfl⟩

/-- A chart comparison is bijective exactly when that chart has local
recovery. -/
theorem chartMap_bijective_iff (i : I) :
    Bijective (P.chartMap i) ↔ P.actual i = P.authored i :=
  quotientMap_bijective_iff (P.actual_le_local i)

/-- Exact local recovery on every chart. -/
def LocalRecovery : Prop :=
  ∀ i : I, P.actual i = P.authored i

/-- Simultaneous chartwise bijectivity is exactly local recovery. -/
theorem all_chartMaps_bijective_iff :
    (∀ i : I, Bijective (P.chartMap i)) ↔ P.LocalRecovery := by
  simp only [LocalRecovery, P.chartMap_bijective_iff]

/-! ## Canonical two-leg state-comparison span -/

/-- The authored-local leg `R/A → R/B`. -/
def localLeg :
    Quotient P.actualGenerated → Quotient P.authoredGenerated :=
  quotientMap P.actualGenerated_le_authoredGenerated

/-- The global-effectivity leg `R/A → R/G`. -/
def effectivityLeg :
    Quotient P.actualGenerated → Quotient P.global :=
  quotientMap P.actualGenerated_le_global

@[simp]
theorem localLeg_mk (x : R) :
    P.localLeg (Quotient.mk P.actualGenerated x) =
      Quotient.mk P.authoredGenerated x :=
  rfl

@[simp]
theorem effectivityLeg_mk (x : R) :
    P.effectivityLeg (Quotient.mk P.actualGenerated x) =
      Quotient.mk P.global x :=
  rfl

/-- Both legs are always surjective once the strict atlas is formed. -/
theorem localLeg_surjective :
    Surjective P.localLeg :=
  quotientMap_surjective P.actualGenerated_le_authoredGenerated

theorem effectivityLeg_surjective :
    Surjective P.effectivityLeg :=
  quotientMap_surjective P.actualGenerated_le_global

/-- Exactness of the always-formed state comparison span. -/
def ExactStateSpan : Prop :=
  Bijective P.localLeg ∧ Bijective P.effectivityLeg

/-- Quotient effectivity using the actual restrictions. -/
def QuotientEffective : Prop :=
  P.actualGenerated = P.global

/-- The left span leg is bijective exactly when `A = B`. -/
theorem localLeg_bijective_iff :
    Bijective P.localLeg ↔
      P.actualGenerated = P.authoredGenerated :=
  quotientMap_bijective_iff P.actualGenerated_le_authoredGenerated

/-- The right span leg is bijective exactly when the actual chart
restrictions generate the global future law. -/
theorem effectivityLeg_bijective_iff :
    Bijective P.effectivityLeg ↔ P.QuotientEffective := by
  exact quotientMap_bijective_iff P.actualGenerated_le_global

/-! ## The nontrivial recovery theorem -/

/-- An authored chart edge pushes to the authored generated setoid. -/
theorem local_edge_le_authoredGenerated
    (i : I)
    {a b : P.chart i}
    (hab : P.authored i a b) :
    P.authoredGenerated a.1 b.1 := by
  exact Relation.EqvGen.rel _ _
    ⟨i, a, b, hab, rfl, rfl⟩

/-- Equality `A = B` retains all chartwise recovery information. -/
theorem localRecovery_of_generated_eq
    (hAB : P.actualGenerated = P.authoredGenerated) :
    P.LocalRecovery := by
  intro i
  apply le_antisymm (P.actual_le_local i)
  intro a b hab
  change P.global a.1 b.1
  apply P.actualGenerated_le_global
  rw [hAB]
  exact P.local_edge_le_authoredGenerated i hab

/-- Local recovery identifies the actual and authored generated relations. -/
theorem generated_eq_of_localRecovery
    (hLR : P.LocalRecovery) :
    P.actualGenerated = P.authoredGenerated := by
  apply le_antisymm P.actualGenerated_le_authoredGenerated
  apply P.gen_mono
  intro i
  rw [← hLR i]

/-- The global left leg is exact exactly when every chart recovers its actual
global restriction. -/
theorem generated_eq_iff_localRecovery :
    P.actualGenerated = P.authoredGenerated ↔ P.LocalRecovery :=
  ⟨P.localRecovery_of_generated_eq, P.generated_eq_of_localRecovery⟩

/-- Equivalent legwise form of the local-recovery theorem. -/
theorem localLeg_bijective_iff_localRecovery :
    Bijective P.localLeg ↔ P.LocalRecovery := by
  rw [P.localLeg_bijective_iff, P.generated_eq_iff_localRecovery]

/-! ## Exact state-cell interchange -/

/-- The canonical state span is exact exactly when local recovery and
quotient effectivity both hold. -/
theorem exactStateSpan_iff :
    P.ExactStateSpan ↔ P.LocalRecovery ∧ P.QuotientEffective := by
  rw [ExactStateSpan, P.localLeg_bijective_iff_localRecovery,
    P.effectivityLeg_bijective_iff]

/-- Under exactness, the authored endpoint relation equals the global
relation. -/
theorem authoredGenerated_eq_global
    (hLR : P.LocalRecovery)
    (hQE : P.QuotientEffective) :
    P.authoredGenerated = P.global := by
  calc
    P.authoredGenerated = P.actualGenerated :=
      (P.generated_eq_of_localRecovery hLR).symm
    _ = P.global := hQE

/-! ## Endpoint orientations and canonical exact equivalence -/

/-- Formation criterion for the source-oriented endpoint comparison
`R/G → R/B`.  It is not assumed merely because the two-leg span exists. -/
theorem exists_globalToAuthored_iff :
    (∃ f : Quotient P.global → Quotient P.authoredGenerated,
        ∀ x : R,
          f (Quotient.mk P.global x) =
            Quotient.mk P.authoredGenerated x) ↔
      P.global ≤ P.authoredGenerated :=
  exists_representativePreserving_iff_le P.global P.authoredGenerated

/-- Formation criterion for the reverse endpoint comparison
`R/B → R/G`. -/
theorem exists_authoredToGlobal_iff :
    (∃ f : Quotient P.authoredGenerated → Quotient P.global,
        ∀ x : R,
          f (Quotient.mk P.authoredGenerated x) =
            Quotient.mk P.global x) ↔
      P.authoredGenerated ≤ P.global :=
  exists_representativePreserving_iff_le P.authoredGenerated P.global

/-- Under quotient effectivity, the source-oriented endpoint map
`R/G → R/B` is formed. -/
def globalToAuthored
    (hQE : P.QuotientEffective) :
    Quotient P.global → Quotient P.authoredGenerated :=
  quotientMap (hQE ▸ P.actualGenerated_le_authoredGenerated)

/-- Under local recovery, the reverse endpoint map `R/B → R/G` is formed. -/
def authoredToGlobal
    (hLR : P.LocalRecovery) :
    Quotient P.authoredGenerated → Quotient P.global :=
  quotientMap ((P.generated_eq_of_localRecovery hLR).symm ▸
    P.actualGenerated_le_global)

@[simp]
theorem globalToAuthored_mk
    (hQE : P.QuotientEffective)
    (x : R) :
    P.globalToAuthored hQE (Quotient.mk P.global x) =
      Quotient.mk P.authoredGenerated x :=
  rfl

@[simp]
theorem authoredToGlobal_mk
    (hLR : P.LocalRecovery)
    (x : R) :
    P.authoredToGlobal hLR (Quotient.mk P.authoredGenerated x) =
      Quotient.mk P.global x :=
  rfl

/-- Once quotient effectivity forms the source-oriented endpoint map, its
injectivity is exactly local recovery. -/
theorem globalToAuthored_injective_iff
    (hQE : P.QuotientEffective) :
    Injective (P.globalToAuthored hQE) ↔ P.LocalRecovery := by
  change Injective (quotientMap _) ↔ _
  rw [quotientMap_injective_iff]
  constructor
  · intro hBG
    apply P.localRecovery_of_generated_eq
    apply le_antisymm P.actualGenerated_le_authoredGenerated
    rw [hQE]
    exact hBG
  · intro hLR
    rw [← P.generated_eq_of_localRecovery hLR, hQE]

/-- Once local recovery forms the reverse endpoint map, its injectivity is
exactly quotient effectivity. -/
theorem authoredToGlobal_injective_iff
    (hLR : P.LocalRecovery) :
    Injective (P.authoredToGlobal hLR) ↔ P.QuotientEffective := by
  change Injective (quotientMap _) ↔ _
  rw [quotientMap_injective_iff]
  constructor
  · intro hGB
    apply le_antisymm P.actualGenerated_le_global
    rw [P.generated_eq_of_localRecovery hLR]
    exact hGB
  · intro hQE
    rw [← P.generated_eq_of_localRecovery hLR, hQE]

/-- The source-oriented representative-preserving endpoint map exists and
is bijective exactly under local recovery plus quotient effectivity. -/
theorem exists_bijective_globalToAuthored_iff :
    (∃ f : Quotient P.global → Quotient P.authoredGenerated,
        (∀ x : R,
          f (Quotient.mk P.global x) =
            Quotient.mk P.authoredGenerated x) ∧
        Bijective f) ↔
      P.LocalRecovery ∧ P.QuotientEffective := by
  rw [exists_bijective_representativePreserving_iff_eq]
  constructor
  · intro hGB
    have hBG : P.authoredGenerated ≤ P.global := by
      rw [hGB]
    have hLR : P.LocalRecovery := by
      intro i
      apply le_antisymm (P.actual_le_local i)
      intro a b hab
      change P.global a.1 b.1
      exact hBG (P.local_edge_le_authoredGenerated i hab)
    refine ⟨hLR, ?_⟩
    exact (P.generated_eq_of_localRecovery hLR).trans hGB.symm
  · rintro ⟨hLR, hQE⟩
    exact (P.authoredGenerated_eq_global hLR hQE).symm

/-- Under exactness, the endpoint quotients are canonically equivalent.
Both directions are quotient lifts of the identity representative; no
representative selector is introduced. -/
def exactEndpointEquiv
    (hLR : P.LocalRecovery)
    (hQE : P.QuotientEffective) :
    Quotient P.global ≃ Quotient P.authoredGenerated where
  toFun := P.globalToAuthored hQE
  invFun := P.authoredToGlobal hLR
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => rfl

@[simp]
theorem exactEndpointEquiv_mk
    (hLR : P.LocalRecovery)
    (hQE : P.QuotientEffective)
    (x : R) :
    P.exactEndpointEquiv hLR hQE (Quotient.mk P.global x) =
      Quotient.mk P.authoredGenerated x :=
  rfl

end StrictStateAtlas

end VerificationKernel.Mechanics.Descent
