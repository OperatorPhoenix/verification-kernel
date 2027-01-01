import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Sets.Opens

/-!
# Open-domain partial frame pullbacks

F4 Unit 3, infinitary partial-operation layer.  A partial pullback lands in
the principal ideal below its declared source domain.  Consequently its
preservation of frame top says exactly that target top pulls back to the
actual domain, while finite meets and arbitrary joins are preserved without
turning an open-domain operation into a total map.

The second half constructs the pullback carried by an actual continuous map
whose domain is open.  It uses the exact equivalence between opens of an open
subtype and the principal ideal below that open.  No converse spatiality claim
is made for arbitrary frame homomorphisms.
-/

noncomputable section

open Function Order Set Topology TopologicalSpace

universe uS uM uT uX uY uZ

namespace VerificationKernel.Mechanics.Topology

/-! ## Abstract partial frame pullbacks -/

/-- An infinitary partial pullback from a target frame into a source frame.
The codomain of `pull` is the lower interval below the actual source domain,
so preservation of relative top is the exact domain law. -/
structure PartialFramePullback
    (Src : Type uS)
    (Tgt : Type uT)
    [Frame Src]
    [Frame Tgt] where
  domain : Src
  pull : FrameHom Tgt (Set.Iic domain)

namespace PartialFramePullback

variable
    {Src : Type uS}
    {Mid : Type uM}
    {Tgt : Type uT}
    [Frame Src]
    [Frame Mid]
    [Frame Tgt]

instance instFunLike :
    FunLike (PartialFramePullback Src Tgt) Tgt Src where
  coe P U := (P.pull U).1
  coe_injective P Q h := by
    cases P with
    | mk PD PP =>
        cases Q with
        | mk QD QP =>
            have domainEq : PD = QD := by
              have atTop := congrFun h (⊤ : Tgt)
              change (PP ⊤).1 = (QP ⊤).1 at atTop
              simpa using atTop
            subst QD
            congr
            apply FrameHom.ext
            intro U
            apply Subtype.ext
            exact congrFun h U

/-- Pointwise equality determines a partial frame pullback, including its
domain because the domain is the pullback of frame top. -/
@[ext]
theorem ext
    {P Q : PartialFramePullback Src Tgt}
    (h : ∀ U, P U = Q U) :
    P = Q :=
  DFunLike.ext P Q h

@[simp]
theorem apply_bot
    (P : PartialFramePullback Src Tgt) :
    P (⊥ : Tgt) = (⊥ : Src) := by
  exact congrArg Subtype.val (map_bot P.pull)

@[simp]
theorem apply_top
    (P : PartialFramePullback Src Tgt) :
    P (⊤ : Tgt) = P.domain := by
  exact congrArg Subtype.val (map_top P.pull)

@[simp]
theorem apply_inf
    (P : PartialFramePullback Src Tgt)
    (U V : Tgt) :
    P (U ⊓ V) = P U ⊓ P V := by
  exact congrArg Subtype.val (map_inf P.pull U V)

@[simp]
theorem apply_iSup
    (P : PartialFramePullback Src Tgt)
    {ι : Sort*}
    (U : ι → Tgt) :
    P (⨆ i, U i) = ⨆ i, P (U i) := by
  change
    (P.pull (⨆ i, U i)).1 =
      ⨆ i, (P.pull (U i)).1
  simpa only [Set.Iic.coe_iSup] using
    congrArg Subtype.val (map_iSup P.pull U)

/-- The image of every target open lies below the declared source domain. -/
theorem apply_le_domain
    (P : PartialFramePullback Src Tgt)
    (U : Tgt) :
    P U ≤ P.domain :=
  (P.pull U).2

theorem monotone
    (P : PartialFramePullback Src Tgt) :
    Monotone P :=
  OrderHomClass.mono P.pull

/-- Restrict a partial pullback below a selected target element.  This is the
relative-frame compositor: its top is `E`, and its image top is exactly
`P E`. -/
def pullbackBelow
    (P : PartialFramePullback Src Mid)
    (E : Mid) :
    FrameHom (Set.Iic E) (Set.Iic (P E)) where
  toFun U :=
    ⟨P U.1, PartialFramePullback.monotone P U.2⟩
  map_inf' U V := by
    apply Subtype.ext
    exact P.apply_inf U.1 V.1
  map_top' := by
    apply Subtype.ext
    rfl
  map_sSup' S := by
    apply Subtype.ext
    let f : Set.Iic E → Set.Iic (P E) :=
      fun U =>
        ⟨P U.1, PartialFramePullback.monotone P U.2⟩
    change
      P (↑(sSup S) : Mid) =
        (↑(sSup (f '' S)) : Src)
    rw [Set.Iic.coe_sSup, Set.Iic.coe_sSup]
    change
      (P.pull (sSup (Subtype.val '' S : Set Mid))).1 =
        sSup (Subtype.val '' (f '' S) : Set Src)
    have mapped :
        P.pull (sSup (Subtype.val '' S : Set Mid)) =
          sSup (P.pull '' (Subtype.val '' S : Set Mid)) :=
      map_sSup P.pull (Subtype.val '' S : Set Mid)
    rw [mapped, Set.Iic.coe_sSup]
    congr 1
    ext W
    constructor
    · rintro ⟨V, hV, rfl⟩
      rcases hV with ⟨m, hm, rfl⟩
      rcases hm with ⟨U, hUS, rfl⟩
      exact ⟨f U, ⟨U, hUS, rfl⟩, rfl⟩
    · rintro ⟨V, ⟨U, hUS, rfl⟩, rfl⟩
      exact
        ⟨P.pull U.1,
          ⟨U.1, ⟨U, hUS, rfl⟩, rfl⟩,
          rfl⟩

@[simp]
theorem pullbackBelow_apply
    (P : PartialFramePullback Src Mid)
    (E : Mid)
    (U : Set.Iic E) :
    (P.pullbackBelow E U).1 = P U.1 :=
  rfl

/-- Full-domain identity partial frame pullback. -/
def id
    (L : Type uS)
    [Frame L] :
    PartialFramePullback L L where
  domain := ⊤
  pull :=
    { toFun := fun U => ⟨U, le_top⟩
      map_inf' := fun _ _ => rfl
      map_top' := rfl
      map_sSup' := by
        intro S
        apply Subtype.ext
        simp only [Set.Iic.coe_sSup]
        congr 1
        ext U
        simp }

@[simp]
theorem id_domain
    (L : Type uS)
    [Frame L] :
    (id L).domain = ⊤ :=
  rfl

@[simp]
theorem id_apply
    (L : Type uS)
    [Frame L]
    (U : L) :
    id L U = U :=
  rfl

/-- Contravariant composition with the exact composite source domain. -/
def comp
    (P : PartialFramePullback Src Mid)
    (Q : PartialFramePullback Mid Tgt) :
    PartialFramePullback Src Tgt where
  domain := P Q.domain
  pull := (P.pullbackBelow Q.domain).comp Q.pull

@[simp]
theorem comp_domain
    (P : PartialFramePullback Src Mid)
    (Q : PartialFramePullback Mid Tgt) :
    (P.comp Q).domain = P Q.domain :=
  rfl

@[simp]
theorem comp_apply
    (P : PartialFramePullback Src Mid)
    (Q : PartialFramePullback Mid Tgt)
    (U : Tgt) :
    P.comp Q U = P (Q U) :=
  rfl

/-- The exact composite domain is the first domain intersected with the
pullback of the second.  The meet is explicit even though the relative
codomain already guarantees the second factor lies below the first. -/
theorem comp_domain_eq_inf
    (P : PartialFramePullback Src Mid)
    (Q : PartialFramePullback Mid Tgt) :
    (P.comp Q).domain = P.domain ⊓ P Q.domain := by
  rw [comp_domain]
  exact (inf_eq_right.mpr (P.apply_le_domain Q.domain)).symm

@[simp]
theorem id_comp
    (P : PartialFramePullback Src Tgt) :
    (id Src).comp P = P := by
  ext U
  rfl

@[simp]
theorem comp_id
    (P : PartialFramePullback Src Tgt) :
    P.comp (id Tgt) = P := by
  ext U
  rfl

@[simp]
theorem comp_assoc
    (P : PartialFramePullback Src Mid)
    (Q : PartialFramePullback Mid Tgt)
    {Last : Type*}
    [Frame Last]
    (R : PartialFramePullback Tgt Last) :
    (P.comp Q).comp R = P.comp (Q.comp R) := by
  ext U
  rfl

end PartialFramePullback

/-! ## Opens of an open subtype -/

/-- Opens of an open subtype are exactly the opens of the ambient space lying
below that domain.  The forward map is the image under subtype inclusion; the
inverse is preimage. -/
def openSubtypeIicOrderIso
    {X : Type uX}
    [TopologicalSpace X]
    (D : Opens X) :
    Opens D ≃o Set.Iic D where
  toFun U :=
    ⟨⟨Subtype.val '' (U : Set D),
        D.isOpen.isOpenMap_subtype_val _ U.isOpen⟩,
      by
        rintro x ⟨y, -, rfl⟩
        exact y.2⟩
  invFun V :=
    Opens.comap
      ⟨(Subtype.val : D → X), continuous_subtype_val⟩
      V.1
  left_inv U := by
    apply Opens.ext
    ext x
    simp
  right_inv V := by
    apply Subtype.ext
    apply Opens.ext
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, V.2 hx⟩, hx, rfl⟩
  map_rel_iff' := by
    intro U V
    change
      (Subtype.val '' (U : Set D) ⊆ Subtype.val '' (V : Set D)) ↔
        (U : Set D) ⊆ V
    constructor
    · intro h x hx
      rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, equality⟩
      exact Subtype.ext equality ▸ hy
    · intro h x hx
      rcases hx with ⟨y, hy, rfl⟩
      exact ⟨y, h hy, rfl⟩

/-- The frame homomorphism underlying `openSubtypeIicOrderIso`. -/
def openSubtypeIicFrameHom
    {X : Type uX}
    [TopologicalSpace X]
    (D : Opens X) :
    FrameHom (Opens D) (Set.Iic D) where
  toFun := openSubtypeIicOrderIso D
  map_inf' U V := (openSubtypeIicOrderIso D).map_inf U V
  map_top' := (openSubtypeIicOrderIso D).map_top
  map_sSup' S := by
    apply Subtype.ext
    apply Opens.ext
    ext x
    simp

@[simp]
theorem openSubtypeIicFrameHom_apply
    {X : Type uX}
    [TopologicalSpace X]
    (D : Opens X)
    (U : Opens D) :
    openSubtypeIicFrameHom D U = openSubtypeIicOrderIso D U :=
  rfl

/-! ## Spatial open-domain maps -/

/-- A typed continuous partial map with an actual open source domain. -/
structure TypedPartialOpenMap
    (X : Type uX)
    (Y : Type uY)
    [TopologicalSpace X]
    [TopologicalSpace Y] where
  domain : Opens X
  map : C(domain, Y)

namespace TypedPartialOpenMap

variable
    {X : Type uX}
    {Y : Type uY}
    {Z : Type uZ}
    [TopologicalSpace X]
    [TopologicalSpace Y]
    [TopologicalSpace Z]

/-- Literal inverse image in the open-domain subtype. -/
def inverseImage
    (G : TypedPartialOpenMap X Y) :
    FrameHom (Opens Y) (Opens G.domain) :=
  Opens.comap G.map

/-- The spatial partial-frame pullback. -/
def pullback
    (G : TypedPartialOpenMap X Y) :
    PartialFramePullback (Opens X) (Opens Y) where
  domain := G.domain
  pull := (openSubtypeIicFrameHom G.domain).comp G.inverseImage

@[simp]
theorem pullback_domain
    (G : TypedPartialOpenMap X Y) :
    G.pullback.domain = G.domain :=
  rfl

@[simp]
theorem pullback_apply
    (G : TypedPartialOpenMap X Y)
    (U : Opens Y) :
    G.pullback U =
      (openSubtypeIicOrderIso G.domain (G.inverseImage U)).1 :=
  rfl

/-- Membership in a spatial pullback is literal membership in the domain
followed by membership of the image in the target open. -/
theorem mem_pullback
    (G : TypedPartialOpenMap X Y)
    (U : Opens Y)
    (x : X) :
    x ∈ G.pullback U ↔
      ∃ hx : x ∈ G.domain, G.map ⟨x, hx⟩ ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, hU⟩
    exact ⟨⟨x, hx⟩, hU, rfl⟩

/-- The total identity open-domain map. -/
def id
    (X : Type uX)
    [TopologicalSpace X] :
    TypedPartialOpenMap X X where
  domain := ⊤
  map :=
    ⟨Subtype.val, continuous_subtype_val⟩

@[simp]
theorem id_domain
    (X : Type uX)
    [TopologicalSpace X] :
    (id X).domain = ⊤ :=
  rfl

@[simp]
theorem pullback_id
    (X : Type uX)
    [TopologicalSpace X] :
    (id X).pullback =
      PartialFramePullback.id (Opens X) := by
  apply PartialFramePullback.ext
  intro U
  apply Opens.ext
  ext x
  change x ∈ (id X).pullback U ↔ x ∈ U
  rw [TypedPartialOpenMap.mem_pullback]
  constructor
  · rintro ⟨_, hU⟩
    change x ∈ U at hU
    exact hU
  · intro hU
    refine ⟨Opens.mem_top x, ?_⟩
    change x ∈ U
    exact hU

/-- The exact open source domain of spatial partial composition. -/
def compDomain
    (G : TypedPartialOpenMap X Y)
    (H : TypedPartialOpenMap Y Z) :
    Opens X :=
  G.pullback H.domain

/-- Inclusion of the composite domain into the first operation's domain. -/
def compDomainInclusion
    (G : TypedPartialOpenMap X Y)
    (H : TypedPartialOpenMap Y Z) :
    C(G.compDomain H, G.domain) :=
  ⟨fun x => ⟨x.1, G.pullback.apply_le_domain H.domain x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The first operation, restricted to the exact composite domain, lands in
the second operation's domain. -/
def compIntoSecondDomain
    (G : TypedPartialOpenMap X Y)
    (H : TypedPartialOpenMap Y Z) :
    C(G.compDomain H, H.domain) where
  toFun x :=
    ⟨G.map (G.compDomainInclusion H x),
      (G.mem_pullback H.domain x.1).1 x.2 |>.choose_spec⟩
  continuous_toFun :=
    (G.map.continuous.comp (G.compDomainInclusion H).continuous).subtype_mk _

/-- Legal composition of typed open-domain partial maps. -/
def comp
    (G : TypedPartialOpenMap X Y)
    (H : TypedPartialOpenMap Y Z) :
    TypedPartialOpenMap X Z where
  domain := G.compDomain H
  map := H.map.comp (G.compIntoSecondDomain H)

@[simp]
theorem comp_domain
    (G : TypedPartialOpenMap X Y)
    (H : TypedPartialOpenMap Y Z) :
    (G.comp H).domain = G.pullback H.domain :=
  rfl

/-- Spatial inverse images agree exactly with abstract relative-frame
composition. -/
@[simp]
theorem pullback_comp
    (G : TypedPartialOpenMap X Y)
    (H : TypedPartialOpenMap Y Z) :
    (G.comp H).pullback = G.pullback.comp H.pullback := by
  apply PartialFramePullback.ext
  intro U
  apply Opens.ext
  ext x
  constructor
  · intro hx
    rcases ((G.comp H).mem_pullback U x).1 hx with ⟨hxGH, hxU⟩
    have hxG :
        x ∈ G.domain :=
      G.pullback.apply_le_domain H.domain hxGH
    have hxH :
        G.map ⟨x, hxG⟩ ∈ H.domain :=
      (G.mem_pullback H.domain x).1 hxGH |>.choose_spec
    apply (G.mem_pullback (H.pullback U) x).2
    refine ⟨hxG, ?_⟩
    apply (H.mem_pullback U (G.map ⟨x, hxG⟩)).2
    refine ⟨hxH, ?_⟩
    have sourceEq :
        G.compIntoSecondDomain H ⟨x, hxGH⟩ =
          ⟨G.map ⟨x, hxG⟩, hxH⟩ := by
      apply Subtype.ext
      apply congrArg G.map
      apply Subtype.ext
      rfl
    change H.map (G.compIntoSecondDomain H ⟨x, hxGH⟩) ∈ U at hxU
    rwa [sourceEq] at hxU
  · intro hx
    rcases (G.mem_pullback (H.pullback U) x).1 hx with ⟨hxG, hxHU⟩
    rcases (H.mem_pullback U (G.map ⟨x, hxG⟩)).1 hxHU with
      ⟨hxH, hxU⟩
    have hxGH :
        x ∈ G.pullback H.domain :=
      (G.mem_pullback H.domain x).2 ⟨hxG, hxH⟩
    apply ((G.comp H).mem_pullback U x).2
    refine ⟨hxGH, ?_⟩
    have sourceEq :
        G.compIntoSecondDomain H ⟨x, hxGH⟩ =
          ⟨G.map ⟨x, hxG⟩, hxH⟩ := by
      apply Subtype.ext
      apply congrArg G.map
      apply Subtype.ext
      rfl
    change H.map (G.compIntoSecondDomain H ⟨x, hxGH⟩) ∈ U
    rwa [sourceEq]

end TypedPartialOpenMap

end VerificationKernel.Mechanics.Topology
