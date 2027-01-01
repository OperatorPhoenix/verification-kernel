import Mathlib.Data.Sigma.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Receipt graph: typed results and receipt algebra

Nonlive signatures, `TypedResult` absorbing Kleisli algebra, typed endpoints,
and the categorical `ReceiptAlgebra` interface.
-/

universe uTag uPayload uColor uCarrier uSource uTarget uReceipt uWitness

namespace VerificationKernel.Mechanics.Transport

set_option linter.checkUnivs false in
/-- A doctrine-generic roster of exact nonlive tags and retained payloads. -/
structure NonliveSignature where
  Tag : Type uTag
  Payload : Tag → Type uPayload

/-- Universe-polymorphic empty witness roster. -/
inductive NoWitness : Type uWitness

/-- A typed semantic result: either a LIVE value or an exact tagged nonlive
payload.  There is deliberately no separate exclusion constructor. -/
inductive TypedResult
    (N : NonliveSignature.{uTag, uPayload})
    (Y : Type uTarget) :
    Type (max uTag uPayload uTarget)
  | live (value : Y)
  | nonlive (tag : N.Tag) (payload : N.Payload tag)

namespace TypedResult

/-- Functorial action on the LIVE branch; nonlive outcomes are absorbing. -/
def map
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uTarget}
    {Z : Type uSource}
    (f : Y → Z) :
    TypedResult N Y → TypedResult N Z
  | .live y => .live (f y)
  | .nonlive tag payload => .nonlive tag payload

/-- Absorbing/Kleisli sequencing. -/
def bind
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uTarget}
    {Z : Type uSource}
    (r : TypedResult N Y)
    (k : Y → TypedResult N Z) :
    TypedResult N Z :=
  match r with
  | .live y => k y
  | .nonlive tag payload => .nonlive tag payload

@[simp] theorem map_live
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uTarget}
    {Z : Type uSource}
    (f : Y → Z)
    (y : Y) :
    map f (.live y : TypedResult N Y) = .live (f y) :=
  rfl

@[simp] theorem map_nonlive
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uTarget}
    {Z : Type uSource}
    (f : Y → Z)
    (tag : N.Tag)
    (payload : N.Payload tag) :
    map f (.nonlive tag payload : TypedResult N Y) =
      .nonlive tag payload :=
  rfl

@[simp] theorem map_id
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uTarget}
    (r : TypedResult N Y) :
    map id r = r := by
  cases r <;> rfl

theorem map_comp
    {N : NonliveSignature.{uTag, uPayload}}
    {X : Type uSource}
    {Y : Type uTarget}
    {Z : Type uCarrier}
    (f : X → Y)
    (g : Y → Z)
    (r : TypedResult N X) :
    map (g ∘ f) r = map g (map f r) := by
  cases r <;> rfl

@[simp] theorem bind_live
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uTarget}
    {Z : Type uSource}
    (y : Y)
    (k : Y → TypedResult N Z) :
    bind (.live y) k = k y :=
  rfl

@[simp] theorem bind_nonlive
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uTarget}
    {Z : Type uSource}
    (tag : N.Tag)
    (payload : N.Payload tag)
    (k : Y → TypedResult N Z) :
    bind (.nonlive tag payload) k = .nonlive tag payload :=
  rfl

@[simp] theorem live_bind
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uTarget}
    {Z : Type uSource}
    (y : Y)
    (k : Y → TypedResult N Z) :
    bind (.live y) k = k y :=
  rfl

@[simp] theorem bind_live_identity
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uTarget}
    (r : TypedResult N Y) :
    bind r (fun y => .live y) = r := by
  cases r <;> rfl

theorem bind_assoc
    {N : NonliveSignature.{uTag, uPayload}}
    {X : Type uSource}
    {Y : Type uTarget}
    {Z : Type uCarrier}
    (r : TypedResult N X)
    (f : X → TypedResult N Y)
    (g : Y → TypedResult N Z) :
    bind (bind r f) g =
      bind r (fun x => bind (f x) g) := by
  cases r <;> rfl

theorem map_eq_bind
    {N : NonliveSignature.{uTag, uPayload}}
    {Y : Type uTarget}
    {Z : Type uSource}
    (f : Y → Z)
    (r : TypedResult N Y) :
    map f r = bind r (fun y => .live (f y)) := by
  cases r <;> rfl

end TypedResult

/-- Exact receipt endpoint, kept separate from semantic carrier values. -/
inductive Endpoint
    (N : NonliveSignature.{uTag, uPayload})
    (Color : Type uColor) :
    Type (max uTag uPayload uColor)
  | live (color : Color)
  | nonlive (tag : N.Tag) (payload : N.Payload tag)

/-- Strict dependent receipt algebra.  Composition is available only across
a LIVE intermediate endpoint. -/
structure ReceiptAlgebra
    (N : NonliveSignature.{uTag, uPayload})
    (Color : Type uColor) where
  Receipt : (source : Color) → Endpoint N Color → Type uReceipt
  id : (c : Color) → Receipt c (.live c)
  comp :
    {c d : Color} → {e : Endpoint N Color} →
      Receipt c (.live d) → Receipt d e → Receipt c e
  comp_id_left :
    ∀ {c : Color} {e : Endpoint N Color} (r : Receipt c e),
      comp (id c) r = r
  comp_id_right :
    ∀ {c d : Color} (r : Receipt c (.live d)),
      comp r (id d) = r
  comp_assoc :
    ∀ {c d e : Color} {z : Endpoint N Color}
      (r : Receipt c (.live d))
      (s : Receipt d (.live e))
      (t : Receipt e z),
      comp (comp r s) t = comp r (comp s t)

end VerificationKernel.Mechanics.Transport
