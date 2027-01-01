import VerificationKernel.Kernel.Composition.SelectedTransition
import VerificationKernel.Kernel.Numerics.ConvexEnclosures

/-! A realized tuple lies in the product of the coordinate images of the admitted set: `RC-G-HULL`'s per-coordinate
form at the kernel's `Realized`. The inclusion is strict in general (`impossible_cartesian_tuple_refused`,
`hull_strict_witness`): a bound proved on the product holds on the realized set and is not the realized set. -/

namespace VerificationKernel.Mechanics.Recovered.JointClosure

variable {X ι : Type*} {Q : ι → Type*}

/-- The owned inclusion at `Realized`: the tie to `joint_subset_coordinates` is in the proof term. -/
theorem realized_subset_coordinates (I : X → Prop) (q : ∀ i, X → Q i) (z : ∀ i, Q i)
    (hz : Realized I q z) :
    z ∈ (Set.univ : Set ι).pi fun i => (fun y : ∀ i, Q i => y i) '' (joint q '' {x | I x}) :=
  joint_subset_coordinates _ hz

/-- The same with each coordinate image written on the admitted set. -/
theorem realized_coordinate_images (I : X → Prop) (q : ∀ i, X → Q i) (z : ∀ i, Q i)
    (hz : Realized I q z) :
    z ∈ (Set.univ : Set ι).pi fun i => (fun x => q i x) '' {x | I x} := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact fun i _ => ⟨x, hx, rfl⟩

end VerificationKernel.Mechanics.Recovered.JointClosure
