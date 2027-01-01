import VerificationKernel.Kernel.Consumer.TerminalRead

/-! Joint observations of two affine reads of the same encoded original. -/

namespace VerificationKernel.Mechanics.Recovered.SharedProjectionTransport

variable {H S T X : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]

/-- Crossing two chart pairs with different second reads gives a pair outside the graph. -/
theorem crossed_pair_not_realized (A : H →ₗ[ℝ] S) (B : H →ₗ[ℝ] T) (K : S →ₗ[ℝ] H)
    (undo : Function.LeftInverse K A) (P : H → Prop) (bs : S) (bt : T) (h₁ h₂ : H) (hne : B h₁ ≠ B h₂) :
    ¬ ∃ h, P h ∧ A h₁ + bs = A h + bs ∧ B h₂ + bt = B h + bt := by
  rw [chart_graph A B K undo P]
  rintro ⟨-, -, ht⟩
  have cancel : A h₁ + bs - bs = A h₁ := by abel
  rw [cancel, undo h₁] at ht
  exact hne (add_right_cancel ht).symm

/-- Each coordinate of the crossed pair is realized, so the pair lies in the product
of the coordinate images, and the pair itself is not realized. The hull is strictly larger than the graph wherever two
admitted hidden states have different second reads. -/
theorem chart_strict_witness (A : H →ₗ[ℝ] S) (B : H →ₗ[ℝ] T) (K : S →ₗ[ℝ] H)
    (undo : Function.LeftInverse K A) (P : H → Prop) (bs : S) (bt : T) (h₁ h₂ : H)
    (hp₁ : P h₁) (hp₂ : P h₂) (hne : B h₁ ≠ B h₂) :
    (∃ h, P h ∧ A h₁ + bs = A h + bs) ∧ (∃ h, P h ∧ B h₂ + bt = B h + bt) ∧
      ¬ ∃ h, P h ∧ A h₁ + bs = A h + bs ∧ B h₂ + bt = B h + bt :=
  ⟨⟨h₁, hp₁, rfl⟩, ⟨h₂, hp₂, rfl⟩, crossed_pair_not_realized A B K undo P bs bt h₁ h₂ hne⟩

/-- With P the image of the encoder (a hidden state is admitted exactly when an original
produces it), the pair is realized by an original exactly when it is on the graph and the decoded state is one an
original produces. -/
theorem original_graph (enc : X → H) (A : H →ₗ[ℝ] S) (B : H →ₗ[ℝ] T) (K : S →ₗ[ℝ] H)
    (undo : Function.LeftInverse K A) (s bs : S) (t bt : T) :
    (∃ x, s = A (enc x) + bs ∧ t = B (enc x) + bt) ↔
      (∃ x, enc x = K (s-bs)) ∧ A (K (s-bs)) = s-bs ∧ t = B (K (s-bs)) + bt := by
  have g := chart_graph A B K undo (fun h => ∃ x, enc x = h) s bs t bt
  constructor
  · rintro ⟨x, hs, ht⟩
    exact g.mp ⟨enc x, ⟨x, rfl⟩, hs, ht⟩
  · intro h
    obtain ⟨_, ⟨x, rfl⟩, hs, ht⟩ := g.mpr h
    exact ⟨x, hs, ht⟩

/-- With P an outer relaxation of the encoder's image (every original's state satisfies it: a
rectifier cone, a range), an original's pair satisfies the graph conditions, and nothing here gives the converse: the
chart is then an outer bound on what originals realize, exact only at the hidden-state level. -/
theorem original_graph_outer (enc : X → H) (A : H →ₗ[ℝ] S) (B : H →ₗ[ℝ] T) (K : S →ₗ[ℝ] H)
    (undo : Function.LeftInverse K A) (P : H → Prop) (outer : ∀ x, P (enc x)) (s bs : S) (t bt : T) :
    (∃ x, s = A (enc x) + bs ∧ t = B (enc x) + bt) →
      P (K (s-bs)) ∧ A (K (s-bs)) = s-bs ∧ t = B (K (s-bs)) + bt := by
  rintro ⟨x, hs, ht⟩
  exact (chart_graph A B K undo P s bs t bt).mp ⟨enc x, outer x, hs, ht⟩

/-- Any linear section P of the first read splits the second read exactly into the decoded read, the complement
B (h - P (A h)) that the section misses, and the second contact less the first carried through the section. Nothing
inverts A here; with a left inverse the complement vanishes and this is `native_sibling`. -/
theorem projected_complement_identity (A : H →ₗ[ℝ] S) (P : S →ₗ[ℝ] H) (B : H →ₗ[ℝ] T)
    (h : H) (s bs es : S) (t bt et : T) (hs : s = A h + bs + es) (ht : t = B h + bt + et) :
    t = B (P (s - bs)) + bt + B (h - P (A h)) + (et - B (P es)) := by
  have cancel : A h + bs + es - bs = A h + es := by abel
  rw [hs, ht, cancel]
  simp only [map_add, map_sub]
  abel

/-- The quotient chart. When the section discharges the second read on the encoder's image (B (P (A h)) = B h at every
encoded h), the pairs one original realizes are exactly the first reads an original realizes, each with its decoded second
read. No left inverse is required: the complement term of `projected_complement_identity` is zero on the image, and the
native contacts are paid with their sign. -/
theorem native_quotient_chart_graph (enc : X → H) (A : H →ₗ[ℝ] S) (P : S →ₗ[ℝ] H) (B : H →ₗ[ℝ] T)
    (hker : ∀ x, B (P (A (enc x))) = B (enc x)) (s bs es : S) (t bt et : T) :
    (∃ x, s = A (enc x) + bs + es ∧ t = B (enc x) + bt + et) ↔
      (∃ x, s = A (enc x) + bs + es) ∧ t = B (P (s - bs - es)) + bt + et := by
  have chart : ∀ x, s = A (enc x) + bs + es → B (enc x) + bt + et = B (P (s - bs - es)) + bt + et := by
    intro x hs
    have split := projected_complement_identity A P B (enc x) s (bs + es) 0 (B (enc x) + bt + et) bt et
      (by rw [hs]; abel) rfl
    rwa [map_sub B, hker x, sub_self, map_zero, map_zero, sub_zero, add_zero, ← sub_sub] at split
  constructor
  · rintro ⟨x, hs, ht⟩
    exact ⟨⟨x, hs⟩, ht.trans (chart x hs)⟩
  · rintro ⟨⟨x, hs⟩, ht⟩
    exact ⟨x, hs, ht.trans (chart x hs).symm⟩

/-- The slab box. The second read lies within the complement's norm plus the native residual's norm of the decoded read:
`projected_complement_identity` and the triangle inequality. -/
theorem slab_box_residual_bound {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (A : H →ₗ[ℝ] S) (P : S →ₗ[ℝ] H) (B : H →ₗ[ℝ] N) (h : H) (s bs es : S) (t bt et : N) (ρc ρn : ℝ)
    (hs : s = A h + bs + es) (ht : t = B h + bt + et)
    (hc : ‖B (h - P (A h))‖ ≤ ρc) (hn : ‖et - B (P es)‖ ≤ ρn) :
    ‖t - (B (P (s - bs)) + bt)‖ ≤ ρc + ρn := by
  have split : t - (B (P (s - bs)) + bt) = B (h - P (A h)) + (et - B (P es)) := by
    rw [projected_complement_identity A P B h s bs es t bt et hs ht]
    abel
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add hc hn)

/-- The rank-one merging calibration. The plane is read by its first coordinate, the second read is twice the first and
the section returns (s, 0). Two distinct states share both reads, the section discharges the premise of
`native_quotient_chart_graph` at every state, and the first read has no linear left inverse, so `chart_graph` does not
apply. -/
theorem quotient_merging_witness :
    (∃ h₁ h₂ : ℝ × ℝ, h₁ ≠ h₂ ∧ LinearMap.fst ℝ ℝ ℝ h₁ = LinearMap.fst ℝ ℝ ℝ h₂ ∧
      ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ) h₁ = ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ) h₂) ∧
    (∀ h : ℝ × ℝ, ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ) (LinearMap.inl ℝ ℝ ℝ (LinearMap.fst ℝ ℝ ℝ h)) =
      ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ) h) ∧
    ¬ ∃ K : ℝ →ₗ[ℝ] ℝ × ℝ, Function.LeftInverse K (LinearMap.fst ℝ ℝ ℝ) := by
  refine ⟨⟨(0, 0), (0, 1), by simp, rfl, rfl⟩, fun h => by simp, ?_⟩
  rintro ⟨K, hK⟩
  have h := congrArg Prod.snd (hK (0, 1))
  simp at h

/-- The rank-one plane chart realizes first and second reads 1 and 2 with zero contacts. -/
theorem quotient_chart_toy :
    (∃ h : ℝ × ℝ, (1 : ℝ) = LinearMap.fst ℝ ℝ ℝ h + 0 + 0 ∧
      (2 : ℝ) = ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ) h + 0 + 0) ↔
    (∃ h : ℝ × ℝ, (1 : ℝ) = LinearMap.fst ℝ ℝ ℝ h + 0 + 0) ∧
      (2 : ℝ) = ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ) (LinearMap.inl ℝ ℝ ℝ ((1 : ℝ) - 0 - 0)) + 0 + 0 :=
  native_quotient_chart_graph (fun h : ℝ × ℝ => h) (LinearMap.fst ℝ ℝ ℝ)
    (LinearMap.inl ℝ ℝ ℝ) ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ) quotient_merging_witness.2.1
    1 0 0 2 0 0

end VerificationKernel.Mechanics.Recovered.SharedProjectionTransport
