module

public import Proofs

@[expose] public noncomputable section

namespace LampKernel

theorem scalar_realization :
    ∃ T : Word, ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) (1/8) →
      ∃ (G : Type) (_ : Group G) (φ : FreeGroup (Fin 3) →* G),
        Function.Surjective φ ∧ CentralExtension G ∧ HasDimension T φ x := by
  exact ⟨universalWord, fun x h =>
    ⟨Deck (bits x), inferInstance, Deck.quotient (bits x), Deck.quotient_surjective _,
      Deck.central_extension _, dimension_of_digits h⟩⟩

/-- Matrix consequence of Theorem 1, with eight scalar entries and a zero
block of size floor(r). -/
theorem all_nonnegative (r : ℝ) (hr : 0 ≤ r) :
    ∃ (G : Type) (_ : Group G) (φ : FreeGroup (Fin 3) →* G)
      (M : Fin 8 ⊕ Fin ⌊r⌋₊ → Fin 8 ⊕ Fin ⌊r⌋₊ → Word),
      Function.Surjective φ ∧ CentralExtension G ∧ HasMatrixDimension M φ r := by
  obtain ⟨T,h⟩ := scalar_realization
  exact matrix_from_scalar T h r hr

/-- The three free generators cannot be reduced to two, even allowing an
arbitrary central extension with this quotient. -/
theorem need_three {G : Type} [Group G] (he : CentralExtension G)
    (φ : FreeGroup (Fin 2) →* G) : ¬ Function.Surjective φ := by
  exact three_required he φ

end LampKernel

