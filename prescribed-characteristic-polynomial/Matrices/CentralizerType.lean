module

public import Matrices.CentralizerCostBound

@[expose] public section

namespace Matrices.Prescribed
open Filter
open scoped ENNReal

theorem typeBound_zero : TypeBound 0 := by
  refine ⟨1,0,one_pos,?_⟩
  intro r F w T _
  have h : typeCount F w T ≤ 1 := Finset.card_le_one_of_subsingleton _
  simpa [exponent] using (Nat.cast_le.mpr h : (typeCount F w T:ℝ) ≤ ((1:ℕ):ℝ))

theorem typeBound_of_orbital (n : ℕ)
    (h : 0 < n → ∃ L B : ℝ, ∀ᶠ T : ℝ in atTop,
      ∀ {r : ℕ} (F : Factors n r) (w : Columns n r) (_a : F.Inputs w T),
        (typeCount F w T:ℝ≥0∞) * (blockSphere (F.dims w) * windowMass n) ≤ F.orbitalPrice w L B T) :
    TypeBound n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact typeBound_zero
  obtain ⟨L,B,hb⟩ := h hn
  exact (eventualTypeBound_of_orbital n L B hb).typeBound

end Matrices.Prescribed
