module

public import Matrices.AdelicAdditiveCoordinates

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n a : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K)

theorem rationalCoords_integral (x : Fin n → ℚ) :
    (∀ i, rationalCoords e x i ∈ (algebraMap (𝓞 K) K).range) ↔
      ∀ j, ∃ t : ℤ, (t : ℚ) = x j := by
  have he := (finiteCoords e).integers (fun i => algebraMap ℚ (FinRing ℚ) (x i))
  rw [finiteCoords_diagonal] at he
  have h (z : ℚ) : z ∈ (algebraMap (𝓞 ℚ) ℚ).range ↔ ∃ t : ℤ, (t : ℚ) = z := by
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨_,Rat.ringOfIntegersEquiv_apply_coe _⟩
    · rintro ⟨t,rfl⟩
      exact ⟨_,Rat.ringOfIntegersEquiv_symm_apply_coe _⟩
  have H (F : Type) [Field F] [NumberField F] (z : F) :
      algebraMap F (FinRing F) z ∈ finInt F ↔ z ∈ (algebraMap (𝓞 F) F).range :=
    additive_diagonal_integral _
  simp only [integralVec,H,h] at he
  exact he

end
end Matrices.Prescribed
