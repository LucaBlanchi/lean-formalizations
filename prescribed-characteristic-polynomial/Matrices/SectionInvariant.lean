module

public import Matrices.RationalSectionSpan
public import Mathlib.Data.Matrix.Mul

@[expose] public section


namespace Matrices
open Matrix Submodule

variable {ι : Type*} [Fintype ι]

theorem castRatVec_mulVec (A : Matrix ι ι ℤ) (x : ι → ℤ) :
    castRatVec ι (A *ᵥ x) = A.map (Int.castRingHom ℚ) *ᵥ castRatVec ι x := by
  ext i
  simp [castRatVec, Matrix.mulVec, dotProduct]

theorem rationalSection_invariant (P : Submodule ℚ (ι → ℚ)) (A : Matrix ι ι ℤ)
    (h : ∀ x ∈ P, A.map (Int.castRingHom ℚ) *ᵥ x ∈ P) :
    ∀ x ∈ rationalSection P, A *ᵥ x ∈ rationalSection P := by
  intro x hx
  change castRatVec ι (A *ᵥ x) ∈ P
  rw [castRatVec_mulVec]
  exact h _ hx
end Matrices
