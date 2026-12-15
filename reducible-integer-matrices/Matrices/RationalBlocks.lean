module

public import Matrices.IntegralBlock
public import Mathlib.Algebra.Algebra.Rat

@[expose] public section


namespace Matrices
variable {ι κ : Type*}

theorem rational_block_integral {B : Matrix ι κ ℚ}
    (hb : ∀ i j, ∃ z : ℤ, (z : ℚ) = B i j) :
    B.map (algebraMap ℚ ℝ) ∈ integralBlock ι κ := by
  intro i j
  obtain ⟨z,hz⟩ := hb i j
  exact ⟨z, by simp [← hz]⟩

theorem rational_blocks_coprime [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B : Matrix ι ι ℚ} {C : Matrix κ κ ℚ}
    (h : IsCoprime B.charpoly C.charpoly) :
    IsCoprime (B.map (algebraMap ℚ ℝ)).charpoly (C.map (algebraMap ℚ ℝ)).charpoly := by
  rw [Matrix.charpoly_map, Matrix.charpoly_map]
  exact h.map (Polynomial.mapRingHom (algebraMap ℚ ℝ))
end Matrices
