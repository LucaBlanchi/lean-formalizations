module

public import AiMath.QuantumQueryRealPOVM
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix

/-- Cauchy's inequality for any positive measurement effect and any finite
sum of state vectors. The Gram factor is obtained from PSD, not assumed. -/
theorem psd_quadratic_sum_le_card {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Matrix κ κ ℝ) (hE : E.PosSemidef) (A : Finset Ω) (v : Ω→κ→ℝ) :
    (∑x∈A,v x) ⬝ᵥ(E*ᵥ(∑x∈A,v x))≤
      (A.card:ℝ)*∑x∈A,v x ⬝ᵥ(E*ᵥv x) := by
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  have hw : E=W.transpose*W := by simpa [Matrix.star_eq_conjTranspose] using hW
  have hquad (t : κ→ℝ) : t ⬝ᵥ(E*ᵥt)=∑i,((W*ᵥt) i)^2 := by
    rw [hw,←Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_transpose_mulVec]
    simp [dotProduct,pow_two]
  have hsum (i : κ) : (W*ᵥ(∑x∈A,v x)) i=∑x∈A,(W*ᵥv x) i := by
    simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hquad]
  simp only [hsum]
  calc
    _ ≤ ∑i,(A.card:ℝ)*∑x∈A,((W*ᵥv x) i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact sq_sum_le_card_mul_sum_sq
    _ = (A.card:ℝ)*∑x∈A,∑i,((W*ᵥv x) i)^2 := by
      rw [←Finset.mul_sum,Finset.sum_comm]
    _ = _ := by simp_rw [←hquad]

#print axioms psd_quadratic_sum_le_card
end AiMath.Quantum
