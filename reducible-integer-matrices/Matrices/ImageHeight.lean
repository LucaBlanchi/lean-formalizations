module

public import Matrices.RationalHeightBound
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section


namespace Matrices
open Module Submodule

variable {n : ℕ} {ι : Type*} {R : ℝ}

/-- Select a rational basis from any family of integral generators. -/
theorem rationalHeight_le_of_generators (z : ι → Fin n → ℤ)
    (hR : ∀ i, ‖euclideanIntVector (z i)‖ ≤ R) :
    let P := span ℚ (Set.range (castRatVec (Fin n) ∘ z))
    rationalHeight P ≤ R ^ finrank ℚ P := by
  obtain ⟨f,hm,hs,hi⟩ :=
    exists_fun_fin_finrank_span_eq ℚ (Set.range (castRatVec (Fin n) ∘ z))
  choose j hj using hm
  have he : castRatVec (Fin n) ∘ (z ∘ j) = f := funext hj
  rw [← he] at hs hi
  exact rationalHeight_le_pow _ hi hs (fun i => hR (j i))

theorem euclideanIntVector_norm_le (z : Fin n → ℤ) (hR : 0 ≤ R) (hz : ∀ i, |(z i : ℝ)| ≤ R) :
    ‖euclideanIntVector z‖ ≤ Real.sqrt n * R := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have he (i : Fin n) : euclideanIntVector z i = (z i : ℝ) := castRealVec_apply z i
  calc
    _ ≤ ∑ _ : Fin n, R ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [he, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
    _ = _ := by simp

/-- Height of the rational image of an integral matrix of arbitrary rank. -/
theorem image_height_le [Fintype ι] [DecidableEq ι] (C : Matrix (Fin n) ι ℤ)
    (hR : 0 ≤ R) (hC : ∀ i j, |(C i j : ℝ)| ≤ R) :
    let P := LinearMap.range (C.map (Int.cast : ℤ → ℚ)).toLin'
    rationalHeight P ≤ (Real.sqrt n * R) ^ finrank ℚ P := by
  dsimp only
  rw [Matrix.range_toLin']
  exact rationalHeight_le_of_generators C.col
    (fun j => euclideanIntVector_norm_le (C.col j) hR (fun i => hC i j))

end Matrices
