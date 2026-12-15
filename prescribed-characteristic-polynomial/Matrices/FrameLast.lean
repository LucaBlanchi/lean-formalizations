module

public import Matrices.Frame

@[expose] public section


namespace Matrices.ReducedFrame

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v w : Fin n → E} {u : Fin n → Fin n → ℝ}

/-- The projection on an orthogonal column reads a row of the triangular matrix. -/
theorem inner_column (h : ReducedFrame v w u) (j i : Fin n) :
    inner ℝ (w j) (v i) = u j i * ‖w j‖ ^ 2 := by
  rw [h.repr i, inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  · intro k _ hkj
    rw [real_inner_smul_right, h.orth j k (Ne.symm hkj), mul_zero]
  · simp

/-- Each triangular coordinate of a lattice vector is controlled by its length. -/
theorem coordinate_bound (h : ReducedFrame v w u) (c : Fin n → ℤ) (j : Fin n) :
    |∑ i, (c i : ℝ) * u j i| * ‖w j‖ ≤ ‖∑ i, c i • v i‖ := by
  have he : inner ℝ (w j) (∑ i, c i • v i) =
      (∑ i, (c i : ℝ) * u j i) * ‖w j‖ ^ 2 := by
    rw [inner_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, h.inner_column, mul_assoc]
  have hb := abs_real_inner_le_norm (w j) (∑ i, c i • v i)
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg ‖w j‖), sq, ← mul_assoc, mul_comm ‖w j‖] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr (h.nz j))

/-- The last nonzero integral coordinate gives a lower bound for the length. -/
theorem norm_le_of_last_nonzero (h : ReducedFrame v w u) (c : Fin n → ℤ) (j : Fin n)
    (hj : c j ≠ 0) (hlast : ∀ i, j < i → c i = 0) :
    ‖w j‖ ≤ ‖∑ i, c i • v i‖ := by
  refine le_trans ?_ (h.coordinate_bound c j)
  rw [Finset.sum_eq_single j]
  · rw [h.diag j, mul_one]
    have h1 : (1 : ℝ) ≤ |(c j : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
      exact Int.one_le_abs hj
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [h.lower j i hlt, mul_zero]
    · rw [hlast i hgt, Int.cast_zero, zero_mul]
  · simp

end Matrices.ReducedFrame
