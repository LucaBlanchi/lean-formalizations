module

public import Matrices.FrameLast
public import Matrices.FrameBounds
public import Matrices.UnitInverse
public import Matrices.UnitTriangular

@[expose] public section

namespace Matrices
open Matrix
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v w : Fin n → E} {u : Fin n → Fin n → ℝ}

def coordinateLoss (n : ℕ) : ℝ := n * ((n + 1 : ℝ)^n * 2^n)

theorem coordinateLoss_nonneg (n : ℕ) : 0 ≤ coordinateLoss n := by
  unfold coordinateLoss
  positivity

theorem ReducedFrame.int_coordinate_bound (h : ReducedFrame v w u) (c : Fin n → ℤ)
    (j : Fin n) : |(c j : ℝ)| * ‖w j‖ ≤ coordinateLoss n * ‖∑ i, c i • v i‖ := by
  let U := Matrix.of u
  obtain ⟨V,hl,hr,hi⟩ := unit_triangular_inverse (U := U) h.diag h.lower
  have hb (a b) : |U a b| ≤ 1 := by
    change |u a b| ≤ _
    rcases lt_trichotomy a b with hab|rfl|hab
    · exact (h.upper _ _ hab).trans (by norm_num)
    · rw [h.diag,abs_one]
    · rw [h.lower _ _ hab,abs_zero]; norm_num
  let y := U *ᵥ (fun i => (c i : ℝ))
  have hy (i) : |y i| * ‖w i‖ ≤ ‖∑ i, c i • v i‖ := by
    simpa only [y,U,Matrix.mulVec,dotProduct,Matrix.of_apply,mul_comm] using h.coordinate_bound c i
  have hc : (c j : ℝ) = ∑ i, V j i * y i := by
    change _ = (V *ᵥ (U *ᵥ (fun i => (c i : ℝ)))) j
    rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec]
  rw [hc]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  let R := ‖∑ i, c i • v i‖
  calc
    _ ≤ ∑ _i : Fin n, (n + 1 : ℝ)^n * (2^n * R) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hj : j ≤ i
      · rw [abs_mul,mul_assoc]
        apply mul_le_mul (unit_inverse_bound h.diag h.lower hb hr j i) _ (by positivity)
          (by positivity)
        have hw : ‖w j‖ ≤ 2^n * ‖w i‖ :=
          (h.norm_w_le hj).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by omega)) (norm_nonneg _))
        refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hy i) (by positivity)
      · rw [hl _ _ (lt_of_not_ge hj),zero_mul,abs_zero,zero_mul]
        unfold R
        positivity
    _ = _ := by simp [coordinateLoss,R,mul_assoc]

end Matrices
