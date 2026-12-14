module

public import Mathlib.Tactic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row square masses of a real orthogonal matrix are one. -/
theorem orthogonal_row_square_sum (W : Matrix ι ι ℝ)
    (hW : W * W.transpose = 1) (i : ι) :
    (∑ j, (W i j)^2) = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hW
  simpa [Matrix.mul_apply, pow_two] using h

/-- The column square masses of a real orthogonal matrix are one. -/
theorem orthogonal_column_square_sum (W : Matrix ι ι ℝ)
    (hW : W.transpose * W = 1) (j : ι) :
    (∑ i, (W i j)^2) = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℝ => M j j) hW
  simpa [Matrix.mul_apply, pow_two] using h

/-- The weighted factor in the manuscript's trace-norm Cauchy--Schwarz
argument is at most one. This follows from genuine row/column orthogonality,
not an assumed trace inequality. -/
theorem orthogonal_weighted_square_sum (W : Matrix ι ι ℝ) (u : ι → ℝ)
    (hrow : W * W.transpose = 1) (hcol : W.transpose * W = 1)
    (hu : ∑ i, (u i)^2 = 1) :
    (∑ i, ∑ j, u i * u j * (W i j)^2) ≤ 1 := by
  have hbound :
      (∑ i, ∑ j, 2 * (u i * u j * (W i j)^2)) ≤
      ∑ i, ∑ j, ((u i)^2 + (u j)^2) * (W i j)^2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have h := mul_nonneg (sq_nonneg (u i - u j)) (sq_nonneg (W i j))
    nlinarith
  have hleft : (∑ i, ∑ j, 2 * (u i * u j * (W i j)^2)) =
      2 * (∑ i, ∑ j, u i * u j * (W i j)^2) := by
    simp_rw [← Finset.mul_sum]
  have hright : (∑ i, ∑ j, ((u i)^2 + (u j)^2) * (W i j)^2) = 2 := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    have ha : (∑ i, ∑ j, (u i)^2 * (W i j)^2) = 1 := by
      simp_rw [← Finset.mul_sum, orthogonal_row_square_sum W hrow, mul_one]
      exact hu
    have hb : (∑ i, ∑ j, (u j)^2 * (W i j)^2) = 1 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, orthogonal_column_square_sum W hcol, mul_one]
      exact hu
    rw [ha, hb]
    norm_num
  rw [hleft, hright] at hbound
  linarith

/-- Squared form of the weighted trace estimate. To turn this into a trace
norm bound one must still construct the orthogonal spectral sign of DUD. -/
theorem weighted_trace_square_le (U W : Matrix ι ι ℝ) (u : ι → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hu : ∑ i, (u i)^2 = 1)
    (hrow : W * W.transpose = 1) (hcol : W.transpose * W = 1) :
    (∑ i, ∑ j, u i * u j * U i j * W i j)^2 ≤
      ∑ i, ∑ j, u i * u j * (U i j)^2 := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ : Finset (ι × ι))
    (r := fun ij => u ij.1 * u ij.2 * U ij.1 ij.2 * W ij.1 ij.2)
    (f := fun ij => u ij.1 * u ij.2 * (U ij.1 ij.2)^2)
    (g := fun ij => u ij.1 * u ij.2 * (W ij.1 ij.2)^2)
    (by intro ij _; exact mul_nonneg (mul_nonneg (hu0 _) (hu0 _)) (sq_nonneg _))
    (by intro ij _; exact mul_nonneg (mul_nonneg (hu0 _) (hu0 _)) (sq_nonneg _))
    (by intro ij _; exact le_of_eq (by ring))
  simp only [Fintype.sum_prod_type] at hcs
  have hnonneg : 0 ≤ ∑ i, ∑ j, u i * u j * (U i j)^2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (hu0 i) (hu0 j)) (sq_nonneg _)
  exact hcs.trans (by
    simpa using mul_le_mul_of_nonneg_left
      (orthogonal_weighted_square_sum W u hrow hcol hu) hnonneg)

#print axioms orthogonal_weighted_square_sum
#print axioms weighted_trace_square_le

/-- The same weighted factor estimate for contractions: only row and
column squared masses at most one are needed, not orthogonality. -/
theorem contraction_weighted_square_sum (W : Matrix ι ι ℝ) (u : ι → ℝ)
    (hrow : ∀ i, ∑ j, (W i j)^2 ≤ 1) (hcol : ∀ j, ∑ i, (W i j)^2 ≤ 1)
    (hu : ∑ i, (u i)^2 = 1) :
    (∑ i, ∑ j, u i * u j * (W i j)^2) ≤ 1 := by
  have hbound :
      (∑ i, ∑ j, 2 * (u i * u j * (W i j)^2)) ≤
      ∑ i, ∑ j, ((u i)^2 + (u j)^2) * (W i j)^2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have h := mul_nonneg (sq_nonneg (u i-u j)) (sq_nonneg (W i j))
    nlinarith
  have hleft : (∑ i, ∑ j, 2 * (u i * u j * (W i j)^2)) =
      2 * (∑ i, ∑ j, u i * u j * (W i j)^2) := by
    simp_rw [← Finset.mul_sum]
  have ha : (∑ i, ∑ j, (u i)^2 * (W i j)^2) ≤ 1 := by
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ i, (u i)^2 * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
      _ = 1 := by simpa using hu
  have hb : (∑ i, ∑ j, (u j)^2 * (W i j)^2) ≤ 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, (u j)^2 * 1 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _)
      _ = 1 := by simpa using hu
  simp_rw [add_mul, Finset.sum_add_distrib] at hbound
  rw [hleft] at hbound
  linarith

/-- Weighted trace estimate valid for every real contraction test, avoiding
the need to construct an optimal orthogonal sign measurement. -/
theorem contraction_weighted_trace_square_le
    (U W : Matrix ι ι ℝ) (u : ι → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hu : ∑ i, (u i)^2 = 1)
    (hrow : ∀ i, ∑ j, (W i j)^2 ≤ 1) (hcol : ∀ j, ∑ i, (W i j)^2 ≤ 1) :
    (∑ i, ∑ j, u i * u j * U i j * W i j)^2 ≤
      ∑ i, ∑ j, u i * u j * (U i j)^2 := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ : Finset (ι × ι))
    (r := fun ij => u ij.1 * u ij.2 * U ij.1 ij.2 * W ij.1 ij.2)
    (f := fun ij => u ij.1 * u ij.2 * (U ij.1 ij.2)^2)
    (g := fun ij => u ij.1 * u ij.2 * (W ij.1 ij.2)^2)
    (by intro ij _; exact mul_nonneg (mul_nonneg (hu0 _) (hu0 _)) (sq_nonneg _))
    (by intro ij _; exact mul_nonneg (mul_nonneg (hu0 _) (hu0 _)) (sq_nonneg _))
    (by intro ij _; exact le_of_eq (by ring))
  simp only [Fintype.sum_prod_type] at hcs
  have hnonneg : 0 ≤ ∑ i, ∑ j, u i * u j * (U i j)^2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (hu0 i) (hu0 j)) (sq_nonneg _)
  exact hcs.trans (by
    simpa using mul_le_mul_of_nonneg_left
      (contraction_weighted_square_sum W u hrow hcol hu) hnonneg)

end AiMath.Quantum
