module

public import Matrices.QRMeasurable
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section


namespace Matrices
open InnerProductSpace Submodule Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {q v : Fin n → E} {R : Matrix (Fin n) (Fin n) ℝ}
    (hq : Orthonormal ℝ q) (hR : R.IsUpperTriangular) (hp : ∀ i, 0 < R i i)
    (hv : ∀ j, v j = ∑ i, R i j • q i)

include hq hv in
theorem qr_column_inner (i j : Fin n) : ⟪q i, v j⟫ = R i j := by
  rw [hv j, inner_sum]
  simp [real_inner_smul_right, orthonormal_iff_ite.mp hq]

include hR hv in
theorem qr_column_prefix (j : Fin n) :
    v j = R j j • q j + ∑ i ∈ Iio j, R i j • q i := by
  rw [hv j, ← sum_insert (f := fun i => R i j • q i) (show j ∉ Iio j by simp)]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  simp only [mem_insert, mem_Iio, not_or] at hi
  have hl : j < i := lt_of_le_of_ne (le_of_not_gt hi.2) (Ne.symm hi.1)
  rw [hR hl, zero_smul]

include hq hR hp hv

/-- Positive diagonal entries determine the signs of the normalized columns. -/
theorem qrQ_eq_of_upper : qrQ v = q := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have he := qr_reconstruct v j
    have hs : (∑ i ∈ Iio j, qrR v i j • qrQ v i) = ∑ i ∈ Iio j, R i j • q i := by
      apply sum_congr rfl
      intro i hi
      simp only [qrR, Matrix.of_apply, ih i (mem_Iio.mp hi), qr_column_inner hq hv]
    rw [hs] at he
    have hg : gramSchmidt ℝ v j = R j j • q j := by
      have hnorm : ‖gramSchmidt ℝ v j‖ • qrQ v j = gramSchmidt ℝ v j := by
        by_cases h : gramSchmidt ℝ v j = 0
        · simp [h]
        · simp [qrQ, gramSchmidtNormed, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
      rw [hnorm] at he
      exact add_right_cancel (he.symm.trans (qr_column_prefix hR hv j))
    simp [qrQ, gramSchmidtNormed, hg, norm_smul, hq.1 j, abs_of_pos (hp j),
      inv_smul_smul₀ (hp j).ne']

theorem qrR_eq_of_upper : qrR v = R := by
  ext i j
  exact (show ⟪qrQ v i, v j⟫ = R i j by rw [qrQ_eq_of_upper hq hR hp hv, qr_column_inner hq hv])

theorem qr_linearIndependent_of_upper : LinearIndependent ℝ v := by
  have he : span ℝ (Set.range q) = span ℝ (Set.range v) := by
    rw [← qrQ_eq_of_upper hq hR hp hv, qrQ, span_gramSchmidtNormed_range, span_gramSchmidt]
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← he,
    finrank_span_eq_card hq.linearIndependent]

end Matrices
