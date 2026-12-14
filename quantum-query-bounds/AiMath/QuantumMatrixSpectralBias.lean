module

public import AiMath.QuantumMatrixSpectralBounds

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace of a product of PSD matrices is nonnegative, even when the
product is not Hermitian. This uses an actual square-root sandwich. -/
theorem psd_product_trace_nonneg
    (A B : Matrix ι ι ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (A*B) := by
  let S := CFC.sqrt A
  have hS : S.conjTranspose = S := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hsq : S*S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hsand := hB.mul_mul_conjTranspose_same S
  rw [hS] at hsand
  have heq : Matrix.trace (A*B) = Matrix.trace (S*B*S) := by
    calc
      Matrix.trace (A*B) = Matrix.trace (S*(S*B)) := by rw [← hsq, Matrix.mul_assoc]
      _ = Matrix.trace ((S*B)*S) := Matrix.trace_mul_comm S (S*B)
  rw [heq]
  exact hsand.trace_nonneg

/-- Absolute value dominates both signs of a Hermitian matrix, expressed
as the two actual positive-semidefinite differences. -/
theorem hermitian_absolute_signed_parts
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (CFC.abs A-A).PosSemidef ∧ (CFC.abs A+A).PosSemidef := by
  have hm : 0 ≤ CFC.abs A-A := by
    rw [CFC.abs_sub_self A hA]
    exact smul_nonneg (by norm_num) (CFC.negPart_nonneg A)
  have hp : 0 ≤ CFC.abs A+A := by
    rw [CFC.abs_add_self A hA]
    exact smul_nonneg (by norm_num) (CFC.posPart_nonneg A)
  exact ⟨Matrix.nonneg_iff_posSemidef.mp hm, Matrix.nonneg_iff_posSemidef.mp hp⟩

/-- Every binary POVM, without assuming optimality, has bias bounded by
the corresponding absolute-value sandwich trace. This bypasses Helstrom
optimization in the headline lower-bound argument. -/
theorem measurement_bias_absolute_trace_le
    (A G T : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hG : G.PosSemidef) (hGc : (1-G).PosSemidef) :
    Matrix.trace ((G+G-1)*(T*A*T.conjTranspose)) ≤
      Matrix.trace (T*CFC.abs A*T.conjTranspose) := by
  have hparts := hermitian_absolute_signed_parts A hA
  have hm := hparts.1.mul_mul_conjTranspose_same T
  have hp := hparts.2.mul_mul_conjTranspose_same T
  have h1 := psd_product_trace_nonneg G (T*(CFC.abs A-A)*T.conjTranspose) hG hm
  have h2 := psd_product_trace_nonneg (1-G) (T*(CFC.abs A+A)*T.conjTranspose) hGc hp
  have hmatrix : G*(T*(CFC.abs A-A)*T.conjTranspose) +
      (1-G)*(T*(CFC.abs A+A)*T.conjTranspose) =
      T*CFC.abs A*T.conjTranspose - (G+G-1)*(T*A*T.conjTranspose) := by noncomm_ring
  have hsum : 0 ≤ Matrix.trace (G*(T*(CFC.abs A-A)*T.conjTranspose) +
      (1-G)*(T*(CFC.abs A+A)*T.conjTranspose)) := by
    rw [Matrix.trace_add]
    linarith
  rw [hmatrix, Matrix.trace_sub] at hsum
  linarith

/-- Trace of a diagonal sandwich, retaining the actual square weights. -/
theorem diagonal_sandwich_trace (A : Matrix ι ι ℝ) (u : ι → ℝ) :
    Matrix.trace (Matrix.diagonal u * A * Matrix.diagonal u) =
      ∑ i, (u i)^2 * A i i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The literal weighted-diagonal lower bound for twice the error of
any actual POVM, expressed through its bias. -/
theorem measurement_error_diagonal_defect_le
    (J G : Matrix ι ι ℝ) (u : ι → ℝ) (hJ : J.IsHermitian)
    (hG : G.PosSemidef) (hGc : (1-G).PosSemidef)
    (hu : ∑ i, (u i)^2 = 1) :
    (∑ i, (u i)^2 * (1-CFC.abs J) i i) ≤
      1 - Matrix.trace ((G+G-1)*(Matrix.diagonal u * J * Matrix.diagonal u)) := by
  have h := measurement_bias_absolute_trace_le J G (Matrix.diagonal u) hJ hG hGc
  have hDt : (Matrix.diagonal u).conjTranspose = Matrix.diagonal u := by simp
  rw [hDt, diagonal_sandwich_trace] at h
  have hs : (∑ i, (u i)^2 * (1-CFC.abs J) i i) =
      1 - ∑ i, (u i)^2 * (CFC.abs J) i i := by
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, mul_sub,
      mul_one, Finset.sum_sub_distrib]
    rw [hu]
  rw [hs]
  linarith

#print axioms measurement_bias_absolute_trace_le
#print axioms measurement_error_diagonal_defect_le

end AiMath.Quantum
