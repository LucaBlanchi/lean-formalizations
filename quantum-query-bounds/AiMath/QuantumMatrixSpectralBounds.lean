module

public import AiMath.QuantumMatrixSpectralCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace functional calculus for actual finite Hermitian eigenvalues. -/
theorem hermitian_trace_cfc
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Matrix.trace (cfc f A) = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp

/-- Squared trace norm is bounded by dimension times squared Frobenius norm. -/
theorem hermitian_absolute_trace_square_le
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (Matrix.trace (CFC.abs A))^2 ≤ (Fintype.card ι : ℝ) * Matrix.trace (A*A) := by
  have habs : Matrix.trace (CFC.abs A) = ∑ i, |hA.eigenvalues i| := by
    rw [CFC.abs_eq_cfc_norm A hA, hermitian_trace_cfc A hA]
    simp only [Real.norm_eq_abs]
  have hsq : Matrix.trace (A*A) = ∑ i, (hA.eigenvalues i)^2 := by
    have hid : cfc (fun x : ℝ => x) A = A := cfc_id' ℝ A hA
    have hmul : cfc (fun x : ℝ => x*x) A = A*A := by
      rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) A (by fun_prop) (by fun_prop),
        hid]
    rw [← hmul, hermitian_trace_cfc A hA]
    simp only [pow_two]
  rw [habs, hsq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => |hA.eigenvalues i|)
  simpa only [one_mul, one_pow, sq_abs, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ] using h

/-- The literal Frobenius-to-trace bound used for the missing-character
block, with its dimension factor and square root. -/
theorem hermitian_absolute_trace_le
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (δ : ℝ) (hδ : 0 ≤ δ)
    (hF : Matrix.trace (A*A) ≤ (Fintype.card ι : ℝ) * δ) :
    Matrix.trace (CFC.abs A) ≤ (Fintype.card ι : ℝ) * Real.sqrt δ := by
  have hsq := hermitian_absolute_trace_square_le A hA
  have hmul := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ (Fintype.card ι : ℝ))
  have hroot := Real.sq_sqrt hδ
  have hrhs : 0 ≤ (Fintype.card ι : ℝ) * Real.sqrt δ := by positivity
  have hbound : (Matrix.trace (CFC.abs A))^2 ≤
      ((Fintype.card ι : ℝ) * Real.sqrt δ)^2 := by
    calc
      _ ≤ (Fintype.card ι : ℝ) * Matrix.trace (A*A) := hsq
      _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * δ) := hmul
      _ = ((Fintype.card ι : ℝ) * Real.sqrt δ)^2 := by rw [mul_pow, hroot]; ring
  have h := Real.le_sqrt_of_sq_le hbound
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hrhs] using h

#print axioms hermitian_absolute_trace_square_le
#print axioms hermitian_absolute_trace_le

end AiMath.Quantum
