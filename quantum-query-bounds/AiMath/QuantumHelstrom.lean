module

public import AiMath.QuantumMatrixSpectralBias

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive spectral effect is an actual valid binary POVM and attains
trace absolute value. Zero eigenvalues are assigned to the positive outcome. -/
theorem hermitian_optimal_binary_bias (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    ∃ G : Matrix ι ι ℝ,G.PosSemidef ∧ (1-G).PosSemidef ∧
      Matrix.trace ((G+G-1)*A)=Matrix.trace (CFC.abs A) := by
  classical
  let e : ℝ → ℝ := fun x => if 0≤x then 1 else 0
  let G := cfc e A
  have he : ContinuousOn e (spectrum ℝ A) := A.finite_real_spectrum.continuousOn e
  have hpos : 0≤G := by
    apply cfc_nonneg
    intro x _
    dsimp [e]
    split_ifs <;> norm_num
  have hcomp : 1-G=cfc (fun x => 1-e x) A := by
    rw [cfc_sub (fun _ : ℝ => 1) e A (by fun_prop) he,
      cfc_const_one ℝ A hA.isSelfAdjoint]
  have hposcomp : 0≤1-G := by
    rw [hcomp]
    apply cfc_nonneg
    intro x _
    dsimp [e]
    split_ifs <;> norm_num
  have hW : G+G-1=cfc (fun x => e x+e x-1) A := by
    rw [cfc_sub (fun x => e x+e x) (fun _ : ℝ => 1) A (he.add he) (by fun_prop),
      cfc_add A e e he he,cfc_const_one ℝ A hA.isSelfAdjoint]
  have hproduct : (G+G-1)*A=CFC.abs A := by
    rw [hW]
    conv_lhs => arg 2; rw [← cfc_id' ℝ A hA.isSelfAdjoint]
    rw [← cfc_mul (fun x => e x+e x-1) (fun x : ℝ => x) A
      ((he.add he).sub continuousOn_const) (by fun_prop)]
    rw [CFC.abs_eq_cfc_norm A hA]
    apply hermitian_cfc_eq_of_eigenvalues A hA
    intro i
    dsimp [e]
    by_cases h : 0≤hA.eigenvalues i
    · simp [h,Real.norm_eq_abs,abs_of_nonneg h]
    · simp [h,Real.norm_eq_abs,abs_of_neg (lt_of_not_ge h)]
  exact ⟨G,Matrix.nonneg_iff_posSemidef.mp hpos,
    Matrix.nonneg_iff_posSemidef.mp hposcomp,congrArg Matrix.trace hproduct⟩

 theorem binary_bias_le_absolute_trace (A G : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (hG : G.PosSemidef) (hGc : (1-G).PosSemidef) :
    Matrix.trace ((G+G-1)*A)≤Matrix.trace (CFC.abs A) := by
  simpa only [Matrix.one_mul,Matrix.mul_one,Matrix.conjTranspose_one] using
    measurement_bias_absolute_trace_le A G 1 hA hG hGc

#print axioms hermitian_optimal_binary_bias
end AiMath.Quantum
