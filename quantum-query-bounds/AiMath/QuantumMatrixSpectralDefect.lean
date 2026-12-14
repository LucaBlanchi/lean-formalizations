module

public import AiMath.QuantumMatrixSpectralCalculus
public import AiMath.QuantumMatrixBlocks
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators MatrixOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def compressionDefectFunction (t : ℝ) : ℝ := 1 - Real.sqrt (1-t)

theorem compressionDefectFunction_zero : compressionDefectFunction 0 = 0 := by
  norm_num [compressionDefectFunction]

/-- Functional calculus identifies the nonlinear Gram defect with I−|J|.
This is valid for every finite real Hermitian matrix J. -/
theorem hermitian_compression_defect_cfc
    (J : Matrix ι ι ℝ) (hJ : J.IsHermitian) :
    cfc compressionDefectFunction (1 - J * J) = 1 - CFC.abs J := by
  have hone : cfc (fun _ : ℝ => 1) J = (1 : Matrix ι ι ℝ) := by
    exact cfc_const_one ℝ J hJ
  have hid : cfc (fun x : ℝ => x) J = J := cfc_id' ℝ J hJ
  have habs : cfc (fun x : ℝ => ‖x‖) J = CFC.abs J :=
    (CFC.abs_eq_cfc_norm J hJ).symm
  have hpoly : cfc (fun x : ℝ => 1-x*x) J = 1-J*J := by
    rw [cfc_sub (fun _ : ℝ => 1) (fun x : ℝ => x*x) J (by fun_prop) (by fun_prop),
      hone,
      cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) J (by fun_prop) (by fun_prop),
      hid]
  have hcomp := cfc_comp compressionDefectFunction (fun x : ℝ => 1-x*x) J hJ
    (by unfold compressionDefectFunction; fun_prop) (by fun_prop)
  rw [hpoly] at hcomp
  rw [← hcomp]
  have hfun : compressionDefectFunction ∘ (fun x : ℝ => 1-x*x) =
      (fun x : ℝ => 1-‖x‖) := by
    funext x
    simp only [Function.comp_apply, compressionDefectFunction]
    rw [show 1-(1-x*x) = x^2 by ring, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  rw [hfun, cfc_sub (fun _ : ℝ => 1) (fun x : ℝ => ‖x‖) J (by fun_prop) (by fun_prop),
    hone, habs]

/-- The exact nonlinear block trace identity used in Theorem 2.
Unlike equality of Gram traces, this applies the square-root function and
handles zero singular values and unequal block sizes. -/
theorem block_involution_absolute_trace_defect
    (J : Matrix ι ι ℝ) (H : Matrix κ κ ℝ) (X : Matrix ι κ ℝ)
    (hJ : J.IsHermitian) (hH : H.IsHermitian)
    (hU : Matrix.fromBlocks J X X.transpose H *
      Matrix.fromBlocks J X X.transpose H = 1) :
    Matrix.trace (1 - CFC.abs J) = (Fintype.card κ : ℝ) - Matrix.trace (CFC.abs H) := by
  have ht := rectangular_gram_cfc_trace X compressionDefectFunction compressionDefectFunction_zero
  have hd := block_involution_defects J H X hU
  rw [← hd.1, ← hd.2, hermitian_compression_defect_cfc J hJ,
    hermitian_compression_defect_cfc H hH] at ht
  calc
    Matrix.trace (1 - CFC.abs J) = Matrix.trace (1 - CFC.abs H) := ht
    _ = (Fintype.card κ : ℝ) - Matrix.trace (CFC.abs H) := by simp

#print axioms hermitian_compression_defect_cfc
#print axioms block_involution_absolute_trace_defect

end AiMath.Quantum
