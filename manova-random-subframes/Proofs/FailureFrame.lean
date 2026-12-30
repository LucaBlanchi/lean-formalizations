module

public import Proofs.FailureCofactors
public import Proofs.FailureEnum
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Failure
open Filter Topology MeasureTheory
open scoped NNReal
def T : Matrix Row Row ℤ := !![1,102,0,0;1,0,101,0;1,0,0,114;0,1,0,70]
def d : Row → ℤ := ![999999997,999989595,999989799,999982104]

theorem decomposition : C = diagonal d + Tᵀ*T := by
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,Fintype.sum_empty]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem V_eq : V = C*B := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_succ,Fintype.sum_empty]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem gram_diagonal : ∀ i, (Bᵀ*V) i i = den := by
  simp only [Matrix.mul_apply,Fin.sum_univ_succ,Fintype.sum_empty,Row,Col]
  decide +kernel

theorem C_pd : PosDef (cast C) := by
  have h : ∀ i, 0 < d i := by decide +kernel
  have he : cast C = diagonal (fun i => (d i:ℂ)) + (cast T)ᴴ*cast T := by
    rw [decomposition,←cast_trans,←cast_mul]
    ext i j : 2
    simp [cast,Matrix.diagonal_apply,apply_ite]
  rw [he]
  apply PosDef.add_posSemidef _ (posSemidef_conjTranspose_mul_self _)
  exact posDef_diagonal_iff.mpr (fun i => by exact_mod_cast h i)

open scoped MatrixOrder in
def R := CFC.sqrt (cast C)
def F := ((Real.sqrt den:ℂ)⁻¹) • (R*cast B)

open scoped MatrixOrder in
theorem R_mul : Rᴴ*R = cast C := by
  have hu : Rᴴ = R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (cast C))
  rw [hu]
  exact CFC.sqrt_mul_sqrt_self _ C_pd.posSemidef.nonneg

theorem R_unit : IsUnit R :=
  isUnit_of_mul_isUnit_right (show IsUnit (Rᴴ*R) by rw [R_mul];exact C_pd.isUnit)

theorem scalar_sq : ((Real.sqrt den:ℂ)⁻¹)*((Real.sqrt den:ℂ)⁻¹) = (den:ℂ)⁻¹ := by
  rw [←mul_inv,←sq,←Complex.ofReal_pow,Real.sq_sqrt (by norm_num [den])]
  simp

theorem unit_columns (i : Col) : (Fᴴ*F) i i = 1 := by
  rw [F,conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,scalar_sq,conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Rᴴ,
    R_mul,←cast_mul,←V_eq,←cast_trans,←cast_mul]
  simp [cast,gram_diagonal,den]

end Failure

end ManovaMoments
