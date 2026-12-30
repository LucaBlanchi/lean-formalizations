module

public import Proofs.FailureLaw
public import Proofs.FailureFrame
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
def powers (b : Bits Col) := fun i => level (b i)

theorem sum8_eq (f : Col → ℤ) : sum8 f = ∑ i, f i := by
  simp [sum8,Fin.sum_univ_succ,Col,add_assoc]

theorem M_eq (b : Bits Col) :
    cast (M b) = (den:ℂ) • (1 : Mat Row) +
      (cast B * diagonal (fun i => (powers b i:ℂ)) * (cast V)ᴴ) := by
  ext i j : 2
  simp [M,cast,sum8_eq,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.one_apply,
    powers,level_cast,apply_ite]

theorem intertwine (b : Bits Col) :
    (den:ℂ) • ((1 + powerMatrix F (powers b))*R) = R*cast (M b) := by
  have he : (den:ℂ) ≠ 0 := by norm_num [den]
  rw [M_eq,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.one_mul,
    smul_add,powerMatrix,F,conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,scalar_sq,Matrix.smul_mul,
    smul_smul,mul_inv_cancel₀ he,one_smul,V_eq,cast_mul,conjTranspose_mul,conjTranspose_mul,
    C_pd.isHermitian.eq,←R_mul]
  simp only [Matrix.mul_assoc]

theorem invert (b : Bits Col) :
    powerW F (powers b)*R = (den:ℂ) • (R*(cast (M b))⁻¹) := by
  have hd : IsUnit (cast (M b)).det := by
    rw [cast_det,isUnit_iff_ne_zero]
    exact_mod_cast (det_pos b).ne'
  have he := congrArg (fun A => powerW F (powers b)*A*(cast (M b))⁻¹) (intertwine b)
  rw [Matrix.mul_smul,←Matrix.mul_assoc,powerW_right,Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_assoc _ _ (cast (M b))⁻¹, Matrix.mul_assoc R, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one] at he
  exact he.symm

theorem trace_eq (b : Bits Col) :
    rt (powerW F (powers b)) = (den:ℝ)*adjTrace (M b)/det4 (M b) := by
  have hu := (Matrix.isUnit_iff_isUnit_det R).mp R_unit
  have he := congrArg (fun A => (R⁻¹*A).trace) (invert b)
  rw [trace_mul_comm,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one,
    Matrix.mul_smul,←Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
    trace_smul,Matrix.inv_def,trace_smul,cast_adj,cast_det,Ring.inverse_eq_inv'] at he
  rw [rt,he,smul_eq_mul,smul_eq_mul,div_eq_mul_inv]
  rw [mul_comm _ (adjTrace (M b):ℂ),←mul_assoc]
  conv_rhs => rw [←Complex.ofReal_re ((den:ℝ)*adjTrace (M b)*(det4 (M b):ℝ)⁻¹)]
  simp

end Failure

end ManovaMoments
