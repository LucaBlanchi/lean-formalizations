module

public import Proofs.Generator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Mat ι} {u e x : ℝ}

theorem beta_lip (hu : 0 ≤ u) (he : 0 ≤ e) (hx : 0 ≤ x) :
    |beta u e - beta u x| ≤ u^2*|x-e| := by
  have hh : beta u e - beta u x = u^2*(x-e)/((1+u*e)*(1+u*x)) := by
    unfold beta;field_simp;ring
  rw [hh,abs_div,abs_of_pos (by positivity : 0 < (1+u*e)*(1+u*x)),abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))

omit [DecidableEq ι] in
theorem fro_to_rt (A : Mat ι) : fro A = rt (Aᴴ * A) := by
  rw [rt,trace_mul_comm]
  simp only [trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.re_sum,Complex.ofReal_re,Complex.sq_norm,fro]

omit [DecidableEq ι] in
theorem defect_pos (Z : Mat ι) (e : ℝ) (b : Bits ι) : 0 ≤ defect Z e b :=
  sum_nonneg fun _ _ => by unfold dormant;split;exact le_rfl;exact sq_nonneg _

theorem offFourth_pos (Z : Mat ι) : 0 ≤ offFourth Z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split;exact le_rfl;positivity

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u)
include h hu

theorem contract_fro (b : Bits ι) (A : Mat ι) : fro (Y P u b * A) ≤ fro A := by
  let Z := Y P u b
  have hz : Zᴴ = Z := (h.y_pos hu b).isHermitian.eq
  have hh : PosSemidef (Z-Z*Z) := by
    rw [←eq_sub_of_add_eq' (h.yy hu b)]
    apply PosSemidef.smul _ (by exact_mod_cast hu : (0:ℂ) ≤ u)
    change PosSemidef (Z * mask 0 b * Z)
    nth_rw 2 [←hz]
    apply PosSemidef.mul_mul_conjTranspose_same
    refine posSemidef_diagonal_iff.mpr fun j => ?_
    cases b j <;> simp [bit]
  have h0 := (posSemidef_conjTranspose_mul_self (1-Z)).add (hh.add hh)
  rw [conjTranspose_sub,conjTranspose_one,hz,sub_mul,one_mul,mul_sub,mul_one,
    show (1-Z-(Z-Z*Z))+(Z-Z*Z+(Z-Z*Z)) = 1-Z*Z by abel] at h0
  have hv := (h0.conjTranspose_mul_mul_same A).trace_nonneg.1
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,←Matrix.mul_assoc,Matrix.mul_assoc (Aᴴ * Z),
    trace_sub,Complex.sub_re] at hv
  change fro (Z*A) ≤ _
  rw [fro_to_rt,fro_to_rt,conjTranspose_mul,hz]
  exact sub_nonneg.mp hv

theorem residue_fro (he : 0 ≤ e) (b : Bits ι) :
    fro (residue (Y P u b) u e b) ≤ u^4*defect (Y P u b) e b := by
  refine (h.contract_fro hu b _).trans ?_
  rw [defect,Finset.mul_sum]
  apply sum_le_sum;intro i _
  simp only [diagonalError,diagonal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,←Finset.mul_sum]
  refine (mul_le_of_le_one_right (sq_nonneg _) ((h.row_sum hu b i).trans (h.y_diag hu b i).2)).trans ?_
  unfold correction dormant
  split
  · simp
  refine (pow_le_pow_left₀ (abs_nonneg _) (beta_lip hu he (h.y_diag hu b i).1) 2).trans_eq ?_
  rw [mul_pow,sq_abs];ring

end Projection
end ManovaMoments
