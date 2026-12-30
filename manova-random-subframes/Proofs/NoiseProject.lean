module

public import Proofs.NoiseGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

def R (F : Matrix κ ι ℂ) (S : Finset ι) :=
  1 - cols F S * (gram F S)⁻¹ * (cols F S)ᴴ

def residual (F : Matrix κ ι ℂ) (S : Finset ι) := Fᴴ * R F S * F
def dist (F : Matrix κ ι ℂ) (S : Finset ι) (i : ι) := (residual F S i i).re

omit [Fintype ι] in
theorem R_kill (h : PosDef (gram F S)) : R F S * cols F S = 0 := by
  rw [R,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc]
  change cols F S - cols F S * ((gram F S)⁻¹ * gram F S) = 0
  rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),Matrix.mul_one,sub_self]

omit [Fintype ι] in
theorem R_proj (h : PosDef (gram F S)) : Projection (R F S) := by
  constructor
  · rw [R,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,h.inv.isHermitian.eq,Matrix.mul_assoc]
  conv_lhs => rhs; unfold R
  rw [Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,←Matrix.mul_assoc,R_kill h,
    Matrix.zero_mul,Matrix.zero_mul,sub_zero]

omit [Fintype ι] in
theorem R_trace (h : PosDef (gram F S)) :
    rt (R F S) = (Fintype.card κ:ℝ)-S.card := by
  rw [R,rt_sub,rt_one,Matrix.mul_assoc,rt,trace_mul_comm,Matrix.mul_assoc]
  change _ - (trace ((gram F S)⁻¹ * gram F S)).re = _
  rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),trace_one,Fintype.card_coe,
    Complex.natCast_re]

omit [Fintype ι] in
theorem residual_star (h : PosDef (gram F S)) :
    IsHermitian (residual F S) := by
  rw [IsHermitian,residual,conjTranspose_mul,conjTranspose_mul,
    (R_proj h).star,conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype ι] in
theorem dist_eq (h : PosDef (gram F S)) (i : ι) :
    (dist F S i:ℂ) = residual F S i i := by
  have he := (residual_star h).apply i i
  refine Complex.ext ?_ ?_
  · rfl
  exact (Complex.conj_eq_iff_im.mp he).symm


end Noise

end ManovaMoments
