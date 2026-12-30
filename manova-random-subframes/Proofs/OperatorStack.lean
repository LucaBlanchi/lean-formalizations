module

public import Proofs.OperatorPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}

def stack (U : J → Matrix ι ι ℝ) : Matrix (J × ι) ι ℝ :=
  Matrix.of fun z i => U z.1 z.2 i

omit [DecidableEq ι] [DecidableEq J] in
theorem stack_square (U : J → Matrix ι ι ℝ) :
    (stack U)ᴴ * stack U = ∑ j, (U j)ᴴ * U j := by
  ext i l
  simp [stack,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

theorem stack_weighted (U : J → Matrix ι ι ℝ) (t : J → ℝ) :
    (stack U)ᴴ * diagonal (fun z => t z.1) * stack U = ∑ j, t j • ((U j)ᴴ * U j) := by
  ext i l
  rw [Matrix.mul_apply]
  simp only [mul_diagonal]
  simp only [stack,Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

open scoped MatrixOrder in
theorem square_factor (h : PosSemidef A) : ∃ U, A = (U:Matrix ι ι ℝ)ᴴ * U :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg

omit [DecidableEq ι] in
theorem total_nonneg (h : PosSemidef A) : 0 ≤ total A := by
  simpa [dotProduct,mulVec,total] using h.dotProduct_mulVec_nonneg (fun _ => 1)

omit [DecidableEq ι] [DecidableEq J] in
theorem total_sum (W : J → Matrix ι ι ℝ) (t : J → ℝ) :
    total (∑ j, t j • W j) = ∑ j, t j * total (W j) := by
  simp only [total,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm (f:=fun i j => ∑ k, t k * W k i j)]
  simp_rw [sum_comm (f:=fun i k => t k * W k i _)]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Operator

end ManovaMoments
