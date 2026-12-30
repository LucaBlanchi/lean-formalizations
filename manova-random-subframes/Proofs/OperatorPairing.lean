module

public import Proofs.OperatorCone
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

def coeffs (l : Matrix ι ι ℝ →ₗ[ℝ] ℝ) :=
  sym (Matrix.of fun i j => l (Matrix.single i j 1))

theorem diagonal_pair (l : Matrix ι ι ℝ →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    l (diagonal x) = ∑ i, x i * coeffs l i i := by
  rw [←Matrix.sum_single_eq_diagonal,map_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : Matrix.single i i (x i) = x i • (Matrix.single i i (1:ℝ)) := by simp
  rw [he,map_smul,smul_eq_mul]
  simp only [coeffs,sym,Matrix.smul_apply,Matrix.add_apply,conjTranspose_apply,star_trivial,
    Matrix.of_apply,smul_eq_mul]
  ring

theorem rank_pair (l : Matrix ι ι ℝ →ₗ[ℝ] ℝ) (v : ι → ℝ) :
    l (vecMulVec v v) = v ⬝ᵥ coeffs l *ᵥ v := by
  let L : Matrix ι ι ℝ := Matrix.of fun i j => l (Matrix.single i j 1)
  have he : l (vecMulVec v v) = v ⬝ᵥ L *ᵥ v := by
    rw [Matrix.matrix_eq_sum_single (vecMulVec v v),map_sum]
    simp only [map_sum,dotProduct,mulVec,Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hh : Matrix.single i j (v i*v j) = (v i*v j) • Matrix.single i j (1:ℝ) := by simp
    rw [vecMulVec_apply,hh,map_smul,smul_eq_mul]
    unfold L;rw [Matrix.of_apply]; ring
  change _ = v ⬝ᵥ ((2:ℝ)⁻¹ • (L+Lᴴ)) *ᵥ v
  rw [he,smul_mulVec,add_mulVec,dotProduct_smul,dotProduct_add,conjTranspose_eq_transpose_of_trivial,
    ←vecMul_transpose Lᵀ v,transpose_transpose,dotProduct_comm v (v ᵥ* L),←dotProduct_mulVec,smul_eq_mul]
  ring

end Operator

end ManovaMoments
