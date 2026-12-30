module

public import Proofs.FailureData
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
theorem det4_spec (A : Matrix Row Row ℤ) : det4 A = A.det := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,det_fin_three,det4,minor]
  ring!

theorem adj_spec (A : Matrix Row Row ℤ) : adjTrace A = A.adjugate.trace := by
  simp [trace,Fin.sum_univ_succ,adjugate_fin_succ_eq_det_submatrix,det_fin_three,adjTrace,
    minor]
  ring!

def cast {I J : Type} (A : Matrix I J ℤ) := A.map (Int.castRingHom ℂ)

theorem cast_mul {I J K : Type} [Fintype J] (A : Matrix I J ℤ) (D : Matrix J K ℤ) :
    cast (A*D) = cast A * cast D := by
  ext i j : 2
  simp [cast,Matrix.mul_apply]

theorem cast_trans {I J : Type} (A : Matrix I J ℤ) :
    cast Aᵀ = (cast A)ᴴ := by ext i j : 2; simp [cast]

theorem cast_det (A : Matrix Row Row ℤ) : (cast A).det = (det4 A:ℂ) := by
  rw [det4_spec]
  exact ((Int.castRingHom ℂ).map_det A).symm

theorem cast_adj (A : Matrix Row Row ℤ) :
    (cast A).adjugate.trace = (adjTrace A:ℂ) := by
  rw [adj_spec]
  change ((Int.castRingHom ℂ).mapMatrix A).adjugate.trace = _
  rw [← RingHom.map_adjugate]
  simp [RingHom.mapMatrix_apply,trace]

end Failure

end ManovaMoments
