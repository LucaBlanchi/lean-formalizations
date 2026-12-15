module

public import Matrices.GraphRational
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section


namespace Matrices
open Matrix
noncomputable section

variable {l k q : ℕ} [NeZero q] (c : GraphCode q l k)
    (Z : Matrix (Fin (l+1)) (Fin (k+1)) ℤ)

/-- Column 0 is q times the first unit vector. Each subsequent column
subtracts a multiple of that vector from the corresponding unit vector. -/
def graphBasis : Matrix (Fin (k+1)) (Fin (k+1)) ℤ :=
  Matrix.of fun i j => if i = 0 then
    (if j = 0 then (q : ℤ) else -((graphV c j).val : ℤ)) else if i = j then 1 else 0

theorem graphBasis_det : (graphBasis c).det = q := by
  have h : (graphBasis c).IsUpperTriangular := by
    intro i j h
    change j < i at h
    have hi : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) h).ne'
    simp [graphBasis, hi, h.ne']
  rw [det_of_isUpperTriangular h, Fin.prod_univ_succ]
  simp [graphBasis]

theorem graphNumerator_mul_dvd (i : Fin (l+1)) (j : Fin (k+1)) :
    (q : ℤ) ∣ (graphNumerator c Z * graphBasis c) i j := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero => simp [graphBasis]
  | succ j =>
    simp [graphBasis, graphResidue, vecMulVec, graphV]

/-- An integral sublattice of the rational graph with determinant factor q. -/
theorem graphRational_integral_basis :
    ∃ B : Matrix (Fin (k+1)) (Fin (k+1)) ℤ,
      B.det = q ∧ ∃ N : Matrix (Fin (l+1)) (Fin (k+1)) ℤ,
        graphRational c Z * B.map (Int.castRingHom ℚ) = N.map (Int.castRingHom ℚ) := by
  choose a ha using graphNumerator_mul_dvd c Z
  refine ⟨graphBasis c, graphBasis_det c, Matrix.of a, ?_⟩
  ext i j
  apply mul_left_cancel₀ (show (q : ℚ) ≠ 0 by exact_mod_cast NeZero.ne q)
  rw [Matrix.mul_apply, Finset.mul_sum]
  simp only [← mul_assoc, graphRational_mul, Matrix.map_apply, Int.coe_castRingHom,
    Matrix.of_apply]
  have h := ha i j
  rw [Matrix.mul_apply] at h
  exact_mod_cast h

end
end Matrices
