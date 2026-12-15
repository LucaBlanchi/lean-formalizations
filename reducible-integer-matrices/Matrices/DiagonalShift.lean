module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Data.Matrix.Basis

@[expose] public section


/-! The diagonal perturbation used for noncyclic matrices in §4. -/
namespace Matrices

open Polynomial

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem charmatrix_add_single_diag (A : Matrix ι ι R) (i : ι) (t : R) :
    (A + Matrix.single i i t).charmatrix =
      A.charmatrix.updateRow i (A.charmatrix i + (-C t) • Pi.single i 1) := by
  ext j k : 1
  by_cases hj : j = i
  · subst j
    rw [Matrix.updateRow_self]
    by_cases hk : k = i
    · subst k
      simp [sub_eq_add_neg, add_comm, add_left_comm]
    · simp [Matrix.charmatrix_apply, Matrix.single_apply_of_col_ne _ _ (Ne.symm hk), hk]
  · rw [Matrix.updateRow_ne hj]
    simp [Matrix.charmatrix_apply, Matrix.single_apply_of_row_ne (Ne.symm hj)]

theorem charpoly_add_single_diag (A : Matrix ι ι R) (i : ι) (t : R) :
    (A + Matrix.single i i t).charpoly =
      A.charpoly - C t * A.charmatrix.adjugate i i := by
  rw [Matrix.charpoly, charmatrix_add_single_diag, Matrix.det_updateRow_add,
    Matrix.updateRow_eq_self, Matrix.det_updateRow_smul, ← Matrix.adjugate_apply,
    neg_mul, ← sub_eq_add_neg, Matrix.charpoly]

theorem cofactor_eq_charpoly {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) :
    A.charmatrix.adjugate i i = (A.submatrix i.succAbove i.succAbove).charpoly := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul, neg_sq, one_pow, one_pow,
    one_mul, Matrix.charpoly]
  congr 1
  ext j k : 1
  simp [Matrix.charmatrix_apply, Matrix.diagonal_apply]

theorem cofactor_monic {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) : (A.charmatrix.adjugate i i).Monic := by
  rw [cofactor_eq_charpoly]
  exact Matrix.charpoly_monic _

theorem cofactor_natDegree [Nontrivial R] {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) : (A.charmatrix.adjugate i i).natDegree = n := by
  rw [cofactor_eq_charpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

end Matrices
