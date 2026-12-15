module

public import Matrices.PrescribedCentralRoots
public import Matrices.PrescribedDiscr

@[expose] public section

namespace Matrices.Prescribed
open Matrix Polynomial
noncomputable section

def quadratic (α β : ℝ) : ℝ[X] := (X - C α)^2 + C (β^2)

theorem realRoot_charpoly (a : ℕ) (α : ℝ) :
    (realRoot (Fin a) α).charpoly = (X-C α)^a := by
  apply Polynomial.funext
  intro t
  rw [eval_charpoly,realRoot,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,← sub_smul,Matrix.det_smul,det_one]
  simp

theorem complexRoot_charpoly (a : ℕ) (α β : ℝ) :
    (complexRoot a α β).charpoly = (quadratic α β)^a := by
  apply Polynomial.funext
  intro t
  let z : ℂ := ((t-α : ℝ) : ℂ) + β * Complex.I
  have he : Matrix.scalar (Dbl a) t - complexRoot a α β =
      realForm (z • (1 : Csq a)) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [realForm,center,toRows,complexRoot,complexJ,Matrix.one_apply,
        Matrix.scalar_apply,Matrix.diagonal_apply,z] <;> split <;> simp
  rw [eval_charpoly,he,realForm_det,det_smul,det_one,mul_one,norm_pow,
    ← pow_mul,Nat.mul_comm,pow_mul,Complex.sq_norm,Complex.normSq_apply]
  simp [quadratic,z,sq]

theorem realRoot_annihilated (a : ℕ) (α : ℝ) :
    aeval (realRoot (Fin a) α) (X-C α) = 0 := by
  rw [map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,realRoot,sub_self]

theorem complexRoot_annihilated (a : ℕ) (α β : ℝ) :
    aeval (complexRoot a α β) (quadratic α β) = 0 := by
  have hj : complexJ a * complexJ a = -1 := by
    rw [complexJ,fromBlocks_multiply]
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.one_apply]
  rw [quadratic,map_add,map_pow,map_sub,aeval_X,aeval_C,aeval_C,
    Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,complexRoot,
    add_sub_cancel_left,sq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hj,smul_neg,sq,
    neg_add_cancel]

theorem quadratic_degree (α β : ℝ) : (quadratic α β).degree = 2 := by
  rw [quadratic,degree_add_eq_left_of_degree_lt]
  · simp [degree_pow]
  exact degree_C_le.trans_lt (by simp [degree_pow])

theorem quadratic_discr (α β : ℝ) : Real.sqrt |(quadratic α β).discr| = 2 * |β| := by
  have he : quadratic α β = X^2 - C (2*α)*X + C (α^2+β^2) := by
    simp only [quadratic,map_add,map_mul,map_pow,map_ofNat]
    ring
  rw [discr_of_degree_eq_two (quadratic_degree α β),he]
  trans Real.sqrt (|-((2*β)^2)|)
  · congr 2
    simp [coeff_X_pow,coeff_X,-map_pow,-map_add]
    ring
  rw [abs_neg,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

end
end Matrices.Prescribed
