module

public import Matrices.InverseEigenvalueDegree
public import Matrices.PolynomialFiberBound
public import Mathlib.LinearAlgebra.Matrix.Diagonal

@[expose] public section


namespace Matrices
open Matrix MvPolynomial
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

def variableDiagonalMatrix (C₀ : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
  diagonal (fun i => X i) + C₀.map MvPolynomial.C

theorem variableDiagonalMatrix_eval (C₀ : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    (MvPolynomial.aeval x).mapMatrix (variableDiagonalMatrix C₀) = diagonal x + C₀ := by
  ext i j
  by_cases h : i = j <;> simp [variableDiagonalMatrix,h]

/-- Fixing all off-diagonal entries and the characteristic polynomial leaves
at most n^n possible diagonal vectors. -/
theorem inverse_eigenvalue_card (C₀ : Matrix (Fin n) (Fin n) K)
    (p : Polynomial K) (hp : p.Monic) (hn : p.natDegree = n) (hn0 : 0 < n)
    (s : Finset (Fin n → K))
    (hs : ∀ x ∈ s, (diagonal x+C₀).charpoly = p) : s.card ≤ n^n := by
  classical
  let D : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) := diagonal fun i => X i
  let A := variableDiagonalMatrix C₀
  have hd : MatrixDegreeLE D 1 := by
    intro i j
    by_cases h : i = j <;> simp [D,h]
  have hc : MatrixDegreeLE (C₀.map (MvPolynomial.C : K → MvPolynomial (Fin n) K)) 0 := by
    intro i j
    simp
  have ha : MatrixDegreeLE A 1 := by
    apply matrixDegreeLE_add hd
    exact fun i j => (hc i j).trans (by omega)
  have h0 : MatrixDegreeLE (A-D) 0 := by
    simpa only [A,variableDiagonalMatrix,D,add_sub_cancel_left] using hc
  let r (i : Fin n) := (D^n - Polynomial.aeval A p) i i
  apply lower_degree_fiber_card n n r
  · intro i
    have he : n = (n-1)+1 := by omega
    have h := monic_matrix_remainder_degree (n-1) A D ha hd h0 p hp (hn.trans he)
    rw [← he] at h
    exact (h i i).trans_lt (by omega)
  · intro x hx i
    have he : (MvPolynomial.aeval x).mapMatrix (Polynomial.aeval A p) = 0 := by
      rw [← Polynomial.aeval_algHom_apply,variableDiagonalMatrix_eval]
      rw [← hs x hx,Matrix.aeval_self_charpoly]
    have he' : eval x ((Polynomial.aeval A p) i i) = 0 :=
      congrArg (fun M => M i i) he
    change x i ^ n = eval x ((D^n - Polynomial.aeval A p) i i)
    rw [Matrix.sub_apply,map_sub,he',sub_zero]
    simp [D,Matrix.diagonal_pow]

end
end Matrices
