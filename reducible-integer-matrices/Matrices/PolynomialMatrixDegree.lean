module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Matrix.Mul

@[expose] public section


namespace Matrices
open Matrix MvPolynomial
variable {K σ ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- An entrywise total-degree bound for a polynomial matrix. -/
def MatrixDegreeLE (A : Matrix ι ι (MvPolynomial σ K)) (d : ℕ) : Prop :=
  ∀ i j, (A i j).totalDegree ≤ d

omit [DecidableEq ι] in
theorem matrixDegreeLE_mul {A B : Matrix ι ι (MvPolynomial σ K)} {a b : ℕ}
    (ha : MatrixDegreeLE A a) (hb : MatrixDegreeLE B b) : MatrixDegreeLE (A*B) (a+b) := by
  intro i j
  change (∑ k, A i k * B k j).totalDegree ≤ _
  exact totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans
    (Nat.add_le_add (ha i k) (hb k j))

omit [Fintype ι] [DecidableEq ι] in
theorem matrixDegreeLE_add {A B : Matrix ι ι (MvPolynomial σ K)} {d : ℕ}
    (ha : MatrixDegreeLE A d) (hb : MatrixDegreeLE B d) : MatrixDegreeLE (A+B) d := by
  intro i j
  exact (totalDegree_add _ _).trans (max_le (ha i j) (hb i j))

omit [Fintype ι] in
theorem matrixDegreeLE_one : MatrixDegreeLE (1 : Matrix ι ι (MvPolynomial σ K)) 0 := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem matrixDegreeLE_pow {A : Matrix ι ι (MvPolynomial σ K)} {d : ℕ}
    (h : MatrixDegreeLE A d) (m : ℕ) : MatrixDegreeLE (A^m) (m*d) := by
  induction m with
  | zero => simpa using matrixDegreeLE_one (K := K) (σ := σ) (ι := ι)
  | succ m ih =>
    rw [pow_succ]
    simpa [Nat.succ_mul] using matrixDegreeLE_mul ih h

/-- The leading homogeneous matrix part cancels in a difference of powers. -/
theorem matrixDegreeLE_pow_sub_pow {A D : Matrix ι ι (MvPolynomial σ K)}
    (ha : MatrixDegreeLE A 1) (hd : MatrixDegreeLE D 1)
    (h0 : MatrixDegreeLE (A-D) 0) (m : ℕ) :
    MatrixDegreeLE (A^(m+1)-D^(m+1)) m := by
  induction m with
  | zero => simpa only [zero_add,pow_one] using h0
  | succ m ih =>
    have he : A^(m+1+1)-D^(m+1+1) =
        (A^(m+1)-D^(m+1))*A + D^(m+1)*(A-D) := by
      rw [sub_mul,mul_sub,← pow_succ,← pow_succ]
      exact (sub_add_sub_cancel _ _ _).symm
    rw [show m.succ+1 = m+1+1 by omega, he]
    apply matrixDegreeLE_add (matrixDegreeLE_mul ih ha)
    simpa only [mul_one,add_zero] using matrixDegreeLE_mul (matrixDegreeLE_pow hd (m+1)) h0

end Matrices
