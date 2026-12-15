module

public import Matrices.PolynomialMatrixDegree
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.Abel

@[expose] public section


namespace Matrices
open Matrix MvPolynomial
noncomputable section

variable {K σ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem matrixDegreeLE_const_smul {A : Matrix ι ι (MvPolynomial σ K)}
    {d : ℕ} (h : MatrixDegreeLE A d) (c : K) : MatrixDegreeLE (c • A) d := by
  intro i j
  change (c • A i j).totalDegree ≤ _
  rw [MvPolynomial.smul_eq_C_mul]
  exact (totalDegree_mul _ _).trans (by simpa using h i j)

omit [Fintype ι] [DecidableEq ι] in
theorem matrixDegreeLE_sub {A B : Matrix ι ι (MvPolynomial σ K)} {d : ℕ}
    (ha : MatrixDegreeLE A d) (hb : MatrixDegreeLE B d) : MatrixDegreeLE (A-B) d := by
  intro i j
  exact (totalDegree_sub _ _).trans (max_le (ha i j) (hb i j))

omit [Fintype ι] [DecidableEq ι] in
theorem matrixDegreeLE_sum {α : Type*} (s : Finset α)
    {A : α → Matrix ι ι (MvPolynomial σ K)} {d : ℕ}
    (h : ∀ a ∈ s, MatrixDegreeLE (A a) d) : MatrixDegreeLE (∑ a ∈ s,A a) d := by
  intro i j
  change ((∑ a ∈ s,A a) i j).totalDegree ≤ d
  simp only [Matrix.sum_apply]
  exact totalDegree_finsetSum_le fun a ha => h a ha i j

theorem aeval_monic_matrix (A : Matrix ι ι (MvPolynomial σ K))
    (p : Polynomial K) (hp : p.Monic) :
    Polynomial.aeval A p = A^p.natDegree + ∑ j ∈ Finset.range p.natDegree, p.coeff j • A^j := by
  rw [Polynomial.aeval_eq_sum_range,Finset.sum_range_succ,hp.coeff_natDegree,one_smul,add_comm]

/-- The diagonal-power relation supplied by Cayley–Hamilton has strictly lower degree. -/
theorem monic_matrix_remainder_degree (m : ℕ)
    (A D : Matrix ι ι (MvPolynomial σ K))
    (ha : MatrixDegreeLE A 1) (hd : MatrixDegreeLE D 1)
    (h0 : MatrixDegreeLE (A-D) 0)
    (p : Polynomial K) (hp : p.Monic) (hn : p.natDegree = m+1) :
    MatrixDegreeLE (D^(m+1)-Polynomial.aeval A p) m := by
  rw [aeval_monic_matrix A p hp,hn]
  have he : D^(m+1)-(A^(m+1)+∑ j ∈ Finset.range (m+1),p.coeff j • A^j) =
      (D^(m+1)-A^(m+1)) - ∑ j ∈ Finset.range (m+1),p.coeff j • A^j := by abel
  rw [he]
  apply matrixDegreeLE_sub
  · have hh : MatrixDegreeLE (D-A) 0 := by
      intro i j
      change (D i j-A i j).totalDegree ≤ 0
      rw [← neg_sub (A i j) (D i j),MvPolynomial.totalDegree_neg]
      exact h0 i j
    exact matrixDegreeLE_pow_sub_pow hd ha hh m
  · apply matrixDegreeLE_sum
    intro j hj
    have hl := Finset.mem_range.mp hj
    apply matrixDegreeLE_const_smul
    intro i k
    have hh : ((A^j) i k).totalDegree ≤ j := by
      simpa only [mul_one] using matrixDegreeLE_pow ha j i k
    exact hh.trans (by omega)

end
end Matrices
