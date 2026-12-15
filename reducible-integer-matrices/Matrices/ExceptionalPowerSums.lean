module

public import Matrices.ExceptionalRegular
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

namespace Matrices

open MvPolynomial Finset

/-- Uniform completion bound from the first r weighted power sums,
allowing arbitrary nonzero multiplicities in the coefficient field. -/
theorem exceptional_power_sums {r : ℕ} {K : Type*} [Field K]
    (w s : Fin r → K) (hw : ∀ i, w i ≠ 0)
    (hc : ∀ i : Fin r, ((i.val+1:ℕ):K) ≠ 0)
    (S : Finset (Fin r → K)) (hi : ∀ x ∈ S, Function.Injective x)
    (hs : ∀ x ∈ S, ∀ i : Fin r, ∑ j, w j * x j ^ (i.val+1) = s i) :
    S.card ≤ (r*r+1)^r := by
  let f (i : Fin r) : MvPolynomial (Fin r) K :=
    (∑ j, C (w j) * X j ^ (i.val+1)) + C (-s i)
  have hd (i : Fin r) : (f i).totalDegree ≤ r := by
    refine (totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le fun j _ => ?_)
      (by simp))
    exact (totalDegree_mul _ _).trans (by simp)
  have he (x : Fin r → K) (hx : x ∈ S) (i : Fin r) : eval x (f i) = 0 := by
    simp [f, hs x hx i]
  have hJ (x : Fin r → K) (hx : x ∈ S) :
      (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0 := by
    let a (i : Fin r) : K := (i.val+1:ℕ)
    have hm : (Matrix.of fun i j => eval x (pderiv j (f i))) =
        Matrix.diagonal a * (Matrix.vandermonde x).transpose * Matrix.diagonal w := by
      ext i j
      simp only [Matrix.of_apply, f, map_add, pderiv_C, add_zero, map_sum,
        pderiv_C_mul, pderiv_pow, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [sum_eq_single_of_mem j (mem_univ _) (by
        intro k _ hkj
        simp [pderiv_X_of_ne hkj])]
      simp [a]
      ring
    rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hc i)
      (Matrix.det_vandermonde_ne_zero_iff.mpr (hi x hx)))
      (prod_ne_zero_iff.mpr fun i _ => hw i)
  simpa using exceptional_regular_bound f hd S he hJ

end Matrices
