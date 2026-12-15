module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section


namespace Matrices

open Matrix Polynomial

/-- The arithmetic step in §5. The adjugate extracts the leading coefficient
times the Vandermonde determinant from the sampled polynomial values.
The modulus need not be prime, and the sample points may coincide. -/
theorem dvd_vandermonde_of_dvd_eval
    {m : ℕ} {q : ℤ} {P : ℤ[X]} (hP : P.Monic) (hm : P.natDegree = m)
    (x : Fin (m + 1) → ℤ) (hx : ∀ i, q ∣ P.eval (x i)) :
    q ∣ ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  let c : Fin (m + 1) → ℤ := fun i => P.coeff i.val
  have hc : c (Fin.last m) = 1 := by
    change P.coeff m = 1
    rw [← hm, hP.coeff_natDegree]
  have hvals : (vandermonde x) *ᵥ c = fun i => P.eval (x i) := by
    funext i
    rw [Polynomial.eval_eq_sum_range, hm, ← Fin.sum_univ_eq_sum_range]
    simp only [Matrix.mulVec, dotProduct, vandermonde_apply, c, mul_comm]
  have hlead : q ∣ (adjugate (vandermonde x) *ᵥ (vandermonde x *ᵥ c)) (Fin.last m) := by
    rw [hvals]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (hx i) _
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
      hc, smul_eq_mul, mul_one, det_vandermonde] at hlead
  exact hlead

end Matrices
