module

public import AiMath.QuantumMatrixSpectralBounds
public import AiMath.QuantumMatrixProjection

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix
variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem frame_spectral_data (X : Matrix κ κ ℝ) (hX : X.IsHermitian) :
    ∃ U : Matrix κ κ ℝ, U*U.transpose=1 ∧ U.transpose*U=1 ∧
      X=U*diagonal hX.eigenvalues*U.transpose := by
  let U : Matrix κ κ ℝ := hX.eigenvectorUnitary
  refine ⟨U,?_,?_,?_⟩
  · simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hX.eigenvectorUnitary
  · simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hX.eigenvectorUnitary
  · simpa only [U,Unitary.conjStarAlgAut_apply,Unitary.coe_star,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,Function.comp_apply,RCLike.ofReal_real_eq_id,
      Function.id_comp,id_eq] using hX.spectral_theorem

 theorem quadratic_bound_of_eigenvalues (X : Matrix κ κ ℝ) (hX : X.IsHermitian) (t : ℝ)
    (he : ∀ i, hX.eigenvalues i ≤ t) (y : κ → ℝ) :
    y ⬝ᵥ (X *ᵥ y) ≤ t*(y ⬝ᵥ y) := by
  obtain ⟨U,hU,hU',hx⟩ := frame_spectral_data X hX
  let z := U.transpose *ᵥ y
  have hz : ∑ i,(z i)^2 = y ⬝ᵥ y := by
    simpa [z,dotProduct,pow_two] using orthogonal_square_sum U.transpose (by simpa using hU) y
  have hquad : y ⬝ᵥ (X *ᵥ y) = ∑ i,hX.eigenvalues i*(z i)^2 := by
    conv_lhs => rw [hx]
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    rw [← Matrix.dotProduct_transpose_mulVec U (diagonal hX.eigenvalues *ᵥ z) y]
    simp only [Matrix.mulVec_diagonal,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    change (hX.eigenvalues i*z i)*z i=hX.eigenvalues i*(z i)^2
    ring
  rw [hquad,← hz,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i) (sq_nonneg _)

private theorem frame_conjugate_pow (U : Matrix κ κ ℝ) (a : κ → ℝ)
    (hu : U*U.transpose=1) (hu' : U.transpose*U=1) (k : ℕ) :
    (U*diagonal a*U.transpose)^k = U*diagonal (fun i => (a i)^k)*U.transpose := by
  induction k with
  | zero => simp [hu]
  | succ k ih =>
    rw [pow_succ,ih]
    calc
      _ = U*diagonal (fun i => a i^k)*(U.transpose*U)*diagonal a*U.transpose := by noncomm_ring
      _ = U*(diagonal (fun i => a i^k)*diagonal a)*U.transpose := by rw [hu']; simp only [mul_one,mul_assoc]
      _ = _ := by simp only [diagonal_mul_diagonal,pow_succ]

 theorem hermitian_trace_even_power (X : Matrix κ κ ℝ) (hX : X.IsHermitian) (p : ℕ) :
    trace (X^(2*p)) = ∑ i, (hX.eigenvalues i)^(2*p) := by
  obtain ⟨U,hU,hU',hx⟩ := frame_spectral_data X hX
  conv_lhs => rw [hx]
  rw [frame_conjugate_pow U _ hU hU',trace_mul_cycle, hU',Matrix.one_mul,trace_diagonal]

 theorem quadratic_failure_trace_bound (X : Matrix κ κ ℝ) (hX : X.IsHermitian)
    (t : ℝ) (ht : 0≤t) (p : ℕ)
    (hbad : ∃ y : κ → ℝ, t*(y ⬝ᵥ y) < y ⬝ᵥ (X *ᵥ y)) :
    t^(2*p) ≤ trace (X^(2*p)) := by
  have he : ∃ i, t < hX.eigenvalues i := by
    by_contra hn
    push Not at hn
    obtain ⟨y,hy⟩ := hbad
    exact (not_lt_of_ge (quadratic_bound_of_eigenvalues X hX t hn y)) hy
  obtain ⟨i,hi⟩ := he
  rw [hermitian_trace_even_power X hX]
  apply (pow_le_pow_left₀ ht hi.le (2*p)).trans
  apply Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _


#print axioms quadratic_failure_trace_bound
end AiMath.Quantum
