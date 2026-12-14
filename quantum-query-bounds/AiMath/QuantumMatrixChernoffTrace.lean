module

public import AiMath.QuantumMatrixChernoffScalar
public import AiMath.QuantumMatrixSpectralBounds

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem conjugate_pow (U : Matrix ι ι ℝ) (a : ι → ℝ)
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

private theorem trace_conjugate_pair (U V : Matrix ι ι ℝ) (a b : ι → ℝ) :
    trace ((U*diagonal a*U.transpose)*(V*diagonal b*V.transpose)) =
      ∑ i,∑ j, a i*b j*((U.transpose*V) i j)^2 := by
  let W := U.transpose*V
  have he : trace ((U*diagonal a*U.transpose)*(V*diagonal b*V.transpose)) =
      trace (diagonal a*W*diagonal b*W.transpose) := by
    calc
      _ = trace (U*(diagonal a*U.transpose*V*diagonal b*V.transpose)) := by congr 1; noncomm_ring
      _ = trace ((diagonal a*U.transpose*V*diagonal b*V.transpose)*U) := trace_mul_comm _ _
      _ = _ := by
        simp only [W,Matrix.transpose_mul,Matrix.transpose_transpose]
        congr 1
        noncomm_ring
  rw [he]
  change (∑ i,∑ j, (diagonal a*W*diagonal b) i j * W.transpose j i) =
    ∑ i,∑ j, a i*b j*(W i j)^2
  simp only [Matrix.transpose_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Products of powers expanded simultaneously in two spectral bases. -/
theorem hermitian_trace_power_product (A B : Matrix ι ι ℝ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (j k : ℕ) :
    trace (A^j*B^k) = ∑ i,∑ l,
      (ha.eigenvalues i)^j*(hb.eigenvalues l)^k *
        (((ha.eigenvectorUnitary : Matrix ι ι ℝ).transpose*
          (hb.eigenvectorUnitary : Matrix ι ι ℝ)) i l)^2 := by
  let U : Matrix ι ι ℝ := ha.eigenvectorUnitary
  let V : Matrix ι ι ℝ := hb.eigenvectorUnitary
  have hU : U*U.transpose=1 := by
    simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self ha.eigenvectorUnitary
  have hU' : U.transpose*U=1 := by
    simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self ha.eigenvectorUnitary
  have hV : V*V.transpose=1 := by
    simpa only [V,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hb.eigenvectorUnitary
  have hV' : V.transpose*V=1 := by
    simpa only [V,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hb.eigenvectorUnitary
  have hA : A = U*diagonal ha.eigenvalues*U.transpose := by
    simpa only [U,Unitary.conjStarAlgAut_apply,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,Function.comp_apply,RCLike.ofReal_real_eq_id,Function.id_comp,id_eq] using ha.spectral_theorem
  have hB : B = V*diagonal hb.eigenvalues*V.transpose := by
    simpa only [V,Unitary.conjStarAlgAut_apply,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,Function.comp_apply,RCLike.ofReal_real_eq_id,Function.id_comp,id_eq] using hb.spectral_theorem
  have hAj := (congrArg (fun X : Matrix ι ι ℝ => X^j) hA).trans (conjugate_pow U _ hU hU' j)
  have hBk := (congrArg (fun X : Matrix ι ι ℝ => X^k) hB).trans (conjugate_pow V _ hV hV' k)
  rw [hAj,hBk]
  exact trace_conjugate_pair U V _ _

private theorem trace_power_difference (A B : Matrix ι ι ℝ) (m : ℕ) :
    trace ((A-B)*(A^m-B^m)) = trace (A^(m+1))+trace (B^(m+1)) -
      trace (A*B^m)-trace (A^m*B) := by
  rw [sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,
    ← pow_succ',← pow_succ',trace_mul_comm B]
  ring

private theorem trace_square_difference (A B : Matrix ι ι ℝ) (d : ℕ) :
    trace ((A-B)^2*(A^d+B^d)) = trace (A^(d+2))+trace (B^(d+2)) +
      trace (A^d*B^2)+trace (A^2*B^d) -
      2*trace (A^(d+1)*B)-2*trace (A*B^(d+1)) := by
  have hm : (A-B)^2*(A^d+B^d) = A*A*A^d+B*B*A^d+A*A*B^d+B*B*B^d -
      A*B*A^d-B*A*A^d-A*B*B^d-B*A*B^d := by noncomm_ring
  rw [hm]
  simp only [trace_sub,trace_add]
  have hAA : A*A*A^d = A^(d+2) := by rw [← pow_two,← pow_add]; congr 1; omega
  have hBB : B*B*B^d = B^(d+2) := by rw [← pow_two,← pow_add]; congr 1; omega
  have hBA : trace (B*B*A^d) = trace (A^d*B^2) := by rw [← pow_two,trace_mul_comm]
  have hABA : trace (A*B*A^d) = trace (A^(d+1)*B) := by rw [trace_mul_cycle,← pow_succ]
  have hBAA : trace (B*A*A^d) = trace (A^(d+1)*B) := by rw [mul_assoc,← pow_succ',trace_mul_comm]
  have hABB : trace (A*B*B^d) = trace (A*B^(d+1)) := by rw [mul_assoc,← pow_succ']
  have hBAB : trace (B*A*B^d) = trace (A*B^(d+1)) := by rw [trace_mul_cycle,← pow_succ,trace_mul_comm]
  rw [hAA,hBB,hBA,hABA,hBAA,hABB,hBAB,← pow_two]
  ring

/-- Matrix polynomial mean-value inequality, proved by two spectral bases. -/
theorem hermitian_trace_odd_mean_value (A B : Matrix ι ι ℝ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (k : ℕ) :
    trace ((A-B)*(A^(2*k+1)-B^(2*k+1))) ≤
      (2*k+1:ℝ)/2 * trace ((A-B)^2*(A^(2*k)+B^(2*k))) := by
  let a : ι → ℝ := ha.eigenvalues
  let b : ι → ℝ := hb.eigenvalues
  let W : ι → ι → ℝ := (ha.eigenvectorUnitary : Matrix ι ι ℝ).transpose *
    (hb.eigenvectorUnitary : Matrix ι ι ℝ)
  have h (j l : ℕ) : trace (A^j*B^l) = ∑ i,∑ r, (a i)^j*(b r)^l*(W i r)^2 :=
    hermitian_trace_power_product A B ha hb j l
  have hA (j : ℕ) : trace (A^j) = ∑ i,∑ r, (a i)^j*(W i r)^2 := by
    simpa only [pow_zero,mul_one] using h j 0
  have hB (j : ℕ) : trace (B^j) = ∑ i,∑ r, (b r)^j*(W i r)^2 := by
    simpa only [pow_zero,one_mul] using h 0 j
  have hAB (j : ℕ) : trace (A*B^j) = ∑ i,∑ r, a i*(b r)^j*(W i r)^2 := by
    simpa only [pow_one] using h 1 j
  have hBA (j : ℕ) : trace (A^j*B) = ∑ i,∑ r, (a i)^j*b r*(W i r)^2 := by
    simpa only [pow_one] using h j 1
  let c : ℝ := (2*k+1:ℝ)/2
  have hL : trace ((A-B)*(A^(2*k+1)-B^(2*k+1))) =
      ∑ i,∑ r, ((a i-b r)*((a i)^(2*k+1)-(b r)^(2*k+1)))*(W i r)^2 := by
    have hl (x y w : ℝ) : ((x-y)*(x^(2*k+1)-y^(2*k+1)))*w^2 =
        x^(2*k+2)*w^2+y^(2*k+2)*w^2-x*y^(2*k+1)*w^2-x^(2*k+1)*y*w^2 := by
      simp only [pow_add,pow_one,pow_two]
      ring
    simp only [hl,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [trace_power_difference]
    simp_rw [hA,hB,hAB,hBA]
  have hR : c*trace ((A-B)^2*(A^(2*k)+B^(2*k))) =
      ∑ i,∑ r, (c*(a i-b r)^2*((a i)^(2*k)+(b r)^(2*k)))*(W i r)^2 := by
    have hr (x y w : ℝ) : (c*(x-y)^2*(x^(2*k)+y^(2*k)))*w^2 =
        c*(x^(2*k+2)*w^2+y^(2*k+2)*w^2+x^(2*k)*y^2*w^2+x^2*y^(2*k)*w^2-
          2*(x^(2*k+1)*y*w^2)-2*(x*y^(2*k+1)*w^2)) := by
      simp only [pow_add,pow_one,pow_two]
      ring
    simp only [hr]
    rw [trace_square_difference]
    simp_rw [hA,hB,hAB,hBA,h]
    simp only [mul_add,mul_sub,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hL,show (2*k+1:ℝ)/2 = c from rfl,hR]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro r _
  exact mul_le_mul_of_nonneg_right (odd_power_mean_value (a i) (b r) k) (sq_nonneg _)

#print axioms hermitian_trace_odd_mean_value
end AiMath.Quantum
