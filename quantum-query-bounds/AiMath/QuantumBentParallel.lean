module

public import AiMath.QuantumBentExample
public import AiMath.QuantumParallelSpectralPhysical
public import AiMath.QuantumUnrestrictedUpper

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff
open Matrix Classical

/-- The explicit symmetric bent function has a constant squared Fourier
kernel; Cauchy–Schwarz bounds its physical parallel discrimination bias. -/
theorem symmetricBentFunction_parallel_lower {n : ℕ} (hn : Even n) (q : ℕ) :
    (1-Real.sqrt (retainedFraction n q))/2≤
      parallelAverageError n q (symmetricBentFunction n) := by
  apply parallelAverageError_lower_of_canonical
  intro u E hu0 hu hE hEc
  let F : Cube n → ℝ := fun x => bitSign (symmetricBentFunction n x)
  let J := retainedFourierMatrix F q
  have hflat (S T : RetainedFourier n q) : (J S T)^2=1/(2:ℝ)^n := by
    change (signFourierMatrix F S.1 T.1)^2=_
    rw [signFourierMatrix_entry]
    exact symmetricBentFunction_flat hn (S.1 ∆ T.1)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (RetainedFourier n q))
    u (fun _ => (1:ℝ))
  have hsum : (∑ S : RetainedFourier n q,u S)^2≤(Fintype.card (RetainedFourier n q):ℝ) := by
    simp only [mul_one,hu,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_mul,mul_one] at hcs
    exact hcs
  have hquad : (∑ S,∑ T,u S*u T*(J S T)^2)≤retainedFraction n q := by
    simp_rw [hflat]
    have he : (∑ S,∑ T,u S*u T*(1/(2:ℝ)^n))=
        (∑ S : RetainedFourier n q,u S)^2/(2:ℝ)^n := by
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum,div_eq_mul_inv]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro T _
      ring
    rw [he]
    have hc : Fintype.card (RetainedFourier n q)=(cutoff n q).card := Fintype.card_coe _
    change _≤(cutoff n q).card/(2:ℝ)^n
    rw [←hc]
    exact div_le_div_of_nonneg_right hsum (by positivity)
  have hb := binary_povm_weighted_bias_square_le J E u
    (retainedFourierMatrix_isHermitian F q) hu0 hu hE hEc
  have hs := Real.le_sqrt_of_sq_le (hb.trans hquad)
  rw [canonicalAverageError_eq_bias F q E u hu]
  linarith

#print axioms symmetricBentFunction_parallel_lower
end AiMath.Quantum
