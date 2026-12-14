module

public import AiMath.LittlewoodGaussianThetaTail
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

@[expose] public section

namespace AiMath.Littlewood

theorem gaussianTheta_poisson {a : ℝ} (ha : 0<a) :
    gaussianTheta a=Real.sqrt (Real.pi/a)*gaussianTheta (Real.pi^2/a) := by
  have hap : 0<a/Real.pi := div_pos ha Real.pi_pos
  have hp := Real.tsum_exp_neg_mul_int_sq hap
  have hleft : (∑' j : ℤ,Real.exp (-Real.pi*(a/Real.pi)*(j:ℝ)^2))=gaussianTheta a := by
    apply tsum_congr
    intro j
    congr 1
    field_simp <;> ring
  have hright : (∑' j : ℤ,Real.exp (-Real.pi/(a/Real.pi)*(j:ℝ)^2))=
      gaussianTheta (Real.pi^2/a) := by
    apply tsum_congr
    intro j
    congr 1
    field_simp <;> ring
  have hfactor : (1:ℝ)/(a/Real.pi)^(1/2:ℝ)=Real.sqrt (Real.pi/a) := by
    rw [← Real.sqrt_eq_rpow,one_div,← Real.sqrt_inv]
    congr 1
    field_simp
  rw [hleft,hright,hfactor] at hp
  exact hp

/-- Quantitative Poisson error. The exponential is in the inverse mesh
parameter, so becomes exponential in m for the lattice in (4.3). -/
theorem gaussianTheta_poisson_error {a : ℝ} (ha : 0<a) :
    |gaussianTheta a-Real.sqrt (Real.pi/a)|≤
      Real.sqrt (Real.pi/a)*(2*Real.exp (-(Real.pi^2/a))/(1-Real.exp (-(Real.pi^2/a)))) := by
  have hd : 0<Real.pi^2/a := div_pos (sq_pos_of_pos Real.pi_pos) ha
  obtain ⟨hl,hu⟩ := gaussianTheta_tail_bound hd
  rw [gaussianTheta_poisson ha]
  have he : Real.sqrt (Real.pi/a)*gaussianTheta (Real.pi^2/a)-Real.sqrt (Real.pi/a)=
      Real.sqrt (Real.pi/a)*(gaussianTheta (Real.pi^2/a)-1) := by ring
  rw [he,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hl)]
  exact mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)

#print axioms gaussianTheta_poisson_error
end AiMath.Littlewood
