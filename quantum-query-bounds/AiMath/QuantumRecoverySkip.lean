module

public import AiMath.QuantumRecoveryExactCount
public import AiMath.QuantumAECoarseBias

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib.Quantum PaperLib.QueryComplexity AiMath.Quantum.Hamming

 theorem skip_minority_from_bias {a b α E : ℝ}
    (h : (1-α)*(a+b)≤|a-b|+2*E) : min a b≤α*(a+b)/2+E := by
  by_cases hab:a≤b
  · rw [min_eq_left hab]
    rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
    nlinarith
  · have hba:b≤a := le_of_not_ge hab
    rw [min_eq_right hba]
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h
    nlinarith

/-- Coarse outcomes near the boundary admit a cheap global cleanup. This
uses only the good estimate in the analysis, not a test of the true bias. -/
theorem coarse_skip_product_bound {N s α a b bhat : ℝ}
    (hs : 0≤s) (hα : 0<α) (hscale : N=s^3) (hsum : a+b=N)
    (hlarge : 8/α≤s) (hgood : |bhat-(a-b)|≤4*s^2)
    (hskip : (1-α)*N≤|bhat|+4*s^2) :
    a*b≤(N*Real.sqrt α)^2 := by
  have hN : 0≤N := by rw [hscale]; positivity
  have hE : 0≤4*s^2 := by positivity
  have hb := (coarse_parameter_bounds hE hgood).2.2
  have hb' : (1-α)*(a+b)≤|a-b|+2*(4*s^2) := by
    rw [hsum]
    nlinarith [hskip.trans hb]
  have hm := skip_minority_from_bias hb'
  rw [hsum] at hm
  have hαs : 8≤α*s := by nlinarith [(div_le_iff₀ hα).mp hlarge]
  have hEs : 4*s^2≤α*N/2 := by
    rw [hscale]
    have hp := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hαs)
    nlinarith
  have hm' : min a b≤α*N := by linarith
  have hp : a*b≤min a b*N := by
    rw [←hsum]
    by_cases hab:a≤b
    · rw [min_eq_left hab]
      nlinarith [sq_nonneg a]
    · rw [min_eq_right (le_of_not_ge hab)]
      nlinarith [sq_nonneg b]
  have hp' := hp.trans (mul_le_mul_of_nonneg_right hm' hN)
  rw [mul_pow,Real.sq_sqrt hα.le]
  nlinarith

 theorem skip_cleanup_cap {C N α : ℝ} (hC : 0≤C) (hN : 0≤N)
    (hsmall : C*Real.sqrt α≤1/4) :
    C*(N*Real.sqrt α+1)≤N/4+C := by
  have hmul := mul_le_mul_of_nonneg_right hsmall hN
  nlinarith

#print axioms coarse_skip_product_bound
#print axioms skip_cleanup_cap
end AiMath.Quantum
