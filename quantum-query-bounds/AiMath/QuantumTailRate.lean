module

public import AiMath.QuantumTailShift

@[expose] public section

namespace AiMath.Quantum

/-- The elementary chi-square upper bound for Bernoulli relative entropy. -/
theorem binomialRate_le_quadratic {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    binomialRate p≤4*(p-1/2)^2 := by
  have h1p : 0<1-p := by linarith
  have hL1 := Real.log_le_sub_one_of_pos (show 0<2*p by positivity)
  have hL2 := Real.log_le_sub_one_of_pos (show 0<2*(1-p) by positivity)
  have h1 := mul_le_mul_of_nonneg_left hL1 hp.le
  have h2 := mul_le_mul_of_nonneg_left hL2 h1p.le
  unfold binomialRate
  nlinarith

theorem log_odds_le_linear {p : ℝ} (hp : 1/2≤p) (hp1 : p≤3/4) :
    Real.log (p/(1-p))≤8*(p-1/2) := by
  have hp0 : 0<p := by linarith
  have h1p : 0<1-p := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp0 h1p)
  have hm := mul_le_mul_of_nonneg_left (show (1:ℝ)/4≤1-p by linarith)
    (show 0≤8*(p-1/2) by linarith)
  have hr : p/(1-p)≤1+8*(p-1/2) := by
    apply (div_le_iff₀ h1p).mpr
    nlinarith
  linarith

/-- A fully explicit finite lower bound in the central-to-moderate range. -/
theorem binomialTail_shifted_quadratic_lower {n q : ℕ} (hn : 0<n)
    (hq : (n:ℝ)/2≤q) (hp : tiltedParameter n q≤3/4) :
    (3/4)*Real.exp (-4*(n:ℝ)*(tiltedParameter n q-1/2)^2-
      8*Real.sqrt n*(tiltedParameter n q-1/2)) ≤ binomialTail n q := by
  have hp0 : 0<tiltedParameter n q := lt_of_lt_of_le (by norm_num) (tiltedParameter_ge_half hn hq)
  have hp1 : tiltedParameter n q<1 := by linarith
  have hI := binomialRate_le_quadratic hp0 hp1
  have hO := log_odds_le_linear (tiltedParameter_ge_half hn hq) hp
  apply le_trans _ (binomialTail_shifted_tilt_lower hn hq hp1)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hIm := mul_le_mul_of_nonneg_left hI (show (0:ℝ)≤n by positivity)
  have hOm := mul_le_mul_of_nonneg_left hO (Real.sqrt_nonneg (n:ℝ))
  nlinarith

#print axioms binomialTail_shifted_quadratic_lower
end AiMath.Quantum
