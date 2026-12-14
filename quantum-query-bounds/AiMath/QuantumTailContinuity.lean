module

public import AiMath.QuantumTailLog

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

theorem continuousAt_binomialRate {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    ContinuousAt binomialRate s := by
  have h1s : 0<1-s := by linarith
  unfold binomialRate
  fun_prop (disch := positivity)

theorem continuousAt_binomialLogOdds {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    ContinuousAt (fun p : ℝ => Real.log (p/(1-p))) s := by
  have h1s : 0<1-s := by linarith
  fun_prop (disch := positivity)

theorem tiltedParameter_tendsto (q : ℕ → ℕ) {s : ℝ}
    (hq : Tendsto (fun n => (q n:ℝ)/(n:ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n => tiltedParameter n (q n)) atTop (𝓝 s) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hI : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  have hR : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  simpa only [tiltedParameter, add_div, one_div, add_assoc, add_zero] using
    (hq.add hI).add hR

theorem sqrt_div_nat_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  apply hR.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnP : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnP
  field_simp
  nlinarith [Real.sq_sqrt hnP.le]

#print axioms tiltedParameter_tendsto
end AiMath.Quantum
