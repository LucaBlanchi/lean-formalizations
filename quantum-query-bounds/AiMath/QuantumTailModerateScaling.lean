module

public import AiMath.QuantumTailScaling

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

theorem moderate_query_fraction_tendsto (q : ℕ → ℕ) (L : ℕ → ℝ) {b : ℝ}
    (hL : Tendsto L atTop atTop)
    (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0))
    (hz : Tendsto (fun n : ℕ => ((q n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (q n:ℝ)/(n:ℝ)) atTop (𝓝 (1/2)) := by
  have h0 : Tendsto (fun n : ℕ =>
      (((q n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n))*Real.sqrt (L n/(n:ℝ))) atTop (𝓝 0) := by
    simpa using hz.mul hL0.sqrt
  have hd : Tendsto (fun n : ℕ => (q n:ℝ)/(n:ℝ)-1/2) atTop (𝓝 0) := by
    apply h0.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ),hL.eventually_gt_atTop 0] with n hn hLn
    have hn0 : 0<n := by omega
    have hnR : (0:ℝ)<n := by exact_mod_cast hn0
    rw [query_fraction_centered hn0]
    exact (centered_fraction_scaling hnR hLn).symm
  have hh := hd.add_const (1/2)
  have heq : (fun n : ℕ => (q n:ℝ)/(n:ℝ)-1/2+1/2) =
      (fun n : ℕ => (q n:ℝ)/(n:ℝ)) := by funext n; ring
  rw [heq] at hh
  simpa only [zero_add] using hh

theorem moderate_tilt_center_tendsto (q : ℕ → ℕ) (L : ℕ → ℝ) {b : ℝ}
    (hL : Tendsto L atTop atTop)
    (hz : Tendsto (fun n : ℕ => ((q n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)/L n)*(tiltedParameter n (q n)-1/2)) atTop (𝓝 b) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hP := hN.atTop_mul_atTop₀ hL
  have hI : Tendsto (fun n : ℕ => (Real.sqrt ((n:ℝ)*L n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hP)
  have hJ : Tendsto (fun n : ℕ => (Real.sqrt (L n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hL)
  have hsum : Tendsto (fun n : ℕ =>
      ((q n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)+
        (Real.sqrt ((n:ℝ)*L n))⁻¹+(Real.sqrt (L n))⁻¹) atTop (𝓝 b) := by
    simpa only [add_zero] using (hz.add hI).add hJ
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),hL.eventually_gt_atTop 0] with n hn hLn
  exact (tilted_scaled_center (by omega : 0<n) hLn).symm

theorem moderate_query_square_tendsto (q : ℕ → ℕ) (L : ℕ → ℝ) {b : ℝ}
    (hL : Tendsto L atTop atTop)
    (hz : Tendsto (fun n : ℕ => ((q n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => ((n:ℝ)/L n)*((q n:ℝ)/(n:ℝ)-1/2)^2) atTop (𝓝 (b^2)) := by
  apply (hz.pow 2).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),hL.eventually_gt_atTop 0] with n hn hLn
  exact (query_scaled_square (by omega : 0<n) hLn).symm

theorem moderate_tilt_square_tendsto (q : ℕ → ℕ) (L : ℕ → ℝ) {b : ℝ}
    (hL : Tendsto L atTop atTop)
    (hz : Tendsto (fun n : ℕ => ((q n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => ((n:ℝ)/L n)*(tiltedParameter n (q n)-1/2)^2) atTop (𝓝 (b^2)) := by
  apply ((moderate_tilt_center_tendsto q L hL hz).pow 2).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),hL.eventually_gt_atTop 0] with n hn hLn
  exact (tilted_scaled_square (by omega : 0<n) hLn).symm

theorem moderate_query_rate_tendsto (q : ℕ → ℕ) (L : ℕ → ℝ) {b : ℝ}
    (hL : Tendsto L atTop atTop)
    (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0))
    (hz : Tendsto (fun n : ℕ => ((q n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (n:ℝ)*binomialRate ((q n:ℝ)/(n:ℝ))/L n) atTop (𝓝 (2*b^2)) := by
  have ha : ∀ᶠ n : ℕ in atTop, 0≤(n:ℝ)/L n := by
    filter_upwards [hL.eventually_gt_atTop 0] with n hLn
    positivity
  have hd : Tendsto (fun n : ℕ => (q n:ℝ)/(n:ℝ)-1/2) atTop (𝓝 0) := by
    simpa using (moderate_query_fraction_tendsto q L hL hL0 hz).sub_const (1/2)
  have h := binomialRate_scaled_center_tendsto (fun n : ℕ => (n:ℝ)/L n)
    (fun n : ℕ => (q n:ℝ)/(n:ℝ)-1/2) ha hd (moderate_query_square_tendsto q L hL hz)
  convert h using 1
  funext n
  rw [show (1/2:ℝ)+((q n:ℝ)/(n:ℝ)-1/2)=(q n:ℝ)/(n:ℝ) by ring]
  ring

theorem moderate_tilt_rate_tendsto (q : ℕ → ℕ) (L : ℕ → ℝ) {b : ℝ}
    (hL : Tendsto L atTop atTop)
    (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0))
    (hz : Tendsto (fun n : ℕ => ((q n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (n:ℝ)*binomialRate (tiltedParameter n (q n))/L n) atTop (𝓝 (2*b^2)) := by
  have ha : ∀ᶠ n : ℕ in atTop, 0≤(n:ℝ)/L n := by
    filter_upwards [hL.eventually_gt_atTop 0] with n hLn
    positivity
  have hd : Tendsto (fun n : ℕ => tiltedParameter n (q n)-1/2) atTop (𝓝 0) := by
    simpa using (tiltedParameter_tendsto q (moderate_query_fraction_tendsto q L hL hL0 hz)).sub_const (1/2)
  have h := binomialRate_scaled_center_tendsto (fun n : ℕ => (n:ℝ)/L n)
    (fun n : ℕ => tiltedParameter n (q n)-1/2) ha hd (moderate_tilt_square_tendsto q L hL hz)
  convert h using 1
  funext n
  rw [show (1/2:ℝ)+(tiltedParameter n (q n)-1/2)=tiltedParameter n (q n) by ring]
  ring

#print axioms moderate_query_rate_tendsto
#print axioms moderate_tilt_rate_tendsto
end AiMath.Quantum
