module

public import AiMath.QuantumHammingConsistencyThirdDerivatives

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

theorem beta_deriv_three_scaled {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    deriv (deriv (deriv (beta n b))) x=
      -beta n b x*(96*(mu n b x)^2*(beta n b x)^4+
        72*(mu n b x)^4*(beta n b x)^2+24*(mu n b x)^6)*
          (1/((n-2*x)*(beta n b x)^2))^3 := by
  rw [(hasDerivAt_deriv_two_beta hr hb).deriv]
  dsimp [betaThirdFormula,mu]
  field_simp [hr.ne',(beta_pos hr hb).ne'] <;> ring

theorem mu_deriv_three_scaled {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    deriv (deriv (deriv (mu n b))) x=48*mu n b x*(1/(n-2*x))^3 := by
  rw [(hasDerivAt_deriv_two_mu hr hb).deriv]
  dsimp [mu]
  field_simp [hr.ne'] <;> ring

private theorem even_power_bounds {z : ℝ} (hz : z^2≤1) : z^4≤1 ∧ z^6≤1 := by
  have h4 : z^4≤1 := by
    have hh := mul_le_mul_of_nonneg_left hz (sq_nonneg z)
    nlinarith
  have h6 : z^6≤1 := by
    have hh := mul_le_mul_of_nonneg_left h4 (sq_nonneg z)
    nlinarith
  exact ⟨h4,h6⟩

/-- Quantitative actual beta''' bound, retaining the speed factor. -/
theorem beta_deriv_three_abs_le_gap {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    |deriv (deriv (deriv (beta n b))) x|≤24*beta n b x/(interiorGap n b x)^3 := by
  have hB := beta_pos hr hb
  have hδ := interiorGap_pos hb
  have hM2 : (mu n b x)^2≤1 := by linarith [one_sub_mu_sq_pos hr hb]
  have hB2 : (beta n b x)^2≤1 := by nlinarith [beta_sq_add_mu_sq hr hb,sq_nonneg (mu n b x)]
  have hM4 := (even_power_bounds hM2).1
  have hM6 := (even_power_bounds hM2).2
  have hB4 := (even_power_bounds hB2).1
  have hp1 : (mu n b x)^2*(beta n b x)^4≤1 := by
    simpa using mul_le_mul hM2 hB4 (by positivity) (by norm_num : (0:ℝ)≤1)
  have hp2 : (mu n b x)^4*(beta n b x)^2≤1 := by
    simpa using mul_le_mul hM4 hB2 (by positivity) (by norm_num : (0:ℝ)≤1)
  have hK : 96*(mu n b x)^2*(beta n b x)^4+
      72*(mu n b x)^4*(beta n b x)^2+24*(mu n b x)^6≤192 := by linarith
  have hA := inverse_speed_radius_le_gap hr hb
  have hA2 : (1/((n-2*x)*(beta n b x)^2))^2≤(1/(2*interiorGap n b x))^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hA
  have hA3 : (1/((n-2*x)*(beta n b x)^2))^3≤(1/(2*interiorGap n b x))^3 := by
    simpa [pow_succ] using mul_le_mul hA2 hA (by positivity) (by positivity)
  rw [beta_deriv_three_scaled hr hb]
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos hB,
    abs_of_nonneg (by positivity : 0≤96*(mu n b x)^2*(beta n b x)^4+
      72*(mu n b x)^4*(beta n b x)^2+24*(mu n b x)^6),
    abs_of_nonneg (by positivity : 0≤(1/((n-2*x)*(beta n b x)^2))^3)]
  calc
    _ ≤ beta n b x*192*(1/((n-2*x)*(beta n b x)^2))^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hB.le) (by positivity)
    _ ≤ beta n b x*192*(1/(2*interiorGap n b x))^3 :=
      mul_le_mul_of_nonneg_left hA3 (by positivity)
    _ = _ := by field_simp [hδ.ne'] <;> ring

theorem mu_deriv_three_abs_le_gap {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    |deriv (deriv (deriv (mu n b))) x|≤6*beta n b x/(interiorGap n b x)^3 := by
  have hB := beta_pos hr hb
  have hδ := interiorGap_pos hb
  have hM := (mu_abs_lt_one hr hb).le
  have hspeed : 1/(n-2*x)≤beta n b x/(2*interiorGap n b x) := by
    apply (div_le_div_iff₀ hr (by positivity)).2
    simpa [mul_comm] using radius_mul_beta_ge_gap hr hb
  have hrδ : 2*interiorGap n b x≤n-2*x := by
    dsimp [interiorGap]
    linarith [abs_nonneg b]
  have hinv : 1/(n-2*x)≤1/(2*interiorGap n b x) := by
    apply (div_le_div_iff₀ hr (by positivity)).2
    simpa only [one_mul] using hrδ
  have hinv2 : (1/(n-2*x))^2≤(1/(2*interiorGap n b x))^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hinv
  have hinv3 : (1/(n-2*x))^3≤beta n b x/(2*interiorGap n b x)*(1/(2*interiorGap n b x))^2 := by
    simpa [pow_succ,mul_comm] using mul_le_mul hspeed hinv2 (by positivity) (by positivity)
  rw [mu_deriv_three_scaled hr hb]
  have hnorm : |48*mu n b x*(1/(n-2*x))^3|=48*|mu n b x| *(1/(n-2*x))^3 := by
    simp [abs_mul,abs_of_pos hr]
  rw [hnorm]
  calc
    _ ≤ 48*(1/(n-2*x))^3 := by
      have hh := mul_le_mul_of_nonneg_right hM (by positivity : 0≤(1/(n-2*x))^3)
      nlinarith
    _ ≤ 48*(beta n b x/(2*interiorGap n b x)*(1/(2*interiorGap n b x))^2) := by linarith
    _ = _ := by field_simp [hδ.ne'] <;> ring

theorem third_coefficient_derivative_bound {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    |deriv (deriv (deriv (beta n b))) x|+|deriv (deriv (deriv (mu n b))) x|≤
      30*beta n b x/(interiorGap n b x)^3 := by
  calc
    _ ≤ 24*beta n b x/(interiorGap n b x)^3+6*beta n b x/(interiorGap n b x)^3 :=
      add_le_add (beta_deriv_three_abs_le_gap hr hb) (mu_deriv_three_abs_le_gap hr hb)
    _ = _ := by ring

#print axioms third_coefficient_derivative_bound

end
end AiMath.Quantum.Hamming
