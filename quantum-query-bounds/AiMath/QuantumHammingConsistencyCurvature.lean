module

public import AiMath.QuantumHammingConsistencyGap

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

theorem beta_deriv_two_scaled {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    deriv (deriv (beta n b)) x=
      -beta n b x*(12*(mu n b x)^2*(beta n b x)^2+4*(mu n b x)^4)*
        (1/((n-2*x)*(beta n b x)^2))^2 := by
  rw [(hasDerivAt_deriv_beta hr hb).deriv]
  dsimp [rotationRatePrime,rotationRate,mu]
  field_simp [hr.ne',(beta_pos hr hb).ne'] <;> ring

theorem mu_deriv_two_scaled {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    deriv (deriv (mu n b)) x=8*mu n b x*(1/(n-2*x))^2 := by
  rw [(hasDerivAt_deriv_mu hr hb).deriv]
  dsimp [rotationRatePrime,rotationRate,mu]
  field_simp [hr.ne',(beta_pos hr hb).ne'] <;> ring

theorem beta_deriv_two_abs_le_gap {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    |deriv (deriv (beta n b)) x|≤4*beta n b x/(interiorGap n b x)^2 := by
  have hB := beta_pos hr hb
  have hδ := interiorGap_pos hb
  have hA := inverse_speed_radius_le_gap hr hb
  have hM2 : (mu n b x)^2≤1 := by linarith [one_sub_mu_sq_pos hr hb]
  have hB2 : (beta n b x)^2≤1 := by nlinarith [beta_sq_add_mu_sq hr hb,sq_nonneg (mu n b x)]
  have hprod : (mu n b x)^2*(beta n b x)^2≤1 := by
    simpa using mul_le_mul hM2 hB2 (sq_nonneg (beta n b x)) (by norm_num : (0:ℝ)≤1)
  have hM4 : (mu n b x)^4≤1 := by
    have hh := mul_le_mul_of_nonneg_left hM2 (sq_nonneg (mu n b x))
    nlinarith
  have hK : 12*(mu n b x)^2*(beta n b x)^2+4*(mu n b x)^4≤16 := by linarith
  have hA2 : (1/((n-2*x)*(beta n b x)^2))^2≤(1/(2*interiorGap n b x))^2 := by
    exact (sq_le_sq₀ (by positivity) (by positivity)).2 hA
  rw [beta_deriv_two_scaled hr hb]
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos hB,
    abs_of_nonneg (by positivity : 0≤12*(mu n b x)^2*(beta n b x)^2+4*(mu n b x)^4),
    abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ beta n b x*16*(1/((n-2*x)*(beta n b x)^2))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hB.le) (sq_nonneg _)
    _ ≤ beta n b x*16*(1/(2*interiorGap n b x))^2 :=
      mul_le_mul_of_nonneg_left hA2 (by positivity)
    _ = _ := by field_simp [hδ.ne'] <;> ring

theorem mu_deriv_two_abs_le_gap {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    |deriv (deriv (mu n b)) x|≤2*beta n b x/(interiorGap n b x)^2 := by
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
  have hinv2 : (1/(n-2*x))^2≤beta n b x/(2*interiorGap n b x)*(1/(2*interiorGap n b x)) := by
    simpa [pow_two] using mul_le_mul hspeed hinv (by positivity) (by positivity)
  rw [mu_deriv_two_scaled hr hb]
  have hnorm : |8*mu n b x*(1/(n-2*x))^2|=8*|mu n b x| *(1/(n-2*x))^2 := by
    simp [abs_mul,abs_of_nonneg (sq_nonneg (1/(n-2*x)))]
  rw [hnorm]
  calc
    _ ≤ 8*(1/(n-2*x))^2 := by
      have hh := mul_le_mul_of_nonneg_right hM (sq_nonneg (1/(n-2*x)))
      nlinarith
    _ ≤ 8*(beta n b x/(2*interiorGap n b x)*(1/(2*interiorGap n b x))) := by linarith
    _ = _ := by field_simp [hδ.ne'] <;> ring

theorem second_coefficient_derivative_bound {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    |deriv (deriv (beta n b)) x|+|deriv (deriv (mu n b)) x|≤
      6*beta n b x/(interiorGap n b x)^2 := by
  calc
    _ ≤ 4*beta n b x/(interiorGap n b x)^2+2*beta n b x/(interiorGap n b x)^2 :=
      add_le_add (beta_deriv_two_abs_le_gap hr hb) (mu_deriv_two_abs_le_gap hr hb)
    _ = _ := by ring

/-- Effective source-shaped E2 bound for a completely arbitrary packet.
All coefficient estimates, including the factor beta, are derived above. -/
theorem actualSecondError_gap_bound {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    (f : ℝ → ℝ) :
    |(actualSecondError n b x f).1|+|(actualSecondError n b x f).2|≤
      4*beta n b x/interiorGap n b x*|deriv f x|+
        6*beta n b x/(interiorGap n b x)^2*|f x| := by
  have h1 := first_coefficient_derivative_bound hr hb
  have h2 := second_coefficient_derivative_bound hr hb
  have hm1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (deriv f x))
  have hm2 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (f x))
  have he := actualSecondError_l1_le hr hb f
  calc
    _ ≤ 2*(|deriv (beta n b) x|+|deriv (mu n b) x|)*|deriv f x|+
        (|deriv (deriv (beta n b)) x|+|deriv (deriv (mu n b)) x|)*|f x| := he
    _ ≤ 2*(2*beta n b x/interiorGap n b x*|deriv f x|)+
        6*beta n b x/(interiorGap n b x)^2*|f x| := by nlinarith only [hm1,hm2]
    _ = _ := by ring

#print axioms second_coefficient_derivative_bound
#print axioms actualSecondError_gap_bound

end
end AiMath.Quantum.Hamming
