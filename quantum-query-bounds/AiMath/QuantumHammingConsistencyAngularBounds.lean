module

public import AiMath.QuantumHammingConsistencyAngularDerivatives

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

private theorem inverse_radius_bound {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    1/(n-2*x)≤1/(2*interiorGap n b x) := by
  have hδ := interiorGap_pos hb
  apply (div_le_div_iff₀ hr (by positivity)).2
  dsimp [interiorGap]
  linarith [abs_nonneg b]

theorem beta_log_derivative_abs_bound {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    |deriv (beta n b) x/beta n b x|≤1/interiorGap n b x := by
  have hB := beta_pos hr hb
  have hδ := interiorGap_pos hb
  rw [abs_div,abs_of_pos hB]
  calc
    _ ≤ (beta n b x/interiorGap n b x)/beta n b x :=
      div_le_div_of_nonneg_right (beta_deriv_abs_le_gap hr hb) hB.le
    _ = _ := by field_simp [hB.ne',hδ.ne']

theorem angularLogRate_abs_bound {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    |angularLogRate n b x|≤3/interiorGap n b x := by
  have hB := beta_pos hr hb
  have hδ := interiorGap_pos hb
  have h4 : 4/(n-2*x)≤2/interiorGap n b x := by
    calc
      _ = 4*(1/(n-2*x)) := by ring
      _ ≤ 4*(1/(2*interiorGap n b x)) := by linarith [inverse_radius_bound hr hb]
      _ = _ := by field_simp [hδ.ne'] <;> norm_num
  dsimp [angularLogRate]
  calc
    _ ≤ |4/(n-2*x)|+|deriv (beta n b) x/beta n b x| := abs_sub _ _
    _ = 4/(n-2*x)+|deriv (beta n b) x/beta n b x| := by rw [abs_of_pos (by positivity)]
    _ ≤ 2/interiorGap n b x+1/interiorGap n b x :=
      add_le_add h4 (beta_log_derivative_abs_bound hr hb)
    _ = _ := by ring

theorem angularLogRatePrime_abs_bound {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    |angularLogRatePrime n b x|≤7/(interiorGap n b x)^2 := by
  have hB := beta_pos hr hb
  have hδ := interiorGap_pos hb
  have hInv := inverse_radius_bound hr hb
  have hInv2 : (1/(n-2*x))^2≤(1/(2*interiorGap n b x))^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hInv
  have h8 : 8/(n-2*x)^2≤2/(interiorGap n b x)^2 := by
    calc
      _ = 8*(1/(n-2*x))^2 := by field_simp [hr.ne']
      _ ≤ 8*(1/(2*interiorGap n b x))^2 := by linarith
      _ = _ := by field_simp [hδ.ne'] <;> norm_num
  have hcurv : |deriv (deriv (beta n b)) x/beta n b x|≤4/(interiorGap n b x)^2 := by
    rw [abs_div,abs_of_pos hB]
    calc
      _ ≤ (4*beta n b x/(interiorGap n b x)^2)/beta n b x :=
        div_le_div_of_nonneg_right (beta_deriv_two_abs_le_gap hr hb) hB.le
      _ = _ := by field_simp [hB.ne',hδ.ne']
  have hsq : (deriv (beta n b) x/beta n b x)^2≤1/(interiorGap n b x)^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (beta_log_derivative_abs_bound hr hb)
    calc
      _ ≤ (1/interiorGap n b x)^2 := by simpa only [sq_abs] using hh
      _ = _ := by field_simp [hδ.ne'] <;> norm_num
  dsimp [angularLogRatePrime]
  calc
    _ ≤ |8/(n-2*x)^2-deriv (deriv (beta n b)) x/beta n b x|+
        |(deriv (beta n b) x/beta n b x)^2| := abs_add_le _ _
    _ ≤ (|8/(n-2*x)^2|+|deriv (deriv (beta n b)) x/beta n b x|)+
        |(deriv (beta n b) x/beta n b x)^2| := add_le_add (abs_sub _ _) le_rfl
    _ = 8/(n-2*x)^2+|deriv (deriv (beta n b)) x/beta n b x|+
        (deriv (beta n b) x/beta n b x)^2 := by
      rw [abs_of_pos (by positivity : 0<8/(n-2*x)^2),abs_of_nonneg (sq_nonneg (deriv (beta n b) x/beta n b x))]
    _ ≤ 2/(interiorGap n b x)^2+4/(interiorGap n b x)^2+1/(interiorGap n b x)^2 :=
      add_le_add (add_le_add h8 hcurv) hsq
    _ = _ := by ring

theorem rotationRatePrime_abs_bound {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    |rotationRatePrime n b x|≤2*beta n b x/(interiorGap n b x)^2 := by
  have hB := beta_pos hr hb
  have hδ := interiorGap_pos hb
  rw [rotationRatePrime_eq_logRate hr hb,abs_mul]
  calc
    _ ≤ (beta n b x/(2*interiorGap n b x))*(3/interiorGap n b x) :=
      mul_le_mul (rotationRate_abs_le_gap hr hb) (angularLogRate_abs_bound hr hb)
        (abs_nonneg _) (by positivity)
    _ = (3/2:ℝ)*beta n b x/(interiorGap n b x)^2 := by field_simp [hδ.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith : (3/2:ℝ)*beta n b x≤2*beta n b x) (sq_nonneg _)

theorem angularSecond_abs_bound {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    |angularSecond n b x|≤8*beta n b x/(interiorGap n b x)^3 := by
  have hB := beta_pos hr hb
  have hδ := interiorGap_pos hb
  have hK := angularLogRate_abs_bound hr hb
  have hKp := angularLogRatePrime_abs_bound hr hb
  have hK2 : (angularLogRate n b x)^2≤(3/interiorGap n b x)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hK
  dsimp [angularSecond]
  rw [abs_mul]
  calc
    _ ≤ |rotationRate n b x| *((angularLogRate n b x)^2+|angularLogRatePrime n b x|) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ |(angularLogRate n b x)^2|+|angularLogRatePrime n b x| := abs_add_le _ _
        _ = _ := by rw [abs_of_nonneg (sq_nonneg (angularLogRate n b x))]
    _ ≤ (beta n b x/(2*interiorGap n b x))*((3/interiorGap n b x)^2+7/(interiorGap n b x)^2) :=
      mul_le_mul (rotationRate_abs_le_gap hr hb) (add_le_add hK2 hKp) (by positivity) (by positivity)
    _ = _ := by field_simp [hδ.ne'] <;> ring

#print axioms rotationRatePrime_abs_bound
#print axioms angularSecond_abs_bound

end
end AiMath.Quantum.Hamming
