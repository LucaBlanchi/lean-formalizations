module

public import AiMath.QuantumHammingTransportEquation
public import AiMath.QuantumHammingConsistencyGap

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- A pointwise bound on the derivative of the actual transported scalar
profile. Bounds on the chosen initial bump and support are separate inputs. -/
theorem transportProfile_gradient_bound {n b t x F' : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x)
    (hF : HasDerivAt F F' (remainingTime |b| ((n-|b|)/2-x)+t)) :
    |deriv (transportProfile n b F t) x| ≤
      (|F'|/beta n b x +
        |F (remainingTime |b| ((n-|b|)/2-x)+t)|/interiorGap n b x) /
      Real.sqrt (beta n b x) := by
  have hr : 0 < n-2*x := lt_of_le_of_lt (abs_nonneg b) hb
  have hB := beta_pos hr hb
  have hS := Real.sqrt_pos.2 hB
  have hδ := interiorGap_pos hb
  have hD := beta_deriv_abs_le_gap hr hb
  have he := transportProfile_equation hb hF
  rw [(hasDerivAt_transportProfile_time hF).deriv] at he
  have hraw : deriv (transportProfile n b F t) x =
      -(F'/Real.sqrt (beta n b x) + deriv (beta n b) x/2 *
        transportProfile n b F t x) / beta n b x := by
    apply (eq_div_iff hB.ne').2
    linarith
  rw [hraw,abs_div,abs_neg,abs_of_pos hB]
  have htri := abs_add_le (F'/Real.sqrt (beta n b x))
    (deriv (beta n b) x/2*transportProfile n b F t x)
  have hprof : |transportProfile n b F t x| =
      |F (remainingTime |b| ((n-|b|)/2-x)+t)|/Real.sqrt (beta n b x) := by
    simp only [transportProfile,abs_div,abs_of_pos hS]
  simp only [abs_div,abs_mul,abs_of_pos hS,abs_of_pos (by norm_num : (0:ℝ)<2),hprof] at htri
  have hhalf : |deriv (beta n b) x|/2 ≤ beta n b x/interiorGap n b x := by
    have hnon := abs_nonneg (deriv (beta n b) x)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hhalf
    (div_nonneg (abs_nonneg (F (remainingTime |b| ((n-|b|)/2-x)+t))) hS.le)
  apply (div_le_iff₀ hB).2
  calc
    _ ≤ |F'|/Real.sqrt (beta n b x) + beta n b x/interiorGap n b x *
        (|F (remainingTime |b| ((n-|b|)/2-x)+t)|/Real.sqrt (beta n b x)) := by linarith
    _ = _ := by field_simp [hB.ne',hS.ne',hδ.ne'] <;> ring

#print axioms transportProfile_gradient_bound
end
end AiMath.Quantum.Hamming
