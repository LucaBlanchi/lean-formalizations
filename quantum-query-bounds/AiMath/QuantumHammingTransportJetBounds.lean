module

public import AiMath.QuantumHammingTransportDerivatives
public import AiMath.QuantumHammingConsistencyThirdBounds

@[expose] public section

set_option maxHeartbeats 800000
namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff

private theorem second_numerator_bound {B D B1 B2 F0 F1 F2 : ℝ}
    (hB : 0 < B) (hD : 0 < D) (h1 : |B1| ≤ B/D) (h2 : |B2| ≤ 4*B/D^2) :
    |F2+2*B1*F1+(3*B1^2/4-B*B2/2)*F0| ≤
      |F2|+2*B/D*|F1|+3*B^2/D^2*|F0| := by
  have h1sq : B1^2 ≤ B^2/D^2 := by
    simpa only [sq_abs,div_pow] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h1
  have h2B : B*|B2| ≤ 4*B^2/D^2 := by
    calc
      _ ≤ B*(4*B/D^2) := mul_le_mul_of_nonneg_left h2 hB.le
      _ = _ := by ring
  have hT : 0 ≤ B^2/D^2 := by positivity
  have hQ : |3*B1^2/4-B*B2/2| ≤ 3*B^2/D^2 := by
    calc
      _ ≤ |3*B1^2/4|+|B*B2/2| := abs_sub _ _
      _ = 3*B1^2/4+B*|B2|/2 := by simp [abs_div,abs_mul,abs_pow,abs_of_pos hB]
      _ ≤ _ := by
        ring_nf at h1sq h2B hT ⊢
        nlinarith only [h1sq,h2B,hT]
  calc
    _ ≤ |F2|+|2*B1*F1|+|(3*B1^2/4-B*B2/2)*F0| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |F2|+2*|B1| *|F1|+|3*B1^2/4-B*B2/2| *|F0| := by
      simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    _ ≤ _ := by
      gcongr <;> first | exact hQ | (ring_nf at h1 ⊢; linarith only [h1])

private theorem third_numerator_bound {B D B1 B2 B3 F0 F1 F2 F3 : ℝ}
    (hB : 0 < B) (hD : 0 < D) (h1 : |B1| ≤ B/D) (h2 : |B2| ≤ 4*B/D^2)
    (h3 : |B3| ≤ 24*B/D^3) :
    |-F3-9*B1/2*F2+(5*B*B2/2-23*B1^2/4)*F1+
      (-B^2*B3/2+9*B*B1*B2/4-15*B1^3/8)*F0| ≤
      |F3|+5*B/D*|F2|+16*B^2/D^2*|F1|+23*B^3/D^3*|F0| := by
  have h1sq : B1^2 ≤ B^2/D^2 := by
    simpa only [sq_abs,div_pow] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h1
  have h1cube : |B1|^3 ≤ B^3/D^3 := by
    calc
      _ ≤ (B/D)^3 := by gcongr
      _ = _ := div_pow _ _ _
  have h2B : B*|B2| ≤ 4*B^2/D^2 := by
    calc
      _ ≤ B*(4*B/D^2) := mul_le_mul_of_nonneg_left h2 hB.le
      _ = _ := by ring
  have h3B : B^2*|B3| ≤ 24*B^3/D^3 := by
    calc
      _ ≤ B^2*(24*B/D^3) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = _ := by ring
  have h12B : B*|B1| *|B2| ≤ 4*B^3/D^3 := by
    calc
      _ ≤ B*(B/D)*(4*B/D^2) := by gcongr
      _ = _ := by ring
  have hT : 0 ≤ B^2/D^2 := by positivity
  have hT3 : 0 ≤ B^3/D^3 := by positivity
  have hR : |5*B*B2/2-23*B1^2/4| ≤ 16*B^2/D^2 := by
    calc
      _ ≤ |5*B*B2/2|+|23*B1^2/4| := abs_sub _ _
      _ = 5*(B*|B2|)/2+23*B1^2/4 := by
        simp [abs_div,abs_mul,abs_pow,abs_of_pos hB] <;> ring
      _ ≤ _ := by
        ring_nf at h1sq h2B hT ⊢
        nlinarith only [h1sq,h2B,hT]
  have hS : |-B^2*B3/2+9*B*B1*B2/4-15*B1^3/8| ≤ 23*B^3/D^3 := by
    calc
      _ ≤ |-B^2*B3/2|+|9*B*B1*B2/4|+|15*B1^3/8| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = B^2*|B3|/2+9*(B*|B1| *|B2|)/4+15*|B1|^3/8 := by
        simp [abs_div,abs_mul,abs_pow,abs_of_pos hB] <;> ring
      _ ≤ _ := by
        ring_nf at h1cube h3B h12B hT3 ⊢
        nlinarith only [h1cube,h3B,h12B,hT3]
  have hF2 : |9*B1/2*F2| ≤ 5*B/D*|F2| := by
    calc
      _ = (9/2:ℝ)*|B1| *|F2| := by
        simp only [abs_mul,abs_div,show |(9:ℝ)|=9 by norm_num,
          show |(2:ℝ)|=2 by norm_num]
        ring
      _ ≤ (9/2:ℝ)*(B/D)*|F2| := by gcongr
      _ ≤ _ := by
        have hscale : (9/2:ℝ)*(B/D) ≤ 5*B/D := by
          have hnon : 0 ≤ B/D := by positivity
          ring_nf at hnon ⊢
          linarith
        exact mul_le_mul_of_nonneg_right hscale (abs_nonneg F2)
  calc
    _ ≤ |F3|+|9*B1/2*F2|+|(5*B*B2/2-23*B1^2/4)*F1|+
      |(-B^2*B3/2+9*B*B1*B2/4-15*B1^3/8)*F0| := by
      have h := (abs_add_le
        (-F3-9*B1/2*F2+(5*B*B2/2-23*B1^2/4)*F1)
        ((-B^2*B3/2+9*B*B1*B2/4-15*B1^3/8)*F0))
      have h' := abs_add_le (-F3-9*B1/2*F2) ((5*B*B2/2-23*B1^2/4)*F1)
      have h'' := abs_sub (-F3) (9*B1/2*F2)
      rw [abs_neg] at h''
      linarith
    _ ≤ _ := by
      have hRmul := mul_le_mul_of_nonneg_right hR (abs_nonneg F1)
      have hSmul := mul_le_mul_of_nonneg_right hS (abs_nonneg F0)
      simpa only [abs_mul] using
        add_le_add (add_le_add (add_le_add le_rfl hF2) hRmul) hSmul

/-- Actual second derivative of the raw transported packet with all
coefficient bounds discharged by the strict interior geometry. -/
theorem transportProfile_deriv_two_bound {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hF : ContDiff ℝ ∞ F) :
    |deriv (deriv (transportProfile n b F t)) x| ≤
      (|deriv (deriv F) (transportCoordinate n b t x)|/(beta n b x)^2+
        2*|deriv F (transportCoordinate n b t x)|/(beta n b x*interiorGap n b x)+
        3*|F (transportCoordinate n b t x)|/(interiorGap n b x)^2)/
        Real.sqrt (beta n b x) := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hB := beta_pos hr hb
  have hD := interiorGap_pos hb
  have hS := Real.sqrt_pos.2 hB
  have hnum := second_numerator_bound hB hD
    (beta_deriv_abs_le_gap hr hb) (beta_deriv_two_abs_le_gap hr hb)
    (F0:=F (transportCoordinate n b t x))
    (F1:=deriv F (transportCoordinate n b t x))
    (F2:=deriv (deriv F) (transportCoordinate n b t x))
  rw [transportProfile_deriv_two_formula hr hb hF,abs_div,
    abs_of_pos (by positivity : 0 < (beta n b x)^2*Real.sqrt (beta n b x))]
  calc
    _ ≤ (|deriv (deriv F) (transportCoordinate n b t x)|+
        2*beta n b x/interiorGap n b x*|deriv F (transportCoordinate n b t x)|+
        3*(beta n b x)^2/(interiorGap n b x)^2*|F (transportCoordinate n b t x)|)/
          ((beta n b x)^2*Real.sqrt (beta n b x)) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp [hB.ne',hD.ne',hS.ne'] <;> ring

/-- Actual third derivative, with constants rounded upward for use in
uniform Taylor estimates. No derivative estimate on beta is an input. -/
theorem transportProfile_deriv_three_bound {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hF : ContDiff ℝ ∞ F) :
    |deriv (deriv (deriv (transportProfile n b F t))) x| ≤
      (|deriv (deriv (deriv F)) (transportCoordinate n b t x)|/(beta n b x)^3+
        5*|deriv (deriv F) (transportCoordinate n b t x)|/
          ((beta n b x)^2*interiorGap n b x)+
        16*|deriv F (transportCoordinate n b t x)|/
          (beta n b x*(interiorGap n b x)^2)+
        23*|F (transportCoordinate n b t x)|/(interiorGap n b x)^3)/
        Real.sqrt (beta n b x) := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hB := beta_pos hr hb
  have hD := interiorGap_pos hb
  have hS := Real.sqrt_pos.2 hB
  have hnum := third_numerator_bound hB hD
    (beta_deriv_abs_le_gap hr hb) (beta_deriv_two_abs_le_gap hr hb)
    (beta_deriv_three_abs_le_gap hr hb)
    (F0:=F (transportCoordinate n b t x))
    (F1:=deriv F (transportCoordinate n b t x))
    (F2:=deriv (deriv F) (transportCoordinate n b t x))
    (F3:=deriv (deriv (deriv F)) (transportCoordinate n b t x))
  rw [transportProfile_deriv_three_formula hr hb hF,abs_div,
    abs_of_pos (by positivity : 0 < (beta n b x)^3*Real.sqrt (beta n b x))]
  apply (div_le_div_of_nonneg_right hnum (show 0 ≤ (beta n b x)^3*Real.sqrt (beta n b x) by positivity)).trans
  apply le_of_eq
  field_simp [hB.ne',hD.ne',hS.ne'] <;> ring

#print axioms transportProfile_deriv_two_bound
#print axioms transportProfile_deriv_three_bound
end
end AiMath.Quantum.Hamming
