module

public import AiMath.QuantumHammingTransportProfile

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

theorem hasDerivAt_transportProfile_time {n b t x F' : ℝ} {F : ℝ → ℝ}
    (hF : HasDerivAt F F' (remainingTime |b| ((n-|b|)/2-x)+t)) :
    HasDerivAt (fun v => transportProfile n b F v x)
      (F'/Real.sqrt (beta n b x)) t := by
  have h := (hF.comp t ((hasDerivAt_id t).const_add
    (remainingTime |b| ((n-|b|)/2-x)))).div_const (Real.sqrt (beta n b x))
  convert h using 1
  · rfl
  · simp

/-- The spatial derivative uses the actual beta and remaining-time map. -/
theorem hasDerivAt_transportProfile_space {n b t x F' : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x)
    (hF : HasDerivAt F F' (remainingTime |b| ((n-|b|)/2-x)+t)) :
    HasDerivAt (transportProfile n b F t)
      (((F'*(-(1/beta n b x)))*Real.sqrt (beta n b x) -
          F (remainingTime |b| ((n-|b|)/2-x)+t) *
            (deriv (beta n b) x/(2*Real.sqrt (beta n b x)))) /
        (Real.sqrt (beta n b x))^2) x := by
  have hr : 0 < n-2*x := lt_of_le_of_lt (abs_nonneg b) hb
  have hp := beta_pos hr hb
  have hbeta := (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have hsqrt := hbeta.sqrt hp.ne'
  have hcoord := (hasDerivAt_remainingCoordinate hb).add_const t
  exact (hF.comp x hcoord).div hsqrt (Real.sqrt_pos.2 hp).ne'

/-- The actual scalar profile solves f_t = -beta f_x - beta'/2 f.
This pointwise equation does not assume a desired transport estimate. -/
theorem transportProfile_equation {n b t x F' : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x)
    (hF : HasDerivAt F F' (remainingTime |b| ((n-|b|)/2-x)+t)) :
    deriv (fun v => transportProfile n b F v x) t =
      -beta n b x * deriv (transportProfile n b F t) x -
        deriv (beta n b) x/2 * transportProfile n b F t x := by
  rw [(hasDerivAt_transportProfile_time hF).deriv,
    (hasDerivAt_transportProfile_space hb hF).deriv]
  have hr : 0 < n-2*x := lt_of_le_of_lt (abs_nonneg b) hb
  have hp := beta_pos hr hb
  have hs := Real.sq_sqrt hp.le
  have hn := (Real.sqrt_pos.2 hp).ne'
  unfold transportProfile
  generalize Real.sqrt (beta n b x) = v at *
  rw [← hs]
  field_simp
  ring

#print axioms hasDerivAt_transportProfile_time
#print axioms hasDerivAt_transportProfile_space
#print axioms transportProfile_equation
end
end AiMath.Quantum.Hamming
