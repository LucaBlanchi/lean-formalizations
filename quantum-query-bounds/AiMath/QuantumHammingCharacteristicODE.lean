module

public import AiMath.QuantumHammingCharacteristics

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- The characteristic remains strictly inside the physical radial interval
before the remaining-time coordinate reaches zero. -/
theorem characteristic_interior {n b t ξ : ℝ}
    (ht : 0 < remainingTime |b| ((n-|b|)/2-ξ)-t) :
    |b| < n-2*characteristic n b t ξ := by
  have hq := inverseRemainingTime_pos (abs_nonneg b) ht
  unfold characteristic
  dsimp
  linarith

/-- Expressing the actual radial speed in the remaining-time coordinate. -/
theorem beta_inverseRemainingTime {n b s : ℝ} (hs : 0 < s) :
    beta n b ((n-|b|)/2-inverseRemainingTime |b| s) =
      2*s/Real.sqrt (|b|^2+4*s^2) := by
  let q := inverseRemainingTime |b| s
  let x := (n-|b|)/2-q
  have hq : 0 < q := inverseRemainingTime_pos (abs_nonneg b) hs
  have hr : 0 < n-2*x := by dsimp [x]; linarith [abs_nonneg b]
  have hb : |b| < n-2*x := by dsimp [x]; linarith
  have hp := beta_pos hr hb
  have he := beta_sq_add_mu_sq hr hb
  have hprod : q*(q+|b|)=s^2 := inverseRemainingTime_identity
  have hab : |b|^2=b^2 := sq_abs b
  have hmu : mu n b x*(n-2*x)=b := by
    unfold mu
    exact div_mul_cancel₀ _ hr.ne'
  have hrq : n-2*x=2*q+|b| := by dsimp [x]; ring
  have hscaled := congrArg (fun y : ℝ => y*(n-2*x)^2) he
  have hmusq := congrArg (fun y : ℝ => y^2) hmu
  have hsq : (beta n b x*(n-2*x))^2=(2*s)^2 := by
    nlinarith [hscaled, hmusq]
  have heq : beta n b x*(n-2*x)=2*s := by
    nlinarith [mul_pos hp hr]
  have hroot : Real.sqrt (|b|^2+4*s^2)=n-2*x := by
    dsimp [q, inverseRemainingTime] at hrq
    linarith
  change beta n b x=2*s/Real.sqrt (|b|^2+4*s^2)
  rw [hroot]
  exact (eq_div_iff hr.ne').2 heq

/-- The explicit pre-wall characteristic solves the actual variable-speed
transport equation, rather than a constant-speed surrogate. -/
theorem hasDerivAt_characteristic {n b t ξ : ℝ}
    (ht : 0 < remainingTime |b| ((n-|b|)/2-ξ)-t) :
    HasDerivAt (fun v => characteristic n b v ξ)
      (beta n b (characteristic n b t ξ)) t := by
  let c := remainingTime |b| ((n-|b|)/2-ξ)
  have hi := (hasDerivAt_id t).const_sub c
  have h := ((hasDerivAt_inverseRemainingTime (d:=|b|) ht).comp t hi).const_sub ((n-|b|)/2)
  have hv := beta_inverseRemainingTime (n:=n) (b:=b) ht
  convert h using 1
  · rfl
  · change beta n b ((n-|b|)/2-inverseRemainingTime |b| (c-t)) = _
    rw [hv]
    ring

#print axioms characteristic_interior
#print axioms beta_inverseRemainingTime
#print axioms hasDerivAt_characteristic
end
end AiMath.Quantum.Hamming
