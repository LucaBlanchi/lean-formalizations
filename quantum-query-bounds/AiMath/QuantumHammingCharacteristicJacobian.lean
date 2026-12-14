module

public import AiMath.QuantumHammingCharacteristicODE

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- The actual speed expressed in the original radial coordinate. -/
theorem beta_remainingTime {n b x : ℝ} (hb : |b| < n-2*x) :
    beta n b x = 2*remainingTime |b| ((n-|b|)/2-x)/(n-2*x) := by
  let q := (n-|b|)/2-x
  have hq : 0 < q := by dsimp [q]; linarith
  have hg : 0 < remainingTime |b| q := by
    unfold remainingTime
    apply Real.sqrt_pos.2
    exact mul_pos hq (by linarith [abs_nonneg b])
  have he := beta_inverseRemainingTime (n:=n) (b:=b) hg
  rw [inverseRemainingTime_remaining (abs_nonneg b) hq.le] at he
  have hx : (n-|b|)/2-q=x := by dsimp [q]; ring
  rw [hx] at he
  have hprod := Real.sq_sqrt (show 0 ≤ q*(q+|b|) by positivity)
  have hroot : Real.sqrt (|b|^2+4*(remainingTime |b| q)^2)=n-2*x := by
    have hr : 0 ≤ n-2*x := le_trans (abs_nonneg b) hb.le
    have hs : |b|^2+4*(remainingTime |b| q)^2=(n-2*x)^2 := by
      change |b|^2+4*(Real.sqrt (q*(q+|b|)))^2=(n-2*x)^2
      dsimp [q] at hprod ⊢
      nlinarith [hprod]
    rw [hs,Real.sqrt_sq hr]
  rw [hroot] at he
  exact he

/-- Spatial derivative of the remaining-time coordinate in the interior. -/
theorem hasDerivAt_remainingCoordinate {n b x : ℝ}
    (hb : |b| < n-2*x) :
    HasDerivAt (fun y => remainingTime |b| ((n-|b|)/2-y))
      (-(1/beta n b x)) x := by
  have hr : 0 < n-2*x := lt_of_le_of_lt (abs_nonneg b) hb
  have hq : 0 < (n-|b|)/2-x := by linarith
  have hg : 0 < remainingTime |b| ((n-|b|)/2-x) := by
    unfold remainingTime
    exact Real.sqrt_pos.2 (mul_pos hq (by linarith [abs_nonneg b]))
  have h := (hasDerivAt_remainingTime (abs_nonneg b) hq).comp x
    ((hasDerivAt_id x).const_sub ((n-|b|)/2))
  convert h using 1
  · rfl
  · rw [beta_remainingTime hb]
    unfold remainingTime at hg ⊢
    field_simp
    ring

/-- The Jacobian of the actual pre-wall flow. This identity supplies the
continuous transport density; no grid sampling estimate is asserted. -/
theorem hasDerivAt_characteristic_coordinate {n b t ξ : ℝ}
    (hξ : |b| < n-2*ξ)
    (ht : 0 < remainingTime |b| ((n-|b|)/2-ξ)-t) :
    HasDerivAt (fun y => characteristic n b t y)
      (beta n b (characteristic n b t ξ)/beta n b ξ) ξ := by
  have hi := (hasDerivAt_remainingCoordinate hξ).sub_const t
  have h := ((hasDerivAt_inverseRemainingTime (d:=|b|) ht).comp ξ hi).const_sub ((n-|b|)/2)
  have hv := beta_inverseRemainingTime (n:=n) (b:=b) ht
  convert h using 1
  · rfl
  · change beta n b ((n-|b|)/2-inverseRemainingTime |b| (remainingTime |b| ((n-|b|)/2-ξ)-t)) / beta n b ξ = _
    rw [hv]
    ring

#print axioms beta_remainingTime
#print axioms hasDerivAt_remainingCoordinate
#print axioms hasDerivAt_characteristic_coordinate
end
end AiMath.Quantum.Hamming
