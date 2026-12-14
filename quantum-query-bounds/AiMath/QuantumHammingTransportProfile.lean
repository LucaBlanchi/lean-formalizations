module

public import AiMath.QuantumHammingCharacteristicJacobian

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- The actual scalar transport profile in the remaining-time coordinate.
Support and normalization estimates are separate from this definition. -/
def transportProfile (n b : ℝ) (F : ℝ → ℝ) (t x : ℝ) : ℝ :=
  F (remainingTime |b| ((n-|b|)/2-x)+t) / Real.sqrt (beta n b x)

theorem transportProfile_weight {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) :
    (transportProfile n b F t x)^2 * beta n b x =
      (F (remainingTime |b| ((n-|b|)/2-x)+t))^2 := by
  have hr : 0 < n-2*x := lt_of_le_of_lt (abs_nonneg b) hb
  have hp := beta_pos hr hb
  have hs := Real.sq_sqrt hp.le
  have hn := (Real.sqrt_pos.2 hp).ne'
  unfold transportProfile
  rw [div_pow,hs]
  exact div_mul_cancel₀ _ hp.ne'

/-- Weighted density is conserved along the explicit characteristic. -/
theorem transportProfile_weight_along_characteristic {n b t ξ : ℝ}
    {F : ℝ → ℝ} (hξ : |b| < n-2*ξ)
    (ht : 0 < remainingTime |b| ((n-|b|)/2-ξ)-t) :
    (transportProfile n b F t (characteristic n b t ξ))^2 *
        beta n b (characteristic n b t ξ) =
      (transportProfile n b F 0 ξ)^2 * beta n b ξ := by
  rw [transportProfile_weight (characteristic_interior ht),
    transportProfile_weight hξ,characteristic_remainingTime ht.le]
  simp only [sub_add_cancel,add_zero]

/-- The actual flow Jacobian exactly compensates the packet density.
This pointwise identity is not yet a sampled-grid or global integral bound. -/
theorem transportProfile_density_identity {n b t ξ : ℝ} {F : ℝ → ℝ}
    (hξ : |b| < n-2*ξ)
    (ht : 0 < remainingTime |b| ((n-|b|)/2-ξ)-t) :
    (transportProfile n b F t (characteristic n b t ξ))^2 *
        deriv (fun y => characteristic n b t y) ξ =
      (transportProfile n b F 0 ξ)^2 := by
  rw [(hasDerivAt_characteristic_coordinate hξ ht).deriv]
  have he := transportProfile_weight_along_characteristic (F:=F) hξ ht
  have hr : 0 < n-2*ξ := lt_of_le_of_lt (abs_nonneg b) hξ
  have hp := beta_pos hr hξ
  rw [← mul_div_assoc]
  exact (div_eq_iff hp.ne').2 he

#print axioms transportProfile_weight
#print axioms transportProfile_weight_along_characteristic
#print axioms transportProfile_density_identity
end
end AiMath.Quantum.Hamming
