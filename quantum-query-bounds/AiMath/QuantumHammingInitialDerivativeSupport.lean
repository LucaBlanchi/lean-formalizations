module

public import AiMath.QuantumHammingInitialSupport
public import AiMath.QuantumHammingGridDerivativeSupport

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- A nonzero jet in remaining-time coordinates comes from the original
physical packet band. This applies to every order, including at the cutoff. -/
theorem initialProfile_derivative_site_band {n b ell y : ℝ} {f : ℝ → ℝ}
    (hell : 0<ell) (hgap : 2*ell<(n-|b|)/2)
    (hband : ∀ x, f x≠0 → ell≤x ∧ x≤2*ell) (m : ℕ)
    (hne : iteratedDeriv m (initialProfile n b f) y≠0) :
    0<y ∧ ell ≤ initialCoordinate n b y ∧ initialCoordinate n b y≤2*ell := by
  let w := (n-|b|)/2
  have hFband : ∀ z, initialProfile n b f z≠0 →
      remainingTime |b| (w-2*ell)≤z ∧ z≤remainingTime |b| (w-ell) := by
    intro z hz
    exact initialProfile_band hgap hband hz
  have hdy := iteratedDeriv_support_band hFband m y hne
  have hp : 0<remainingTime |b| (w-2*ell) := by
    apply Real.sqrt_pos.2
    have hw : 0<w-2*ell := by dsimp [w]; linarith
    exact mul_pos hw (by linarith [abs_nonneg b])
  have hy : 0<y := hp.trans_le hdy.1
  have hlo := inverseRemainingTime_mono (d:=|b|) hp.le hdy.1
  have hhi := inverseRemainingTime_mono (d:=|b|) hy.le hdy.2
  rw [inverseRemainingTime_remaining (abs_nonneg b) (by dsimp [w]; linarith)] at hlo
  rw [inverseRemainingTime_remaining (abs_nonneg b) (by dsimp [w]; linarith)] at hhi
  refine ⟨hy,?_,?_⟩ <;> dsimp only [initialCoordinate] <;> dsimp [w] at hlo hhi <;> linarith

#print axioms initialProfile_derivative_site_band
end
end AiMath.Quantum.Hamming
