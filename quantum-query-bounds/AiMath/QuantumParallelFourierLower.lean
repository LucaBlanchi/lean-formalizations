module

public import AiMath.QuantumParallelFourierGap
public import AiMath.QuantumParallelFourierFrobenius
public import AiMath.QuantumMatrixSpectralNormalized

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators

/-- Full deterministic lower bound for the actual Fourier matrix of a
sign truth table. There is no assumed spectral gap, block involution,
Frobenius estimate, trace identity, or optimizer in this statement: all
are derived from the literal autocorrelation premise and explicit matrices.
Only passage from arbitrary query algorithms to the canonical real-state
POVM model, and the random-function parameter estimates, remain separate. -/
theorem actual_parallel_fourier_error_lower {n : ℕ}
    (F : Cube n → ℝ) (q : ℕ) (ρ : ℝ)
    (hF : ∀ x, F x*F x=1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1/2)
    (hcorrelation : ∀ z : Cube n, z ≠ (fun _ => false) → realAutocorrelation F z ≤ ρ)
    (hγ : missingFraction n q ≤ 1/2)
    (G : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (hG : G.PosSemidef) (hGc : (1-G).PosSemidef)
    (u : RetainedFourier n q → ℝ) (hu0 : ∀ S, 0 ≤ u S) (hu : ∑ S, (u S)^2 = 1) :
    (missingFraction n q/2) *
      (1-Real.sqrt (missingFraction n q+ρ)-
        16*Real.sqrt (missingFraction n q*realFourierKappa F)) ≤
      (1-Matrix.trace ((G+G-1)*(Matrix.diagonal u * retainedFourierMatrix F q * Matrix.diagonal u)))/2 := by
  have hr := retained_missing_ratio_bounds n q hγ
  have hσ : 0 ≤ realFourierKappa F/(2:ℝ)^n :=
    div_nonneg (realFourierKappa_nonneg F) (by positivity)
  apply deterministic_parallel_error_lower_normalized
    (retainedFourierMatrix F q) (missingFourierMatrix F q) (crossFourierMatrix F q)
    G u (retainedUniformWeight n q) (missingFraction n q) ρ
    (realFourierKappa F/(2:ℝ)^n) (realFourierKappa F)
    (retainedFourierMatrix_isHermitian F q) (missingFourierMatrix_isHermitian F q)
    (cutoff_fourier_blocks_involution F q hF) hG hGc hu0
    (retainedUniformWeight_nonneg n q) hu (retainedUniformWeight_unit n q)
    (missingFraction_nonneg n q) hγ hρ0 hρ hσ (realFourierKappa_nonneg F)
    hr.1 hr.2 (cross_fourth_mass_identity F q)
  · exact retainedFourierMatrix_gap F q ρ hF hcorrelation u hu
  · exact missingFourierMatrix_frobenius_from_autocorrelation F q ρ hρ0 hF hcorrelation
  · intro T
    exact crossFourierMatrix_column_fourth_mass_scaled F q T

#print axioms actual_parallel_fourier_error_lower

end AiMath.Quantum
